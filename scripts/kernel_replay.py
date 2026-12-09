#!/usr/bin/env python3
"""Kernel replay of every PseudoRiemannian module with `leanchecker`, one module per process.

Plain Python 3 standard library only. Run from the repository root after `lake build`:

    python3 scripts/kernel_replay.py                    # replay all leaf modules (CI)
    python3 scripts/kernel_replay.py -j 3               # three leanchecker processes at a time
    python3 scripts/kernel_replay.py --list             # print the plan, run nothing
    python3 scripts/kernel_replay.py PseudoRiemannian.Basic.Riemann ...   # only these modules
    python3 scripts/kernel_replay.py --lake /path/to/lake                  # lake not on PATH

Why one module per process
--------------------------
`leanchecker M` (the upstreamed lean4checker shipped with the toolchain; see
`src/lean/LeanChecker.lean`) does not check the single module `M`: it selects every module whose
name has `M` as a *prefix* and replays them all in parallel tasks of one process, each task
importing its own copy of that module's imports. `leanchecker PseudoRiemannian`, or
`leanchecker PseudoRiemannian.Basic.Diffeomorphism` (which has a `Diffeomorphism/` directory),
therefore fans out into many simultaneous Mathlib imports and crashed (exit 139) on
ubuntu-latest. The only flag that restricts the selection to `M` itself is `--fresh`, which
replays all of Mathlib from an empty environment and is far too slow for CI.

So this script replays only *leaf* modules (no module has a leaf's name as a proper prefix), each
in its own `lake env leanchecker -v M` process, and checks from the `-v` output that exactly one
module, `M`, was replayed.

*Umbrella* modules (`X.lean` next to an `X/` directory, including the root `PseudoRiemannian.lean`)
cannot be replayed alone. They are skipped, after verifying from the source that they contain
nothing but `import` lines and comments, so they declare no constants and there is nothing for the
kernel to re-check. If an umbrella module ever gains a declaration this script fails, and the
declaration must be moved into a leaf module.

Failure modes, all of which make the script exit non-zero:
* leanchecker reports a kernel error ("found a problem in M");
* leanchecker crashes, is killed by a signal, or exits non-zero for any other reason;
* the `-v` output does not show exactly one replayed module, namely `M`;
* an umbrella module contains anything besides imports and comments;
* a per-module timeout (default 900 s) is exceeded.

Timing: locally (Windows, 2026-12) one leaf takes about 22-30 s, dominated by loading the Mathlib
imports, with a peak working set of about 1.3 GB per process. With about 96 leaves this is roughly
40 min serially, so CI runs 3 processes at a time (about 4 GB of the 16 GB on ubuntu-latest);
on ubuntu-latest the step measured 2-3 min (CI runs of 2026-12-09), well under the estimate.
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import os
import re
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = "PseudoRiemannian"


def all_modules() -> dict[str, str]:
    """Map module name -> source path for PseudoRiemannian.lean and PseudoRiemannian/**/*.lean."""
    mods = {LIB: os.path.join(ROOT, LIB + ".lean")}
    for dirpath, dirnames, filenames in os.walk(os.path.join(ROOT, LIB)):
        dirnames.sort()
        for f in sorted(filenames):
            if f.endswith(".lean"):
                path = os.path.join(dirpath, f)
                rel = os.path.relpath(path, ROOT)[: -len(".lean")]
                mods[".".join(rel.split(os.sep))] = path
    return mods


def is_umbrella(name: str, mods: dict[str, str]) -> bool:
    return any(other.startswith(name + ".") for other in mods)


def strip_comments(text: str) -> str:
    """Remove (nested) block comments `/- ... -/` and line comments `-- ...`."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(out)


def umbrella_violations(path: str) -> list[str]:
    with open(path, encoding="utf-8") as fh:
        code = strip_comments(fh.read())
    return [ln.strip() for ln in code.splitlines()
            if ln.strip() and not re.match(r"^\s*import\s+\S+\s*$", ln)]


def replay(lake: str, module: str, timeout: int) -> tuple[str, bool, str, float]:
    start = time.monotonic()
    try:
        proc = subprocess.run([lake, "env", "leanchecker", "-v", module], cwd=ROOT,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired as e:
        out = e.stdout if isinstance(e.stdout, str) else (e.stdout or b"").decode(errors="replace")
        return module, False, f"TIMEOUT after {timeout} s\n{out}", time.monotonic() - start
    elapsed = time.monotonic() - start
    out = proc.stdout
    if proc.returncode != 0:
        if "found a problem" in out:
            why = "KERNEL ERROR (leanchecker found a problem)"
        elif proc.returncode < 0 or proc.returncode > 128:
            why = f"CRASH (exit status {proc.returncode})"
        else:
            why = f"FAILED (exit status {proc.returncode})"
        return module, False, f"{why}\n{out}", elapsed
    replayed = re.findall(r"^replaying (\S+)", out, re.M)
    if replayed != [module]:
        return module, False, (f"UNEXPECTED SELECTION: expected exactly [{module}], leanchecker "
                               f"replayed {replayed}\n{out}"), elapsed
    return module, True, out, elapsed


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("modules", nargs="*", help="replay only these leaf modules")
    ap.add_argument("-j", "--jobs", type=int, default=1, help="parallel leanchecker processes")
    ap.add_argument("--lake", default=os.environ.get("LAKE", "lake"), help="lake executable")
    ap.add_argument("--timeout", type=int, default=900, help="per-module timeout in seconds")
    ap.add_argument("--list", action="store_true", help="print the plan and exit")
    args = ap.parse_args()

    mods = all_modules()
    umbrellas = sorted(m for m in mods if is_umbrella(m, mods))
    leaves = sorted(m for m in mods if m not in umbrellas)

    bad_umbrellas = {}
    for m in umbrellas:
        v = umbrella_violations(mods[m])
        if v:
            bad_umbrellas[m] = v
    for m in umbrellas:
        status = "NOT import-only" if m in bad_umbrellas else "import-only, skipped"
        print(f"umbrella {m}: {status}")
    if bad_umbrellas:
        for m, v in bad_umbrellas.items():
            print(f"ERROR: umbrella module {m} contains non-import code, which leanchecker cannot "
                  f"replay without also replaying {m}.*; move it into a leaf module:")
            for ln in v[:10]:
                print(f"    {ln}")
        return 1

    targets = leaves
    if args.modules:
        unknown = [m for m in args.modules if m not in leaves]
        if unknown:
            print(f"ERROR: not leaf modules of this library: {unknown}")
            return 1
        targets = args.modules
    print(f"{len(leaves)} leaf modules, {len(umbrellas)} umbrella modules; replaying "
          f"{len(targets)} with {args.jobs} parallel process(es).")
    if args.list:
        for m in targets:
            print(f"  {m}")
        return 0

    failures = []
    start = time.monotonic()
    with cf.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        futs = [pool.submit(replay, args.lake, m, args.timeout) for m in targets]
        for i, fut in enumerate(cf.as_completed(futs), 1):
            m, ok, out, elapsed = fut.result()
            print(f"[{i}/{len(targets)}] {'ok    ' if ok else 'FAILED'} {m} ({elapsed:.0f} s)",
                  flush=True)
            if not ok:
                print(out, flush=True)
                failures.append(m)
    total = time.monotonic() - start
    if failures:
        print(f"leanchecker FAILED on {len(failures)} module(s): {failures}")
        return 1
    print(f"OK: leanchecker replayed {len(targets)} leaf modules, one per process, in "
          f"{total / 60:.1f} min; {len(umbrellas)} import-only umbrella modules skipped.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
