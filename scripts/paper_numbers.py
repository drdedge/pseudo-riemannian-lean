#!/usr/bin/env python3
"""Regenerate the size / automation numbers quoted in the paper.

Plain Python 3 standard library only. Run from anywhere:

    python3 scripts/paper_numbers.py                 # human-readable report
    python3 scripts/paper_numbers.py --json          # machine-readable JSON
    python3 scripts/paper_numbers.py --audit-log audit.log
                                                     # also count "depends on axioms" lines

What is counted
---------------
* **Table 1 (organization)**: for each top-level directory of ``PseudoRiemannian/`` that the
  paper lists (Basic, Diagonal, Frame, Hypersurface, Integral, Matter, Solutions, Analysis,
  Test) plus Examples (the tutorial example, added after the paper), the number of ``.lean``
  files (recursively), physical lines (every line, including comments and blank lines; what the
  paper calls LOC), and non-blank lines. ``.lean`` files directly in ``PseudoRiemannian/`` (the
  reviewer's index ``MainResults.lean``) form a "(top level)" row. Files in other subdirectories
  of ``PseudoRiemannian/`` (if any are added later) are reported as "other".
  The umbrella module ``PseudoRiemannian.lean`` is reported separately, as in the paper, and so
  is the separate ``bridge-physlib/`` Lake package (its ``.lean`` files only, excluding ``.lake``).
* **Audit column**: the ``#print axioms`` lines of ``PseudoRiemannian/Test/Audit.lean`` are
  attributed to the directory whose source declares the audited name (best effort: the last
  component of the name is looked up among ``theorem``/``lemma``/``def``/``structure``/``alias``
  declarations; when several files declare it, the one whose path best matches the namespace is
  chosen). Unresolved names are reported. The bridge audit counts
  ``bridge-physlib/**/Audit*.lean`` lines in the same way.
* **Declarations** (approximate, a regular-expression source scan): lines that start (after
  modifiers such as ``private``, ``protected``, ``noncomputable``, ``@[...]``) with ``theorem``
  or ``lemma``; ``def`` / ``abbrev``; ``structure`` / ``class``. Comments are not parsed.
* **Tactic uses** (approximate): whole-word regex occurrences over all core ``.lean`` files of
  ``ring``, ``simp`` (and separately ``simp only``), ``field_simp``, ``linarith``, ``norm_num``,
  ``fin_cases``, ``Fin.sum_univ_four``, ``nlinarith``, ``linear_combination``. A word boundary
  is used so that ``ring_nf``, ``simpa``, ``simp_rw`` and ``nlinarith`` are not counted as
  ``ring``, ``simp`` or ``linarith``. Occurrences inside comments are counted too, which is why
  the numbers are labelled approximate.
* **Audit lines**: the number of ``#print axioms`` lines in ``Test/Audit.lean``; with
  ``--audit-log FILE`` (the output of ``lake build PseudoRiemannian.Test.Audit``) also the
  number of ``'...' depends on axioms: [...]`` messages and whether any of them uses an axiom
  other than ``propext``, ``Classical.choice``, ``Quot.sound``.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from collections import OrderedDict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, "PseudoRiemannian")
TABLE1_DIRS = ["Basic", "Diagonal", "Frame", "Hypersurface", "Integral", "Matter",
               "Solutions", "Analysis", "Test", "Examples"]
TOP_LEVEL = "(top level)"
TACTICS = OrderedDict([
    ("ring", r"\bring\b"),
    ("simp", r"\bsimp\b"),
    ("simp only", r"\bsimp only\b"),
    ("field_simp", r"\bfield_simp\b"),
    ("linarith", r"(?<![\w.])linarith\b"),
    ("norm_num", r"\bnorm_num\b"),
    ("fin_cases", r"\bfin_cases\b"),
    ("Fin.sum_univ_four", r"\bFin\.sum_univ_four\b"),
    ("nlinarith", r"\bnlinarith\b"),
    ("linear_combination", r"\blinear_combination\b"),
])
MODIFIERS = r"(?:(?:@\[[^\]]*\]\s*)|(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
DECL_RE = {
    "theorems_and_lemmas": re.compile(r"^\s*" + MODIFIERS + r"(?:theorem|lemma)\s", re.M),
    "definitions": re.compile(r"^\s*" + MODIFIERS + r"(?:def|abbrev)\s", re.M),
    "structures": re.compile(r"^\s*" + MODIFIERS + r"(?:structure|class)\s", re.M),
}
NAME_DECL_RE = re.compile(
    r"^\s*" + MODIFIERS + r"(?:theorem|lemma|def|abbrev|structure|class|alias|instance)\s+"
    r"([^\s:({\[]+)", re.M)
PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\s+(\S+)", re.M)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def lean_files(base: str) -> list[str]:
    out = []
    for dirpath, dirnames, filenames in os.walk(base):
        dirnames[:] = sorted(d for d in dirnames if d not in (".lake", "build", ".git"))
        for f in sorted(filenames):
            if f.endswith(".lean"):
                out.append(os.path.join(dirpath, f))
    return out


def read(path: str) -> str:
    with open(path, encoding="utf-8") as fh:
        return fh.read()


def line_counts(text: str) -> tuple[int, int]:
    lines = text.splitlines()
    return len(lines), sum(1 for ln in lines if ln.strip())


def top_dir(path: str) -> str:
    rel = os.path.relpath(path, LIB)
    parts = rel.split(os.sep)
    if len(parts) == 1:
        return TOP_LEVEL
    return parts[0] if parts[0] in TABLE1_DIRS else "other"


def build_name_index(files: list[str]) -> dict[str, list[str]]:
    """Map the last component of each declared name to the files declaring it."""
    index: dict[str, list[str]] = {}
    for path in files:
        for m in NAME_DECL_RE.finditer(read(path)):
            last = m.group(1).split(".")[-1]
            index.setdefault(last, []).append(path)
    return index


def resolve(name: str, index: dict[str, list[str]]) -> str | None:
    parts = name.split(".")
    cands = sorted(set(index.get(parts[-1], [])))
    if not cands:
        return None
    if len(cands) == 1:
        return cands[0]
    # Prefer the file whose path mentions a namespace component of the name.
    ns = [p.lower() for p in parts[:-1] if p != "PseudoRiemannian"]

    def score(path: str) -> int:
        low = path.lower()
        return sum(1 for p in ns if p in low)

    return max(cands, key=score)


def count_audit(audit_path: str, files: list[str], base: str,
                bucket) -> tuple[int, dict[str, int], list[str]]:
    if not os.path.exists(audit_path):
        return 0, {}, []
    names = PRINT_AXIOMS_RE.findall(read(audit_path))
    index = build_name_index(files)
    per: dict[str, int] = {}
    unresolved = []
    for n in names:
        path = resolve(n, index)
        if path is None:
            unresolved.append(n)
            continue
        key = bucket(path)
        per[key] = per.get(key, 0) + 1
    return len(names), per, unresolved


def scan_audit_log(path: str) -> dict:
    text = read(path)
    matches = re.findall(r"'([^\n]+)' depends on axioms: \[([^\]]*)\]", text, re.S)
    bad = []
    for name, axs in matches:
        extra = {a.strip() for a in axs.split(",") if a.strip()} - ALLOWED_AXIOMS
        if extra:
            bad.append((name, sorted(extra)))
    no_axioms = len(re.findall(r"does not depend on any axioms", text))
    return {"depends_on_axioms_lines": len(matches), "no_axiom_lines": no_axioms,
            "non_standard": bad}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--json", action="store_true", help="print JSON instead of a text report")
    ap.add_argument("--audit-log", metavar="FILE",
                    help="output of `lake build PseudoRiemannian.Test.Audit` to scan")
    args = ap.parse_args()

    files = lean_files(LIB)
    per_dir: "OrderedDict[str, dict]" = OrderedDict(
        (d, {"files": 0, "loc": 0, "nonblank": 0}) for d in TABLE1_DIRS + [TOP_LEVEL, "other"])
    total = {"files": 0, "loc": 0, "nonblank": 0}
    decls = {k: 0 for k in DECL_RE}
    tactics = {k: 0 for k in TACTICS}
    tactic_re = {k: re.compile(v) for k, v in TACTICS.items()}
    for path in files:
        text = read(path)
        loc, nb = line_counts(text)
        d = per_dir[top_dir(path)]
        for acc in (d, total):
            acc["files"] += 1
            acc["loc"] += loc
            acc["nonblank"] += nb
        for k, rx in DECL_RE.items():
            decls[k] += len(rx.findall(text))
        for k, rx in tactic_re.items():
            tactics[k] += len(rx.findall(text))
    for d in (TOP_LEVEL, "other"):
        if per_dir[d]["files"] == 0:
            del per_dir[d]

    n_audit, audit_per_dir, unresolved = count_audit(
        os.path.join(LIB, "Test", "Audit.lean"), files, LIB, top_dir)
    for d in per_dir:
        per_dir[d]["audit"] = audit_per_dir.get(d, 0)

    umbrella = os.path.join(ROOT, "PseudoRiemannian.lean")
    umbrella_loc = line_counts(read(umbrella))[0] if os.path.exists(umbrella) else 0

    bridge_dir = os.path.join(ROOT, "bridge-physlib")
    bridge_files = lean_files(bridge_dir) if os.path.isdir(bridge_dir) else []
    bridge_loc = sum(line_counts(read(p))[0] for p in bridge_files)
    bridge_audit = 0
    for p in bridge_files:
        if os.path.basename(p).startswith("Audit"):
            bridge_audit += len(PRINT_AXIOMS_RE.findall(read(p)))

    report = {
        "table1": per_dir,
        "total": dict(total, audit=n_audit),
        "test_loc": per_dir.get("Test", {}).get("loc", 0),
        "umbrella_loc": umbrella_loc,
        "bridge": {"files": len(bridge_files), "loc": bridge_loc, "audit": bridge_audit},
        "declarations_approx": decls,
        "tactic_uses_approx": tactics,
        "audit_print_axioms_lines": n_audit,
        "audit_unresolved_names": unresolved,
    }
    if args.audit_log:
        report["audit_log"] = scan_audit_log(args.audit_log)

    if args.json:
        json.dump(report, sys.stdout, indent=2)
        print()
        return 0

    print("Table 1: organization of PseudoRiemannian/")
    print(f"{'Directory':<15}{'Files':>7}{'LOC':>9}{'Non-blank':>11}{'Audit':>7}")
    for d, v in per_dir.items():
        label = d + "/" if d in TABLE1_DIRS else d
        print(f"{label:<15}{v['files']:>7}{v['loc']:>9,}{v['nonblank']:>11,}{v['audit']:>7}")
    print(f"{'Total':<15}{total['files']:>7}{total['loc']:>9,}{total['nonblank']:>11,}"
          f"{n_audit:>7}")
    print(f"Umbrella PseudoRiemannian.lean: {umbrella_loc} lines")
    print(f"bridge-physlib/: {len(bridge_files)} files, {bridge_loc:,} lines, "
          f"{bridge_audit} audit lines")
    if unresolved:
        print(f"(audit names not attributed to a directory: {len(unresolved)}: "
              f"{', '.join(unresolved[:10])}{' ...' if len(unresolved) > 10 else ''})")
    print()
    print("Declarations (approximate source scan)")
    for k, v in decls.items():
        print(f"  {k:<22}{v:>7,}")
    print()
    print("Tactic uses (approximate; whole-word matches, comments included)")
    for k, v in tactics.items():
        print(f"  {k:<22}{v:>7,}")
    print()
    print(f"#print axioms lines in Test/Audit.lean: {n_audit}")
    if args.audit_log:
        al = report["audit_log"]
        print(f"Audit log: {al['depends_on_axioms_lines']} 'depends on axioms' lines, "
              f"{al['no_axiom_lines']} 'does not depend on any axioms' lines")
        if al["non_standard"]:
            print(f"  NON-STANDARD AXIOMS: {al['non_standard']}")
        else:
            print("  all use only propext / Classical.choice / Quot.sound")
    return 0


if __name__ == "__main__":
    sys.exit(main())
