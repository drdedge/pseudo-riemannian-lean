"""Build offline, version-bound publication assets from a tagged checkout."""
import argparse
import hashlib
import json
import re
import subprocess
import unicodedata
import xml.etree.ElementTree as ET
from pathlib import Path

import yaml

ROOT = Path.cwd()
EDITORIAL = ROOT / "publication/editorial.json"
REPO = "drdedge/pseudo-riemannian-lean"
BASE = "https://github.com/" + REPO
TEX = "paper/pseudo-riemannian-lean.tex"
BIB = "paper/references.bib"
INDEX = "PseudoRiemannian/MainResults.lean"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT).decode().strip()


def source_url(commit, path, line):
    return f"{BASE}/blob/{commit}/{path}#L{line}"


def proof_locations(paths, wanted, commit):
    """Index the named declarations, disambiguating e.g. the Gauss equations."""
    found = {}
    for path in paths:
        namespaces = []
        for n, line in enumerate((ROOT / path).read_text().splitlines(), 1):
            if line.startswith("namespace "):
                namespaces.append(line.split()[1])
            elif line.startswith("end ") and namespaces and line.split()[1] == namespaces[-1]:
                namespaces.pop()
            else:
                match = re.match(r"(?:lemma|theorem) ([\w.]+)\b", line)
                if match:
                    declaration = ".".join([*namespaces, match[1]])
                    if declaration in wanted:
                        require(declaration not in found, f"Ambiguous proof for {declaration}")
                        found[declaration] = source_url(commit, path, n)
    require(wanted == found.keys(), f"Missing proofs: {sorted(wanted - found.keys())}")
    return found


def catalogue(entries, commit):
    paths = git("ls-files", "--", "PseudoRiemannian/*.lean").splitlines()
    proofs = proof_locations(paths, {r["proofDeclaration"] for r in entries.values()}, commit)
    audit = (ROOT / "PseudoRiemannian/Test/Audit.lean").read_text().splitlines()
    source = (ROOT / INDEX).read_text()
    results = []
    # MainResults restates each selected theorem and immediately invokes its proof.
    pattern = r"^theorem (main_\w+)\b((?:(?!\n\n).)*?) :=\n  (\S+)[^\n]*(?:\n    \S[^\n]*)?"
    for match in re.finditer(pattern, source, re.MULTILINE | re.DOTALL):
        name = "PseudoRiemannian." + match[1]
        require(name in entries, f"Review new result {name} in editorial.json")
        entry = entries[name].copy()
        proof = entry.pop("proofDeclaration")
        statement = match[0].split(" :=\n")[0]
        fingerprint = digest(" ".join(statement.split()).encode())
        require(entry.pop("statementSha256") == fingerprint,
                f"Review changed statement {name} before updating fingerprint {fingerprint}")
        require(match[3].split(".")[-1] == proof.split(".")[-1], f"Review changed proof for {name}")
        require(f"#print axioms {name}" in audit, f"Audit entry missing for {name}")
        start = source.count("\n", 0, match.start()) + 1
        end = start + match[0].count("\n")
        results.append(dict(
            **entry, declaration=name, statement=statement, dependencies=[proof],
            source=source_url(commit, INDEX, start) + f"-L{end}", proofUrl=proofs[proof],
            proof="Formal Lean proof. Check the named declaration with the release’s axiom audit and kernel replay.",
        ))
    require(len(results) == len(set(r["id"] for r in results)) > 0, "Duplicate or empty result IDs")
    require(len(results) == len(re.findall(r"^theorem main_", source, re.M))
            and {r["declaration"] for r in results} == entries.keys(),
            "Review missing, renamed or unrecognised headline statements")
    return results


def normal(text):
    return re.sub("[^a-z0-9]", "", unicodedata.normalize("NFKC", text).lower())


def pandoc(text, fmt, *options):
    return subprocess.check_output(
        ["pandoc", "--from=latex", "--to=" + fmt, "--wrap=none", "--fail-if-warnings", *options],
        input=text, text=True, cwd=ROOT, timeout=90,
    ).strip()


def prepare(tex):
    """Normalise the custom LaTeX commands and number internal references."""
    body = tex.split(r"\end{abstract}", 1)[1].split(r"\bibliographystyle", 1)[0]
    for before, after in [
        (r"\allowbreak ", ""), (r"\allowbreak", ""), (r"\lean{", r"\texttt{"),
        (r"\Kr", r"\mathcal{K}"), (r"\GB", r"\mathcal{G}"), (r"\Bigl", r"\left"),
        (r"\Bigr", r"\right"), ("$_1$", "₁"), ("$_2$", "₂"), (r"u $\gamma$}", "u γ}"),
    ]:
        body = body.replace(before, after)
    numbers = {}
    section = subsection = 0

    def heading(m):
        nonlocal section, subsection
        if m[1] == "section":
            section += 1
            subsection = 0
            number = str(section)
        else:
            subsection += 1
            number = f"{section}.{subsection}"
        if m[3]:
            numbers[m[3]] = number
        return m[0].replace("{", "{" + number + " ", 1)

    body = re.sub(r"\\(section|subsection)\{[^\n]+\}(\s*\\label\{([^}]+)\})?", heading, body)
    counts = {"tab": 0, "lst": 0}

    def caption(m):
        label = m[2]
        kind = label.split(":")[0]
        counts[kind] += 1
        numbers[label] = str(counts[kind])
        title = {"lst": "Listing", "tab": "Table"}[kind]
        target = r"\hypertarget{" + label + r"}{\textbf{" + title + " " + numbers[label] + ".}} "
        return target + m[1] + "\n\n" + (r"\begin{lstlisting}" if kind == "lst" else "")

    body = re.sub(r"\\begin{lstlisting}\[caption={(.*)},label={(lst:[^}]+)}\]", caption, body)
    body = re.sub(r"\\begin{table}.*\n\\centering\n\\caption{(.*)}\n\\label{(tab:[^}]+)}\n"
                  r"\\footnotesize\n(?:\\setlength.*\n)?", caption, body)
    body = re.sub(r"\\begin{tabularx}.*\n\\toprule\n([^\n]+)",
                  lambda m: r"\begin{tabular}{" + "l" * (m[1].count("&") + 1) + "}\n\\toprule\n" + m[1], body)
    body = body.replace("\\end{tabularx}\n\\end{table}", r"\end{tabular}")
    body = re.sub(r"\\ref{([^}]+)}", lambda m: r"\hyperlink{" + m[1] + "}{" + numbers[m[1]] + "}", body)
    body = body.replace(r"\paragraph{", r"\textbf{")
    return body


def render(tex):
    body = prepare(tex)
    options = ["--shift-heading-level-by=1", "--citeproc", "--bibliography=" + BIB,
               "-M", "reference-section-title=References", "-M", "link-citations=true"]
    html = pandoc(body, "html", *options, "--mathml", "--no-highlight")
    html = html.replace("<h1 ", "<h2 ").replace("</h1>", "</h2>").replace(' style="text-align: left;"', "")
    html = html.replace("<table>", '<div class="table-scroll" tabindex="0" role="region" '
                        'aria-label="Scrollable manuscript table"><table>').replace("</table>", "</table></div>")
    root = ET.fromstring("<root>" + html + "</root>")
    ids = [e.get("id") for e in root.iter() if e.get("id")]
    require(len(set(ids)) == len(ids) and set(re.findall(r'href="#([^"]+)"', html)) <= set(ids),
            "Broken reference or duplicate anchor")
    require(html.count("<table>") == tex.count(r"\begin{table}")
            and html.count("<pre>") == tex.count(r"\begin{lstlisting}") + tex.count(r"\begin{verbatim}")
            and "<math " in html and 'class="csl-entry"' in html, "Incomplete HTML")
    disclosure = body.split(r"\label{sec:method}", 1)[1].split(r"\section{", 1)[0]
    ai = pandoc(disclosure, "plain")
    require(len(ai) > 100 and re.search(r"\bAI\b|language model", ai, re.I), "Review AI disclosure")
    md = pandoc(body, "markdown-citations", *options).replace("\n# References", "\n## References")
    return html, md, ai


def verify_version(tag, tex, text):
    # A reference to an earlier release in an audit or changelog is insufficient.
    marker = r"\b(?:Release|tag)\s+" + re.escape(tag) + r"(?![\w+-]|\.\w)"
    artifact = re.search(r"\\paragraph{(?:Artifact|Code availability)\.}.*?(?=\n\s*\n|\Z)", tex, re.S)
    abstract = re.search(r"\\begin{abstract}(.*?)\\end{abstract}", tex, re.S)
    context = (abstract[1] if abstract else "") + "\n" + (artifact[0] if artifact else "")
    context = context.replace(r"\lean{", "").replace("~", " ")
    context = re.sub(r"(?m)%.*", "", context)
    declared = re.findall(r"\b(?:Release|tag)\s+(v\d+\.\d+\.\d+)", context)
    require(set(declared) == {tag} and re.search(marker, context) and re.search(marker, text),
            "Expected a matching Release vX.Y.Z or tag vX.Y.Z marker in the abstract or artifact paragraph")


ABSTRACT_MATH = [(r"$\mathbb{R}^n$", "ℝⁿ"), ("$C^1$", "C¹"), ("$C^3$", "C³"), ("$C^4$", "C⁴")]


def plain_abstract(tex):
    """Convert the abstract to plain text, writing its inline symbols as Unicode."""
    abstract = tex.split(r"\begin{abstract}", 1)[1].split(r"\end{abstract}", 1)[0]
    for before, after in ABSTRACT_MATH:
        abstract = abstract.replace(before, after)
    abstract = pandoc(abstract, "plain")
    require(len(abstract) > 200 and not re.search(r"[\\$]", abstract), "Review abstract conversion")
    return abstract


def generate(tag, pdf, out):
    require(re.fullmatch(r"v\d+\.\d+\.\d+", tag), "Use a stable vX.Y.Z release")
    commit = git("rev-parse", "HEAD")
    require(git("rev-parse", f"refs/tags/{tag}^{{commit}}") == commit, "Tag does not point at HEAD")
    require(not git("status", "--porcelain", "--untracked-files=no"), "Tracked files changed")
    cff = yaml.safe_load((ROOT / "CITATION.cff").read_bytes())
    require(cff["version"] == tag[1:] and cff["repository-code"] == BASE
            and cff["license"] == "Apache-2.0", "Review CFF version, repository or licence")
    author, = cff["authors"]
    name = author["given-names"] + " " + author["family-names"]
    require(name == "David S. Edgeley" and author["affiliation"] == "Independent Researcher"
            and author["orcid"] == "https://orcid.org/0009-0005-9120-0802", "Review authorship")
    title = cff["title"]
    tex = (ROOT / TEX).read_text()
    abstract = plain_abstract(tex)
    pdf_bytes = pdf.read_bytes()
    text = subprocess.check_output(["pdftotext", "-", "-"], input=pdf_bytes, timeout=30).decode()
    verify_version(tag, tex, text)
    require(normal(title) in normal(tex) and normal(title) in normal(text[:1000])
            and normal(name) in normal(text[:1000]) and author["orcid"] in text[:1000],
            "Manuscript and CFF identity mismatch")
    require(normal(abstract) in normal(text), "TeX and PDF abstracts differ")
    html, body, ai = render(tex)
    # This paired trust check also detects a different version's PDF with an unchanged abstract.
    require(normal(ai) in normal(text), "TeX and PDF disclosures differ")
    editorial = json.loads(EDITORIAL.read_bytes())
    results = catalogue(editorial.pop("results"), commit)
    record = dict(
        id="lean", title=title, authors=[name], affiliation=author["affiliation"],
        abstract=abstract, **editorial, ai=ai, license=cff["license"], repo=REPO,
        commit=commit, version=tag, results=results,
        verification="Check out the pinned commit. With Elan and Python 3 installed, run lake exe cache get, "
                     "then lake build, then lake build PseudoRiemannian.Test.Audit PseudoRiemannian.Test.FullAudit. "
                     "Run python3 scripts/kernel_replay.py --jobs 3 to replay the library proofs. "
                     "Inspect the definitions listed in PseudoRiemannian/MainResults.lean alongside each theorem.",
    )
    markdown = (f"# {title}\n\n{name} · {author['affiliation']} · [ORCID]({author['orcid']})\n\n"
                f"[{tag}]({BASE}/releases/tag/{tag}) · [Apache 2.0]({BASE}/blob/{commit}/LICENSE). "
                "Converted from the released LaTeX with Pandoc. Citations and layout have been reformatted.\n\n"
                f"## Abstract\n\n{abstract}\n\n{body}\n")
    outputs = {"manuscript.html": (html + "\n").encode(), "manuscript.md": markdown.encode()}
    files = {**outputs, "paper.pdf": pdf_bytes, "paper.tex": (ROOT / TEX).read_bytes(),
             "references.bib": (ROOT / BIB).read_bytes(), "LICENSE.txt": (ROOT / "LICENSE").read_bytes()}
    packet = {"record": record, "sha256": {name: digest(data) for name, data in files.items()}}
    outputs["publication.json"] = (json.dumps(packet, indent=2, ensure_ascii=False) + "\n").encode()
    out.mkdir(exist_ok=True, parents=True)
    for filename, data in outputs.items():
        (out / filename).write_bytes(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--pdf", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    generate(args.tag, args.pdf, args.out)
