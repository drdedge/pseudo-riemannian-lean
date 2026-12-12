# Publication assets

The exporter prepares three files for a stable release. It works offline and never creates a release, writes to Git, submits a manuscript or runs Lean. Run it from the repository root with Python 3.10+, PyYAML, Git, Pandoc (tested with 3.1.11.1) and Poppler’s `pdftotext`.

## Before tagging

1. Update `CITATION.cff` with the software version without the leading `v`. Put the matching version in the manuscript’s abstract or first Artifact paragraph, for example `\paragraph{Artifact.} Release \lean{vX.Y.Z} ...`. Substitute the actual version. A historical reference elsewhere is insufficient. Keep the author, title, ORCID and licence consistent, and update the disclosure under `\label{sec:method}`.
2. Review the scientific summaries in `publication/editorial.json`, especially if definitions, scope or limitations changed. They describe selected results. The exporter extracts statements and direct proof locations from Lean, and the abstract and disclosure from the manuscript. It does not infer findings from release notes.
3. For each new `main_*` restatement in `PseudoRiemannian/MainResults.lean`, add its fully qualified declaration to the editorial file. Copy the field structure of an existing entry. Give it a unique permanent URL slug, identify the direct proof by its fully qualified name and include the declaration in the axiom audit. Preserve existing slugs. The statement fingerprint is SHA-256 of the UTF-8 declaration up to but excluding ` :=` before the proof, with whitespace collapsed to single spaces. The exporter prints the new fingerprint on mismatch. Review the statement, hypotheses and explanation before accepting it. A renamed or missing theorem, changed proof name or unsupported syntax requires review.
4. Run `python -B -m unittest publication.test_generate`. Check the mathematical notation, references and source links. Build the PDF using [the paper instructions](../paper/README.md) and ensure the release commit has passed the Lean build and audit.

## Reproduce the packet

Use a clean checkout of the exact stable tag with the local Git tag available. Use the exact PDF bytes intended for the release. For example, with shell variables set to the tag name, PDF path and a fresh output directory, run

```sh
python publication/generate.py --tag "$TAG" --pdf "$PDF" --out "$OUT"
```

The generated `publication.json` pairs the record with SHA-256 digests of the PDF, TeX, bibliography, licence, `manuscript.html` and `manuscript.md`. HTML starts at the introduction because the publication page supplies the title and abstract. Markdown includes its own front matter. The release assets are the three generated files alongside `pseudo-riemannian-lean.pdf`. Release dates and history come from the public releases API downstream.

If generation fails, retain the last published version and review the cause. For an already published version with incorrect source or PDF, use a corrected new release. The site separately validates the public release, digests, workflow status, transcripts, proof links and citation data before deployment.

## Automatic publication

Publish a normal stable GitHub release from the reviewed, merged commit. [Publication assets](../.github/workflows/publication.yml) runs on the published event and attaches the three files to that existing release. If the release has no PDF, the job builds it from the tagged paper with pdfLaTeX and BibTeX. Otherwise it uses the attached PDF. The website checks releases daily. It retains its last verified edition until validation succeeds.

For a read-only rehearsal choose **Actions → Publication assets → Run workflow**. This runs tests and exports the latest stable public version twice using its tagged tooling or the first reviewed exporter for legacy tags. The rehearsal selects the most recently published non-draft, non-prerelease `vX.Y.Z` across all release pages, even if GitHub marks a research build as latest. Only a published release event can run the attachment job. Existing files must match by SHA-256. A failed run can be retried without overwriting assets. For immutable releases, generate and attach the files to the draft before publishing. Releases created by another workflow using the default GitHub token do not trigger a published event.
