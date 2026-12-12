"""Offline checks for the publication exporter. Run from the repository root."""
import json
import unittest

from publication import generate as gen


class PublicationTests(unittest.TestCase):
    def test_version_marker(self):
        tag = "v0.5.1"
        tex = r"\paragraph{Artifact.} Release \lean{v0.5.1}."
        gen.verify_version(tag, tex, "Release v0.5.1.")
        for invalid in ("v0.5.10", "v0.5.1.1", "v0.5.1-rc1", "v0.5.1+build"):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                gen.verify_version(tag, tex, "Release " + invalid)
        for invalid in (r"\section{History} Release v0.5.1", tex + " Release v0.6.0"):
            with self.assertRaises(ValueError):
                gen.verify_version(tag, invalid, "Release v0.5.1.")

    def test_catalogue(self):
        commit = gen.git("rev-parse", "HEAD")
        entries = json.loads(gen.EDITORIAL.read_bytes())["results"]
        results = gen.catalogue(entries, commit)
        lines = (gen.ROOT / gen.INDEX).read_text().splitlines()
        for result in results:
            path, span = result["source"].split("#L")
            self.assertEqual(path, f"{gen.BASE}/blob/{commit}/{gen.INDEX}")
            start, end = map(int, span.split("-L"))
            self.assertIn(result["statement"], "\n".join(lines[start - 1:end]))
            self.assertIn(f"/blob/{commit}/", result["proofUrl"])
        entries[results[0]["declaration"]]["statementSha256"] = "obsolete"
        with self.assertRaisesRegex(ValueError, "Review changed statement"):
            gen.catalogue(entries, commit)

    def test_abstract(self):
        tex = (gen.ROOT / gen.TEX).read_text()
        abstract = gen.plain_abstract(tex)
        for before, after in gen.ABSTRACT_MATH:
            if before in tex.split(r"\end{abstract}", 1)[0]:
                self.assertIn(after, abstract)
        for symbol in ("C⁴", "C¹", "C³"):
            self.assertIn(symbol, abstract)
        self.assertNotRegex(abstract, r"[\\$^]")
        with self.assertRaisesRegex(ValueError, "Review abstract conversion"):
            gen.plain_abstract(r"\begin{abstract}Too short.\end{abstract}")

    def test_manuscript(self):
        tex = (gen.ROOT / gen.TEX).read_text()
        html, markdown, ai = gen.render(tex)
        self.assertIn('id="sec:method"', html)
        self.assertIn("## References", markdown)
        self.assertGreater(len(ai), 100)


if __name__ == "__main__":
    unittest.main()
