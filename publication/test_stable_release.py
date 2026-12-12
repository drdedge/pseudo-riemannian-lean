"""Exercise the release selector without network access."""

import unittest

from publication.stable_release import select_release


class RehearsalTests(unittest.TestCase):
    def test_select_across_pages(self):
        stable = dict(id=3, draft=False, prerelease=False, published_at="2026-12-09T01:00:00Z",
                      tag_name="v0.5.0", assets=[{"name": "paper.pdf"}])
        newer = dict(stable, id=4, published_at="2026-12-10T01:00:00Z")
        excluded = [
            dict(newer, tag_name="v0.5.0-research.abcdef0"),
            dict(newer, tag_name="v0.5.1", prerelease=True),
            dict(newer, tag_name="v0.5.2", draft=True),
            dict(newer, published_at=None),
        ]
        older = dict(stable, id=2, published_at="2026-12-07T01:00:00Z", tag_name="v0.4.2")
        self.assertEqual(select_release([excluded, [stable, older]]), stable)
        with self.assertRaisesRegex(ValueError, "No published stable"):
            select_release([excluded, []])
