"""Select the latest published stable version for read-only rehearsals."""

import json
import re
import sys


def select_release(pages):
    candidates = (
        release
        for page in pages
        for release in page
        if release["draft"] is False
        and release["prerelease"] is False
        and release["published_at"]
        and re.fullmatch(r"v[0-9]+\.[0-9]+\.[0-9]+", release["tag_name"])
    )
    # GitHub supplies UTC timestamps in a fixed ISO 8601 format.
    latest = max(candidates, key=lambda r: (r["published_at"], r["id"]), default=None)
    if latest is None:
        raise ValueError("No published stable vX.Y.Z release available for rehearsal")
    return latest


if __name__ == "__main__":
    json.dump(select_release(json.load(sys.stdin)), sys.stdout)
