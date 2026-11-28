"""Check local files and fragment targets before publishing the rendered tree."""

import re
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit


class References(HTMLParser):
    def __init__(self):
        super().__init__()
        self.anchors = set()
        self.urls = []

    def handle_starttag(self, tag, attrs):
        for name, value in attrs:
            if not value:
                continue
            if name == "id" or (name == "name" and tag == "a"):
                self.anchors.add(value)
            if name in {"href", "src"}:
                self.urls.append(value)


def check_links(site):
    site = site.resolve()
    documents = {}
    refs = []
    for path in sorted(site.rglob("*.html")):
        document = References()
        document.feed(path.read_text())
        documents[path] = document.anchors
        refs.extend((path, url) for url in document.urls)
    for path in sorted(site.rglob("*.css")):
        for url in re.findall(r"""url\(\s*['"]?([^)'"]+)['"]?\s*\)""", path.read_text()):
            refs.append((path, url))

    errors = []
    checked = 0
    for origin, url in refs:
        parts = urlsplit(url)
        if parts.scheme or parts.netloc:
            continue
        checked += 1
        target = (origin.parent / unquote(parts.path)).resolve() if parts.path else origin
        if target.is_dir():
            target /= "index.html"
        if parts.path.startswith("/") or not target.is_relative_to(site) or not target.is_file():
            errors.append(f"{origin.relative_to(site)}: missing or non-relative target {url}")
        elif parts.fragment and target in documents and unquote(parts.fragment) not in documents[target]:
            errors.append(f"{origin.relative_to(site)}: missing anchor {url}")
    if errors:
        raise ValueError("\n".join(errors))
    print(f"Checked {checked} local references across {len(documents)} HTML pages.")
