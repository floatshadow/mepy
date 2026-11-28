"""Build the Logics Playground static site."""

import fcntl
import os
import re
import shutil
import tomllib
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.parse import quote, unquote, urlsplit, urlunsplit

from bs4 import BeautifulSoup
from jinja2 import Environment, FileSystemLoader, select_autoescape
from markdown_it import MarkdownIt

from links import check_links
from proofs import PROOF_ASSETS, render_proofs

ROOT = Path(__file__).resolve().parents[1]
TOPICS_CONFIG = Path("site/topics.toml")
HOME = Path("logic/index.html")
ASSETS = HOME.parent / "assets"
STATIC_SUFFIXES = {".png", ".jpg", ".jpeg", ".svg", ".gif", ".webp", ".pdf"}


@dataclass
class Chapter:
    title: str
    source: Path
    page: Path


@dataclass
class Topic:
    title: str
    summary: str
    folder: Path
    page: Path
    groups: dict[str, list[Chapter]]

    @property
    def chapters(self):
        return [chapter for group in self.groups.values() for chapter in group]


def load_topic(folder: Path, sources: list[Path], config: dict) -> Topic:
    slug = config.get("slug", folder.name)
    if not re.fullmatch(r"[A-Za-z0-9_]+(?:-[A-Za-z0-9_]+)*", slug) or slug.casefold() == "assets":
        raise ValueError(f"{folder}: invalid or reserved topic slug {slug!r}")
    page = HOME.parent / slug / "index.html"
    titles = config.get("titles", {})
    remaining = {str(src.relative_to(folder).with_suffix("")): src for src in sorted(sources)}
    groups: dict[str, list[Chapter]] = {}

    def add(group: str, name: str) -> None:
        if name not in remaining:
            raise ValueError(f"{TOPICS_CONFIG} [{folder.name}]: missing or repeated chapter {name!r}")
        source = remaining.pop(name)
        title = titles.get(name, titles.get(source.stem, source.stem))
        output = (page.parent / source.relative_to(folder)).with_suffix(".html")
        if output == page:
            raise ValueError(f"{source}: index.html is reserved for the topic guide")
        groups.setdefault(group, []).append(Chapter(title, source, output))

    for label, names in config.get("chapters", {}).items():
        for name in names:
            add(label, name)
    for name in list(remaining):
        add(Path(name).parent.name or "Chapters", name)
    return Topic(config.get("title", folder.name), config.get("summary", ""), folder, page, groups)


def relative_url(page: Path, target: Path) -> str:
    return quote(os.path.relpath(target, page.parent))


def render_guide(topic: Topic, routes: dict[Path, Path], stage: Path) -> str:
    readme = topic.folder / "README.md"
    if not readme.exists():
        return ""
    md = MarkdownIt("commonmark").enable("table")
    soup = BeautifulSoup(md.render(readme.read_text()), "html.parser")
    seen: set[str] = set()
    for heading in soup.find_all(re.compile(r"^h[1-6]$")):
        base = re.sub(r"[^\w -]", "", heading.get_text().lower()).replace(" ", "-")
        anchor, number = base, 0
        while anchor in seen:
            number += 1
            anchor = f"{base}-{number}"
        heading["id"] = anchor
        seen.add(anchor)
    first_heading = soup.find("h1")
    if first_heading:
        # The template supplies the title; preserve the README heading's anchor.
        first_heading.name = "a"
        first_heading.clear()
    for tag in soup.select("a[href], img[src]"):
        attr = "href" if tag.name == "a" else "src"
        url = urlsplit(tag[attr])
        if not url.path or url.scheme or url.netloc:
            continue
        try:
            source = (topic.folder / unquote(url.path)).resolve().relative_to(ROOT)
        except ValueError as exc:
            raise ValueError(f"{readme}: local link escapes project root {tag[attr]!r}") from exc
        target = routes.get(source)
        if target is None:
            try:
                relative = source.relative_to(topic.folder)
            except ValueError as exc:
                raise ValueError(f"{readme}: unknown local link {tag[attr]!r}") from exc
            if not source.is_file() or source.suffix.lower() not in STATIC_SUFFIXES:
                raise ValueError(f"{readme}: unknown local link {tag[attr]!r}")
            target = topic.page.parent / relative
            (stage / target).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, stage / target)
        tag[attr] = urlunsplit(("", "", relative_url(topic.page, target), url.query, url.fragment))
    return str(soup)


def assemble(stage: Path, proofs: dict[Path, Path], assets_dir: Path) -> None:
    template = Environment(
        loader=FileSystemLoader("site"),
        autoescape=select_autoescape(),
    ).get_template("page.html")
    all_configs = tomllib.loads(TOPICS_CONFIG.read_text()) if TOPICS_CONFIG.exists() else {}
    by_folder: dict[Path, list[Path]] = {}
    for source in proofs:
        namespace, *_ = source.relative_to("theories").parts
        by_folder.setdefault(Path("theories") / namespace, []).append(source)
    unknown = set(all_configs) - {folder.name for folder in by_folder}
    if unknown:
        raise ValueError(f"{TOPICS_CONFIG}: unknown topic(s) {sorted(unknown)}")
    topics = [
        load_topic(folder, sources, all_configs.get(folder.name, {}))
        for folder, sources in sorted(by_folder.items())
    ]
    if not topics or len({topic.page for topic in topics}) != len(topics):
        raise ValueError("The site needs at least one topic and unique topic slugs")
    routes = {chapter.source: chapter.page for topic in topics for chapter in topic.chapters}
    routes.update({topic.folder / "README.md": topic.page for topic in topics})

    def render_page(target: Path, **context) -> None:
        output = stage / target
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(
            template.render(
                topics=topics,
                home=HOME,
                assets=ASSETS,
                url=lambda path: relative_url(target, path),
                **context,
            )
        )

    (stage / ASSETS).mkdir(parents=True)
    shutil.copyfile("site/site.css", stage / ASSETS / "site.css")
    for asset in PROOF_ASSETS:
        shutil.copyfile(assets_dir / asset, stage / ASSETS / asset)
    render_page(HOME, title="Logics Playground")
    for topic in topics:
        render_page(topic.page, title=topic.title, topic=topic, content=render_guide(topic, routes, stage))
        chapters = topic.chapters
        for i, chapter in enumerate(chapters):
            soup = BeautifulSoup(proofs[chapter.source].read_text(), "html.parser")
            article = soup.select_one("article.alectryon-root")
            if article is None:
                raise ValueError(f"{chapter.source}: missing Alectryon proof output")
            source_page = chapter.page.with_suffix(".v")
            render_page(
                chapter.page,
                title=chapter.title,
                topic=topic,
                chapter=chapter,
                source=source_page,
                previous=chapters[i - 1] if i else None,
                following=chapters[i + 1] if i + 1 < len(chapters) else None,
                content=str(article),
            )
            shutil.copyfile(chapter.source, stage / source_page)
    (stage / "index.html").write_text(
        '<!doctype html><html lang="en"><meta charset="utf-8"><title>Logics Playground</title>'
        '<meta http-equiv="refresh" content="0; url=logic/index.html">'
        '<a href="logic/index.html">Logics Playground</a></html>\n'
    )


def main() -> None:
    os.chdir(ROOT)
    Path("_build").mkdir(exist_ok=True)
    with Path("_build/site.lock").open("a") as lock, TemporaryDirectory(dir="_build") as work:
        fcntl.flock(lock, fcntl.LOCK_EX)
        work_path = Path(work)
        proofs, assets_dir = render_proofs(work_path / "proofs")
        stage = work_path / "site"
        assemble(stage, proofs, assets_dir)
        check_links(stage)
        output = Path("_site")
        if output.exists():
            output.rename(work_path / "previous")
        stage.rename(output)
    print("Site ready at _site/logic/index.html")


if __name__ == "__main__":
    main()
