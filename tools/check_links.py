"""Check the repository's local Markdown paths, headings and source line links.

Build the path set with original casing, so checks on Windows also catch
broken links on GitHub. Some immutable excerpts retain the relative paths of
a larger tree. Only accept those paths against a byte-identical complete copy.
"""

from collections import Counter
import csv
from functools import lru_cache
import os
from pathlib import Path
import posixpath
import re
import unicodedata
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
SKIP = {".git", ".lake", "__pycache__", "node_modules", "scratch", "target"}
FENCE = re.compile(r"^ {0,3}([~]{3,}|[\x60]{3,})[^\n]*\n.*?^ {0,3}\1[ \t]*$", re.M | re.S)
LINK = re.compile(
    r'\[[^\]\n]*?\]\(<?([^\s<>]+?)>?(?:\s+"[^"]*")?\)'
    r'|^ {0,3}\[[^\]\n]+\]: +<?([^ \n>]+)'
    r'|(?:href|src)="([^"]+)"', re.M
)


def tree(root):
    paths = {"."}
    for path, folders, files in os.walk(root):
        folders[:] = [f for f in folders if f not in SKIP and not f.startswith(".venv")
                      and not (Path(path) / f).is_symlink()]
        base = Path(path).relative_to(root)
        paths.update((base / name).as_posix() for name in folders + files)
    return paths


def heading(text):
    text = re.sub(r"\[([^\]]*)\]\([^)]+\)", r"\1", text).strip().lower()
    text = re.sub(r"<[^>]+>", "", text)
    return "".join("-" if c == " " else c for c in text
                   if c in "- _" or c.isalnum() or unicodedata.category(c).startswith("M"))


def anchors(text):
    found = set(re.findall(r"""(?:name|id)=['"]([^'"]+)""", text))
    for title in re.findall(r"^#{1,6}[ \t]+(.+)$", text, re.M):
        base = slug = heading(title)
        suffix = 0
        while slug in found:
            suffix += 1
            slug = f"{base}-{suffix}"
        found.add(slug)
    return found


def target(doc, path, paths):
    dest = posixpath.normpath(posixpath.join(posixpath.dirname(doc), path)) if path else doc
    if dest not in paths:
        return None
    readme = posixpath.join(dest, "README.md") if dest != "." else "README.md"
    return readme if readme in paths else dest


def declaration_line(source, label):
    """Match the one-namespace convention used by the active Lean extension."""
    namespaces = re.findall(r"^namespace (\S+)", source, re.M)
    name = label.rsplit(".", 1)[-1]
    if len(namespaces) != 1 or not ("." + namespaces[0] + "." + name).endswith("." + label):
        return None
    pattern = r"^(?:theorem|lemma|def|structure|abbrev) " + re.escape(name) + r"\b"
    return next((i for i, line in enumerate(source.splitlines(), 1) if re.match(pattern, line)), None)


def catalogue_links(root, destinations):
    """Each paper, TeX source and Lake entry must be reachable directly from its guide."""
    for name, guide, fields in (
        ("papers/index.csv", "papers/README.md", ("paper", "tex")),
        ("papers/january.csv", "papers/README.md", ("paper", "tex")),
        ("tools/lean-projects.csv", "projects/README.md", ("entry",)),
    ):
        with (root / name).open(encoding="utf-8", newline="") as table:
            for row in csv.DictReader(table):
                for key in fields:
                    path = row[key] if key != "entry" else row["directory"] + "/" + row[key]
                    if path not in destinations.get(guide, set()):
                        raise SystemExit(f"{guide} needs a direct link to {path}")


def audit(root):
    paths = tree(root)
    frozen = {line.split("  ", 1)[1] for line in
              (root / "tools/snapshot.sha256").read_text(encoding="utf-8").splitlines()}
    docs = {p for p in paths if p.endswith(".md")}
    full = {p for p in docs & frozen if p.startswith("foundation/source/")}
    copies = {}
    for path in docs & frozen:
        if path.startswith("projects/"):
            matches = [p for p in full if posixpath.basename(p) == posixpath.basename(path)
                       and (root / p).read_bytes() == (root / path).read_bytes()]
            if len(matches) == 1:
                copies[path] = matches[0]

    @lru_cache(None)
    def contents(filename):
        return FENCE.sub("", (root / filename).read_text(encoding="utf-8-sig"))

    @lru_cache(None)
    def sections(filename):
        return anchors(contents(filename))

    graph, inherited, problems = {}, Counter(), []
    links = fragments = named = 0
    for doc in sorted(docs):
        graph[doc] = set()
        for match in LINK.finditer(contents(doc)):
            href = next(v for v in match.groups() if v)
            if href.startswith(("http:", "https:", "mailto:", "data:", "ftp:", "//")):
                continue
            links += 1
            path, _, fragment = href.partition("#")
            path = unquote(path.partition("?")[0])
            dest = target(doc, path, paths)
            if dest is None and doc in copies:
                dest = target(copies[doc], path, paths)
                if dest:
                    inherited[doc] += 1
            if dest is None:
                problems.append(f"{doc}: missing path or wrong case in {href}")
                continue
            graph[doc].add(dest)
            if doc not in frozen and dest.startswith("ongoing/six-point/") and dest.endswith(".lean"):
                qualified = re.match(r"\[([\w.]+\.\w+)\]\(", match[0])
                if qualified and not qualified[1].endswith(".lean"):
                    named += 1
                    label = qualified[1]
                    number = declaration_line((root / dest).read_text(encoding="utf-8"), label)
                    span = re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)
                    if number is None:
                        problems.append(f"{doc}: {label} is absent from {dest}")
                    elif not span or not int(span[1]) <= number <= int(span[2] or span[1]):
                        problems.append(f"{doc}: link {label} to {dest}#L{number}")
            if not fragment:
                continue
            fragment = unquote(fragment)
            if dest in docs:
                fragments += 1
                if fragment not in sections(dest):
                    problems.append(f"{doc}: missing section in {href}")
            elif lines := re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment):
                fragments += 1
                start, end = int(lines[1]), int(lines[2] or lines[1])
                if not 1 <= start <= end <= len((root / dest).read_bytes().splitlines()):
                    problems.append(f"{doc}: invalid source lines in {href}")
    visited, stack = set(), ["README.md"]
    while stack:
        current = stack.pop()
        if current not in visited:
            visited.add(current)
            stack.extend(graph.get(current, set()) & docs)
    for missing in sorted(docs - frozen - visited):
        problems.append(f"Guide unreachable from README.md: {missing}")
    if problems:
        raise SystemExit("\n".join(problems))
    print(f"{len(docs)} Markdown files, {links} local links, {fragments} fragments checked")
    print(f"{named} named extension links matched their Lean declaration lines")
    print(f"{sum(inherited.values())} archived references in {len(inherited)} excerpts "
          "resolved in their byte-identical foundation copies")
    return graph


if __name__ == "__main__":
    catalogue_links(ROOT, audit(ROOT))
