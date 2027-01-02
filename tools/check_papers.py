"""Inspect the tracked PDFs and the January papers' pinned repository links.

Requires a Git clone with the cited commits, pypdf and fontTools. The default
reads local objects. --rebuild also needs ReportLab, Tectonic and pdftoppm.
TeX can download its bundle. No check assesses mathematical correctness.
"""

from argparse import ArgumentParser
import csv
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "https://github.com/HMarcusWH/beilinson-soule-vanishing/blob/"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def git(*args, data=None):
    return subprocess.check_output(["git", *args], cwd=ROOT, input=data,
                                   env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})


def catalogue(name):
    with (ROOT / "papers" / name).open(encoding="utf-8", newline="") as file:
        return {row["paper"]: row for row in csv.DictReader(file)}


def body(text):
    """Compare extracted text across line wrapping without dropping minus signs."""
    text = re.sub(r"(?<=[^\W\d_])-\r?\n(?=[^\W\d_])", "", text)
    return "".join(unicodedata.normalize("NFC", text).split())


def pixels(pdf, work, pages):
    with tempfile.TemporaryDirectory(dir=work) as temp:
        dest = Path(temp)
        subprocess.run(["pdftoppm", "-scale-to", "920", str(pdf), str(dest / "page")],
                       check=True)
        images = sorted(dest.glob("page*.ppm"))
        require(len(images) == pages, f"Incomplete render of {pdf.name}")
        return [sha256(image.read_bytes()).digest() for image in images]


def rebuild(row, pypdf):
    paper, source = ROOT / row["paper"], ROOT / row["tex"]
    print(f"Building {paper.name}", flush=True)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        # Keep the published PDF out of the build, including on a failed TeX run.
        for item in source.parent.iterdir():
            if item.suffix == ".tex" or item.name == "corner.pdf":
                shutil.copyfile(item, work / item.name)
        if paper.name == "Quartic-fillings.pdf":
            subprocess.run([sys.executable, "-IB", str(source.parent / "draw_path.py")],
                           cwd=work, check=True)
        tex = subprocess.run(["tectonic", "--untrusted", "--color", "never", source.name],
                             cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if tex.returncode:
            raise SystemExit(tex.stdout.decode("utf-8", errors="replace")[-2500:])
        generated = work / (source.stem + ".pdf")
        old, new = pypdf.PdfReader(paper), pypdf.PdfReader(generated)
        count = len(old.pages)
        require(len(new.pages) == count, f"Page count changed for {paper.name}")
        if pixels(paper, work, count) == pixels(generated, work, count):
            print(f"  {count} pages match at 920 pixels", flush=True)
            return True

        # The four standalone notes add running heads after TeX.
        for i, (a, b) in enumerate(zip(old.pages, new.pages, strict=True), 1):
            text = a.extract_text()
            if paper.name.startswith("BS-"):
                text, sep, header = text.rpartition("BEILINSON-SOULÉ")
                require(sep and "PROJECTIVE CYCLES" in header and
                        re.search(rf"/\s+{i}\s*$", header),
                        f"Unexpected header in {paper.name}, page {i}")
            require(body(text) and body(text) == body(b.extract_text()),
                    f"Review body text in {paper.name}, page {i}")
        print(f"  Render differs, normalized body text matches on all {count} pages", flush=True)
        return False


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true", help="typeset and compare all 35 papers")
    args = parser.parse_args()
    if args.rebuild:
        for program in ("tectonic", "pdftoppm"):
            require(shutil.which(program), f"Install {program} for --rebuild")
    try:
        import pypdf
    except ImportError:
        raise SystemExit("Install pypdf in a separate environment. See REPRODUCING.md") from None

    paths = {p.decode("utf-8") for p in git("ls-files", "-z", "--", "*.pdf").split(b"\0") if p}
    january, earlier = catalogue("january.csv"), catalogue("index.csv")
    require((january.keys() | earlier.keys()) <= paths, "Missing tracked reading copy")
    objects, counts, refs = {}, {}, set()
    for path in sorted(paths):
        file = ROOT / path
        key = sha256(file.read_bytes()).digest()
        if key not in objects or path in january:
            pdf = pypdf.PdfReader(file)
            require(not pdf.is_encrypted and len(pdf.pages), f"Empty or encrypted PDF: {path}")
            objects[key] = len(pdf.pages)
            for i, page in enumerate(pdf.pages, 1):
                content = page.get_contents()
                require(page.mediabox.width > 0 and page.mediabox.height > 0 and
                        content is not None and content.get_data().strip(),
                        f"Empty page or invalid dimensions: {path}, page {i}")
                if path in january:
                    text = page.extract_text()
                    require(text.strip() and "??" not in text and "[?]" not in text,
                            f"Check unresolved references in {path}, page {i}")
                for note in page.get("/Annots", []):
                    action = note.get_object().get("/A")
                    uri = action.get_object().get("/URI", "") if action else ""
                    require(not uri.lower().startswith("file:"), f"Local link: {path}, page {i}")
                    if path in january and uri.startswith(PREFIX):
                        target = uri[len(PREFIX):].split("#")[0]
                        require(re.fullmatch(r"[a-f0-9]{40}/[^\r\n]+", target),
                                f"Unpinned link: {uri}")
                        refs.add(target.replace("/", ":", 1))
        counts[path] = objects[key]
    for path, row in january.items():
        require(counts[path] == int(row["pages"]), f"Wrong page count: {path}")
    require(refs, "No January repository links found")
    query = "".join(ref + "\n" for ref in sorted(refs)).encode("utf-8")
    results = git("cat-file", "--batch-check", data=query).splitlines()
    for obj, line in zip(sorted(refs), results, strict=True):
        require(re.fullmatch(rb"[0-9a-f]{40} blob \d+", line), f"Missing Git blob: {obj}")
    print(f"{len(paths)} tracked PDFs, {len(objects)} distinct byte sequences")
    print(f"{sum(counts[p] for p in earlier)} earlier pages, "
          f"{sum(counts[p] for p in january)} January pages")
    print(f"{len(refs)} pinned January repository links verified using local Git objects")
    if args.rebuild:
        rows = list(january.values()) + list(earlier.values())
        exact = sum(rebuild(row, pypdf) for row in rows)
        print(f"{len(rows)} papers rebuilt, {exact} matching renders, "
              f"{len(rows) - exact} matched by extracted body text")
    print("PASS")


if __name__ == "__main__":
    main()
