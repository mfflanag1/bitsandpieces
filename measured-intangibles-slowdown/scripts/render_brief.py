#!/usr/bin/env python3
"""Render brief/measured_intangibles_brief.md to brief/measured_intangibles_brief.pdf (v6)."""

from __future__ import annotations

import argparse
import io
from pathlib import Path
import sys

from reportlab.lib import colors
from reportlab.lib.pagesizes import letter
from reportlab.lib.units import inch
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph, SimpleDocTemplate

sys.path.insert(0, str(Path(__file__).resolve().parent))
import render_base as base  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "brief/measured_intangibles_brief.md"
OUTPUT = ROOT / "brief/measured_intangibles_brief.pdf"
AUTHOR = "Maxwell Flanagan"
DATE = "November 26, 2026"


class NamedCanvas(Canvas):
    def __init__(self, *args: object, **kwargs: object) -> None:
        kwargs.pop("invariant", None)
        super().__init__(*args, invariant=1, **kwargs)
        self.setTitle("Measured Intangible Capital in Growth Slowdowns")
        self.setAuthor(AUTHOR)
        self.setSubject("Working-paper measurement brief, version 6")


def _page(canvas: Canvas, doc: SimpleDocTemplate) -> None:
    canvas.saveState()
    canvas.setStrokeColor(colors.HexColor("#CDD5D9"))
    canvas.setLineWidth(0.4)
    canvas.line(base.MARGIN, base.PAGE_HEIGHT - 0.54 * inch,
                base.PAGE_WIDTH - base.MARGIN, base.PAGE_HEIGHT - 0.54 * inch)
    canvas.setFont("Georgia", 8)
    canvas.setFillColor(base.MUTED)
    if doc.page > 1:
        canvas.drawString(base.MARGIN, base.PAGE_HEIGHT - 0.45 * inch,
                          "Measured Intangible Capital in Growth Slowdowns")
    canvas.drawString(base.MARGIN, 0.43 * inch,
                      f"Working-paper measurement brief v6 - {DATE}")
    canvas.drawRightString(base.PAGE_WIDTH - base.MARGIN, 0.43 * inch, str(doc.page))
    canvas.restoreState()


def _named_story() -> list[object]:
    lines = SOURCE.read_text(encoding="utf-8").splitlines()
    if lines[:4] != [
        "# Measured Intangible Capital in Growth Slowdowns", "",
        "## An observed-asset benchmark and a conditional break-even test", "",
    ]:
        raise base.ReadingCopyError("unexpected named-brief title block")
    metadata = []
    for line in lines[4:]:
        if not line.strip():
            break
        metadata.append(line.rstrip())
    if len(metadata) != 3 or AUTHOR not in metadata[0] or "Anonymous" in metadata[0]:
        raise base.ReadingCopyError("named brief requires exactly three author/metadata lines")
    if "affiliation" in metadata[0].lower():
        raise base.ReadingCopyError("no affiliation was supplied for the named brief")
    base.SOURCE = SOURCE
    story = base._story()
    candidates = [
        index for index, item in enumerate(story)
        if isinstance(item, Paragraph) and AUTHOR in item.text
    ]
    if candidates != [2]:
        raise base.ReadingCopyError("expected one named metadata paragraph after title/subtitle")
    style = base._styles()["meta"]
    heading = metadata[0].strip().strip("*")
    if not heading.startswith(AUTHOR + ", "):
        raise base.ReadingCopyError("named brief has an unexpected byline")
    edition = heading[len(AUTHOR) + 2:]
    story[2] = Paragraph(
        "<br/>".join([f"<b>{AUTHOR}</b>", base._rich(edition)] +
                     [base._rich(line) for line in metadata[1:]]),
        style,
    )
    return story


def render_bytes() -> bytes:
    if not SOURCE.is_file():
        raise base.ReadingCopyError(f"missing named source: {SOURCE}")
    base._fonts()
    buffer = io.BytesIO()
    doc = SimpleDocTemplate(
        buffer, pagesize=letter, leftMargin=base.MARGIN, rightMargin=base.MARGIN,
        topMargin=0.68 * inch, bottomMargin=0.68 * inch,
        title="Measured Intangible Capital in Growth Slowdowns",
        author=AUTHOR, subject="Working-paper measurement brief, version 6",
    )
    doc.build(_named_story(), onFirstPage=_page, onLaterPages=_page,
              canvasmaker=NamedCanvas)
    return buffer.getvalue()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    data = render_bytes()
    target = args.output.resolve()
    if args.check:
        if not target.is_file() or target.read_bytes() != data:
            raise base.ReadingCopyError(f"named v5 PDF is missing or stale: {target}")
    else:
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    print(f"{target} ({len(data)} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
