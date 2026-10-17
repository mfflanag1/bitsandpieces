#!/usr/bin/env python3
"""Markdown-to-PDF helpers for the brief (copied from the source project; one change:
"## Appendix" lines render as section headings)."""

from __future__ import annotations

import argparse
import html
import io
import re
from pathlib import Path

from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER, TA_LEFT
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.units import inch
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import (
    Image,
    KeepTogether,
    Paragraph,
    SimpleDocTemplate,
    Spacer,
    Table,
    TableStyle,
)

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "docs/measured_intangibles_circulation_manuscript.md"
OUTPUT = ROOT / "output/pdf/measured_intangibles_ipm_reading_copy_v2.pdf"
FONT_DIR = Path("/System/Library/Fonts/Supplemental")
PAGE_WIDTH, PAGE_HEIGHT = letter
MARGIN = 0.78 * inch
TEXT_WIDTH = PAGE_WIDTH - 2 * MARGIN
INK = colors.HexColor("#1C2730")
MUTED = colors.HexColor("#5D6972")
ACCENT = colors.HexColor("#234F69")


class ReadingCopyError(ValueError):
    """The source or frozen PDF cannot be rendered as declared."""


class InvariantCanvas(Canvas):
    def __init__(self, *args, **kwargs):
        kwargs.pop("invariant", None)
        super().__init__(*args, invariant=1, **kwargs)
        self.setTitle("Measured Intangible Capital in Growth Slowdowns")
        self.setAuthor("")
        self.setSubject("Anonymous measurement-note reading copy; not submitted")


def _fonts() -> None:
    faces = {
        "Georgia": "Georgia.ttf",
        "Georgia-Bold": "Georgia Bold.ttf",
        "Georgia-Italic": "Georgia Italic.ttf",
        "Georgia-BoldItalic": "Georgia Bold Italic.ttf",
    }
    for face, filename in faces.items():
        if face not in pdfmetrics.getRegisteredFontNames():
            path = FONT_DIR / filename
            if not path.is_file():
                raise ReadingCopyError(f"required typeface missing: {path}")
            pdfmetrics.registerFont(TTFont(face, str(path)))
    pdfmetrics.registerFontFamily(
        "Georgia", normal="Georgia", bold="Georgia-Bold",
        italic="Georgia-Italic", boldItalic="Georgia-BoldItalic",
    )


def _styles() -> dict[str, ParagraphStyle]:
    base = dict(fontName="Georgia", allowWidows=0,
                allowOrphans=0, splitLongWords=1)
    return {
        "title": ParagraphStyle("title", fontName="Georgia-Bold", fontSize=19,
                                leading=23, alignment=TA_LEFT, spaceAfter=9,
                                textColor=INK),
        "subtitle": ParagraphStyle("subtitle", fontName="Georgia", fontSize=12,
                                   leading=16, spaceAfter=13, textColor=ACCENT),
        "meta": ParagraphStyle("meta", **base, fontSize=8.7, leading=12,
                               textColor=MUTED, spaceAfter=10),
        "abstract_label": ParagraphStyle("abstract_label", fontName="Georgia-Bold",
                                         fontSize=10.5, leading=14, textColor=ACCENT,
                                         spaceBefore=5, spaceAfter=5),
        "abstract": ParagraphStyle("abstract", **base, fontSize=9.4,
                                   leading=13.5, leftIndent=12, rightIndent=12,
                                   spaceAfter=16, textColor=INK),
        "heading": ParagraphStyle("heading", fontName="Georgia-Bold",
                                  fontSize=12.2, leading=16.2, textColor=ACCENT,
                                  spaceBefore=17, spaceAfter=7,
                                  keepWithNext=True),
        "body": ParagraphStyle("body", **base, fontSize=9.7, leading=14.6,
                               spaceAfter=8, textColor=INK),
        "equation": ParagraphStyle("equation", fontName="Georgia", fontSize=10.8,
                                   leading=16, alignment=TA_CENTER,
                                   textColor=INK, spaceBefore=5, spaceAfter=10),
        "caption": ParagraphStyle("caption", fontName="Georgia-Italic",
                                  fontSize=8.5, leading=11, alignment=TA_CENTER,
                                  textColor=MUTED, spaceBefore=5, spaceAfter=10),
        "table_head": ParagraphStyle("table_head", fontName="Georgia-Bold",
                                     fontSize=7.6, leading=10, textColor=INK),
        "table_cell": ParagraphStyle("table_cell", fontName="Georgia",
                                     fontSize=7.8, leading=10.6, textColor=INK),
        "reference": ParagraphStyle("reference", **base, fontSize=8.8,
                                    leading=12.2, leftIndent=15,
                                    firstLineIndent=-15, spaceAfter=5),
    }


def _normalize_dashes(value: str) -> str:
    return value.translate(str.maketrans({"–": "-", "—": "--", "−": "-", "‑": "-"}))


def _tex(value: str) -> str:
    def group(text: str, start: int) -> tuple[str, int]:
        if start >= len(text) or text[start] != "{":
            raise ReadingCopyError("malformed TeX fraction")
        depth = 0
        for index in range(start, len(text)):
            if text[index] == "{":
                depth += 1
            elif text[index] == "}":
                depth -= 1
                if depth == 0:
                    return text[start + 1:index], index + 1
        raise ReadingCopyError("unclosed TeX fraction")

    while "\\frac{" in value:
        start = value.index("\\frac{")
        numerator, after_num = group(value, start + len("\\frac"))
        denominator, after_den = group(value, after_num)
        value = value[:start] + f"({numerator}) / ({denominator})" + value[after_den:]
    value = html.escape(_normalize_dashes(value))
    for command, symbol in ((r"\sigma", "σ"), (r"\gamma", "γ"),
                            (r"\Delta", "Δ"), (r"\times", "×"),
                            (r"\qquad", "<br/>")):
        value = value.replace(command, symbol)
    value = re.sub(r"_\{([^{}]+)\}", r"<sub>\1</sub>", value)
    value = re.sub(r"_([A-Za-z])", r"<sub>\1</sub>", value)
    return value.replace("\\", "").replace("{", "").replace("}", "")


TOKEN = re.compile(r"\[([^\]]+)\]\((https?://[^)]+)\)|\\\((.*?)\\\)|\*\*(.*?)\*\*|\*(.*?)\*", re.DOTALL)


def _rich(value: str) -> str:
    value = re.sub(r"(?<=-)\s+(?=[A-Za-z])", "", value)
    value = _normalize_dashes(value)
    output: list[str] = []
    cursor = 0
    for match in TOKEN.finditer(value):
        output.append(html.escape(value[cursor:match.start()]))
        label, url, math, bold, italic = match.groups()
        if label is not None:
            output.append(f'<link href="{html.escape(url, quote=True)}" color="#234F69">{html.escape(label)}</link>')
        elif math is not None:
            output.append(f'<font color="#253F50">{_tex(math)}</font>')
        elif bold is not None:
            output.append(f"<b>{html.escape(bold)}</b>")
        elif italic is not None:
            output.append(f"<i>{html.escape(italic)}</i>")
        cursor = match.end()
    output.append(html.escape(value[cursor:]))
    return "".join(output)


def _page(canvas: Canvas, doc: SimpleDocTemplate) -> None:
    canvas.saveState()
    canvas.setStrokeColor(colors.HexColor("#CDD5D9"))
    canvas.setLineWidth(0.4)
    canvas.line(MARGIN, PAGE_HEIGHT - 0.54 * inch,
                PAGE_WIDTH - MARGIN, PAGE_HEIGHT - 0.54 * inch)
    canvas.setFont("Georgia", 8)
    canvas.setFillColor(MUTED)
    if doc.page > 1:
        canvas.drawString(MARGIN, PAGE_HEIGHT - 0.45 * inch,
                          "Measured Intangible Capital in Growth Slowdowns")
    canvas.drawString(MARGIN, 0.43 * inch, "Anonymous IPM-decision reading copy - October 2026")
    canvas.drawRightString(PAGE_WIDTH - MARGIN, 0.43 * inch, str(doc.page))
    canvas.restoreState()


def _paragraph(lines: list[str], style: ParagraphStyle) -> Paragraph:
    return Paragraph(_rich(" ".join(part.strip() for part in lines)), style)


def _table(lines: list[str], styles: dict[str, ParagraphStyle]) -> Table:
    rows = [[cell.strip() for cell in line.strip().strip("|").split("|")]
            for line in lines]
    rows = [row for row in rows if not all(re.fullmatch(r"[:\- ]+", cell) for cell in row)]
    if not rows or any(len(row) != len(rows[0]) for row in rows):
        raise ReadingCopyError("malformed manuscript table")
    if len(rows[0]) != 4:
        raise ReadingCopyError("this reading copy expects four-column tables")
    proportions = [0.33, 0.25, 0.25, 0.17] if rows[0][0].startswith("Account") else [0.21, 0.24, 0.26, 0.29]
    body = [[Paragraph(_rich(cell), styles["table_head" if row_index == 0 else "table_cell"])
             for cell in row] for row_index, row in enumerate(rows)]
    table = Table(body, colWidths=[TEXT_WIDTH * share for share in proportions],
                  repeatRows=1, hAlign="LEFT")
    table.setStyle(TableStyle([
        ("BACKGROUND", (0, 0), (-1, 0), colors.HexColor("#EDF2F4")),
        ("ROWBACKGROUNDS", (0, 1), (-1, -1), [colors.white, colors.HexColor("#F8FAFB")]),
        ("LINEBELOW", (0, 0), (-1, 0), 0.7, colors.HexColor("#AEBCC3")),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 6),
        ("TOPPADDING", (0, 0), (-1, -1), 6),
        ("LEFTPADDING", (0, 0), (-1, -1), 6),
        ("RIGHTPADDING", (0, 0), (-1, -1), 6),
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
    ]))
    return table


def _story() -> list[object]:
    if not SOURCE.is_file():
        raise ReadingCopyError(f"missing manuscript: {SOURCE}")
    lines = SOURCE.read_text(encoding="utf-8").splitlines()
    if "[AUTHOR" in "\n".join(lines) or "/Users/" in "\n".join(lines):
        raise ReadingCopyError("author placeholder or local path in anonymous source")
    styles = _styles()
    story: list[object] = []
    index = 0
    in_abstract = False
    figure_number = 0
    while index < len(lines):
        line = lines[index].strip()
        if not line:
            index += 1
            continue
        if line.startswith("# "):
            story.append(Paragraph(_rich(line[2:]), styles["title"]))
            index += 1
            continue
        if line.startswith("## ") and not re.match(r"## ([0-9]|Appendix)", line):
            if line == "## References":
                story.append(Paragraph("References", styles["heading"]))
            else:
                story.append(Paragraph(_rich(line[3:]), styles["subtitle"]))
            in_abstract = False
            index += 1
            continue
        if line.startswith("## "):
            story.append(Paragraph(_rich(line[3:]), styles["heading"]))
            in_abstract = False
            index += 1
            continue
        if line.startswith("### Abstract"):
            story.append(Paragraph("Abstract", styles["abstract_label"]))
            in_abstract = True
            index += 1
            continue
        if line.startswith("**Anonymous "):
            metadata = []
            while index < len(lines) and lines[index].strip():
                metadata.append(lines[index].strip().rstrip())
                index += 1
            story.append(Paragraph("<br/>".join(_rich(item) for item in metadata), styles["meta"]))
            continue
        if line.startswith("\\["):
            equation = []
            index += 1
            while index < len(lines) and lines[index].strip() != "\\]":
                equation.append(lines[index].strip())
                index += 1
            if index >= len(lines):
                raise ReadingCopyError("unclosed display equation")
            story.append(Paragraph(_tex(" ".join(equation)), styles["equation"]))
            index += 1
            continue
        image_match = re.fullmatch(r"!\[([^\]]+)\]\(([^)]+)\)", line)
        if image_match:
            caption, relative = image_match.groups()
            path = (SOURCE.parent / relative).resolve()
            if not path.is_file() or ROOT not in path.parents:
                raise ReadingCopyError(f"missing or external image: {relative}")
            figure_number += 1
            draw_width = (5.65 if figure_number == 1 else 4.75) * inch
            from reportlab.lib.utils import ImageReader
            width, height = ImageReader(str(path)).getSize()
            figure = Image(str(path), width=draw_width, height=draw_width * height / width,
                           hAlign="CENTER")
            story.append(KeepTogether([Spacer(1, 6), figure,
                                       Paragraph(f"Figure {figure_number}. {html.escape(caption)}",
                                                 styles["caption"])]))
            index += 1
            continue
        if line.startswith("|"):
            table_lines = []
            while index < len(lines) and lines[index].strip().startswith("|"):
                table_lines.append(lines[index].strip())
                index += 1
            story.extend([Spacer(1, 5), KeepTogether([_table(table_lines, styles)]), Spacer(1, 8)])
            continue
        if line.startswith("- "):
            item = [line[2:]]
            index += 1
            while index < len(lines) and lines[index].startswith("  "):
                item.append(lines[index].strip())
                index += 1
            story.append(Paragraph("- " + _rich(" ".join(item)), styles["reference"]))
            continue
        paragraph = [line]
        index += 1
        while index < len(lines) and lines[index].strip() and not lines[index].startswith(("#", "|", "![", "\\[", "- ")):
            paragraph.append(lines[index].strip())
            index += 1
        rendered = _paragraph(paragraph, styles["abstract" if in_abstract else "body"])
        if paragraph[0].startswith("The review packet contains this anonymous manuscript"):
            story.append(KeepTogether([rendered]))
        else:
            story.append(rendered)
    if figure_number != 2:
        raise ReadingCopyError(f"expected two source figures, found {figure_number}")
    return story


def render_bytes() -> bytes:
    _fonts()
    buffer = io.BytesIO()
    doc = SimpleDocTemplate(buffer, pagesize=letter, leftMargin=MARGIN,
                            rightMargin=MARGIN, topMargin=0.68 * inch,
                            bottomMargin=0.68 * inch, title="Measured Intangible Capital in Growth Slowdowns",
                            author="", subject="Anonymous measurement-note reading copy; not submitted")
    doc.build(_story(), onFirstPage=_page, onLaterPages=_page,
              canvasmaker=InvariantCanvas)
    return buffer.getvalue()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = render_bytes()
    if args.check:
        if not OUTPUT.is_file() or OUTPUT.read_bytes() != data:
            raise ReadingCopyError("reading-copy PDF is missing or stale")
    else:
        OUTPUT.parent.mkdir(parents=True, exist_ok=True)
        OUTPUT.write_bytes(data)
    print(f"{OUTPUT} ({len(data)} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
