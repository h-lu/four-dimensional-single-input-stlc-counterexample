"""Rebuild the manuscript and its checks using only files in this project."""
from datetime import datetime, timezone
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from pypdf import PdfReader

ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT / "output"
TEMP = ROOT / "tmp" / "pdfs"
ENV = os.environ.copy()
ENV.update(
    PYTHONDONTWRITEBYTECODE="1",
    OPENBLAS_NUM_THREADS="1",
    SOURCE_DATE_EPOCH=str(int(datetime(2026, 12, 20, tzinfo=timezone.utc).timestamp())),
    FORCE_SOURCE_DATE="1",
    TZ="UTC",
)


def run(*args):
    result = subprocess.run(args, cwd=ROOT, env=ENV, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout[-4500:], file=sys.stderr)
        raise SystemExit(result.returncode)
    return result.stdout


def validate(path):
    reader = PdfReader(path, strict=True)
    destinations = reader.named_destinations
    urls = set()
    references = 0
    for i, page in enumerate(reader.pages, 1):
        if len(page.extract_text().strip()) < 250:
            raise RuntimeError(f"Inspect sparse page {i}")
        for ann in page.get("/Annots", []):
            action = ann.get_object().get("/A", {})
            if action.get("/URI"):
                urls.add(action["/URI"])
            if action.get("/D"):
                destination = action["/D"]
                if destination not in destinations:
                    raise RuntimeError(f"Broken PDF reference {destination} on page {i}")
                references += 1
    if len(urls) < 12 or references < 30:
        raise RuntimeError("Unexpected number of links")
    return (f"PDF validated: {len(reader.pages)} pages, {references} internal links, "
            f"{len(urls)} distinct reference URLs.\n")


def main():
    TEMP.mkdir(exist_ok=True, parents=True)
    (OUTPUT / "pdf").mkdir(exist_ok=True, parents=True)
    messages = []
    for name in ("identities.py", "finite_loops.py", "ball_mesh.py", "profile_plot.py"):
        print("Running", name, flush=True)
        note = run(sys.executable, "-B", f"checks/{name}")
        print(note, end="", flush=True)
        messages.append(f"[{name}]\n{note}\n")
    with TemporaryDirectory(prefix="run-", dir=TEMP) as work:
        work = Path(work)
        print("Building scalar-stlc.tex", flush=True)
        # pdfTeX's default trailer ID includes the transient build directory.
        # Give the PDF a stable 16-byte ID derived from its actual inputs.
        sources = [ROOT/"scalar-stlc.tex", *sorted((ROOT/"sections").glob("*.tex")),
                   ROOT/"figures"/"log-arc.pdf"]
        ident = sha256(b"\0".join(p.read_bytes() for p in sources)).hexdigest()[:32]
        entry = (r"\pdftrailerid{<" + ident + "> <" + ident + ">}"
                 r"\input{scalar-stlc.tex}")
        for _ in range(3):
            report = run("pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                         "-halt-on-error", "-file-line-error",
                         f"-output-directory={work.relative_to(ROOT)}",
                         "-jobname=scalar-stlc", entry)
        warnings = [line for line in report.splitlines()
                    if any(s in line for s in ("Overfull", "Underfull", "Warning:", "Error:"))]
        if warnings:
            raise RuntimeError("\n".join(warnings))
        pdf = work / "scalar-stlc.pdf"
        note = validate(pdf)
        print(note, end="")
        messages.append("[pdflatex and pypdf]\nClean final LaTeX pass.\n"+note)
        final = OUTPUT / "pdf" / pdf.name
        pdf.replace(final)
        print("Wrote", final.relative_to(ROOT))
    (OUTPUT / "checks.txt").write_text("".join(messages), encoding="utf-8")


if __name__ == "__main__":
    main()
