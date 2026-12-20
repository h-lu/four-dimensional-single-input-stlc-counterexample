"""Freeze the scalar-input manuscript with only its reproducible inputs and outputs."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_STORED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent
NAME = "stlc4-scalar-finite-jet"
INPUTS = (
    "REPRODUCE.md", "requirements.txt", "reproduce.py", "package.py",
    "scalar-stlc.tex", "sections/core.tex", "sections/rates.tex",
    "sections/estimates.tex", "sections/pieces.tex", "sections/sets.tex",
    "sections/references.tex", "checks/identities.py", "checks/finite_loops.py",
    "checks/ball_mesh.py", "checks/profile_plot.py", "figures/log-arc.pdf",
    "output/checks.txt", "output/pdf/scalar-stlc.pdf",
)


def main():
    payload = {name: (ROOT / name).read_bytes() for name in sorted(INPUTS)}
    payload["SHA256SUMS"] = "".join(
        f"{sha256(data).hexdigest()}  {name}\n" for name, data in payload.items()
    ).encode("ascii")
    (ROOT / "SHA256SUMS").write_bytes(payload["SHA256SUMS"])
    target = ROOT / "output" / (NAME + ".zip")
    with ZipFile(target, "w", compression=ZIP_STORED) as archive:
        for name, data in sorted(payload.items()):
            item = ZipInfo(f"{NAME}/{name}", date_time=(2026, 12, 20, 0, 0, 0))
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            archive.writestr(item, data)
    print(sha256(target.read_bytes()).hexdigest(), target.relative_to(ROOT))


if __name__ == "__main__":
    main()
