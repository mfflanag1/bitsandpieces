"""Download the two naturally weighted LITTLE THINGS cubes and verify their identities."""
import hashlib
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent / "data"
RELEASE = {
    "DDO154": "33a83359e14c87a17bb5638b0b544f7089290878c3e10bd352357bb52454dfdc",
    "DDO168": "30a79ac2638b6d6ded795d602d42dbe3dad4c1c038cdfd5b01daee785aaf7f76",
}


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


if __name__ == "__main__":
    ROOT.mkdir(exist_ok=True)
    for galaxy, expected in RELEASE.items():
        dest = ROOT / (galaxy + ".fits")
        url = f"https://bulk.cv.nrao.edu/littlethings/{galaxy.lower()}/HI/{galaxy}_NA_ICL001.FITS"
        if not dest.exists():
            with tempfile.TemporaryDirectory(dir=ROOT) as staging:
                pending = Path(staging) / dest.name
                subprocess.run(["curl", "-fLsS", "--retry", "2", "--max-time", "420",
                                "-o", str(pending), url], check=True)
                if digest(pending) != expected:
                    raise ValueError(f"Downloaded content changed for {url}")
                pending.replace(dest)
        if digest(dest) != expected:
            raise ValueError(f"Cached cube differs from the release at {dest}")
        print(galaxy, dest.stat().st_size, expected)
