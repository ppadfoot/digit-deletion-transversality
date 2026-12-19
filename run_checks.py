"""Run all finite checks with Python 3.10+ and the standard library."""
from pathlib import Path
import subprocess
import sys

if __name__ == "__main__":
    if sys.version_info < (3, 10):
        raise SystemExit("Python 3.10 or later is required.")
    directory = Path(__file__).resolve().parent / "checks"
    for filename in ("marked_words.py", "masks.py", "shared_primes.py", "walk.py"):
        print(f"\n--- {filename} ---", flush=True)
        subprocess.run([sys.executable, "-I", "-B", str(directory / filename)], check=True)
    print("\nAll four finite checks passed. The proofs are in the paper.")
