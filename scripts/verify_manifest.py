#!/usr/bin/env python3
"""Verify the files listed in the fixed publication SHA-256 manifest."""
from pathlib import Path
import hashlib
import sys

ROOT = Path(__file__).resolve().parents[1]
manifest = ROOT / "MANIFEST.sha256"
failures = []
checked = 0
for line in manifest.read_text(encoding="utf-8").splitlines():
    if not line.strip():
        continue
    expected, relative = line.split("  ", 1)
    path = ROOT / relative
    if not path.resolve().is_relative_to(ROOT.resolve()):
        failures.append((relative, "path outside release"))
        continue
    if not path.is_file():
        failures.append((relative, "missing"))
        continue
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        failures.append((relative, "hash mismatch"))
    checked += 1
for relative, problem in failures:
    print(f"FAIL {problem}: {relative}")
print(f"Checked {checked} publication files; failures={len(failures)}")
sys.exit(bool(failures))
