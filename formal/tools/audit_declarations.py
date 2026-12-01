"""Ask Lean for the types and transitive axioms of the named declarations."""
import argparse
import re
import subprocess
import tempfile
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module")
    parser.add_argument("declarations", nargs="+")
    args = parser.parse_args()
    names = [args.module, *args.declarations]
    if not all(re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", v) for v in names):
        parser.error("expected Lean declaration and module names")
    source = [f"import {args.module}", "set_option pp.universes false"]
    for name in args.declarations:
        source.extend([f"#check @{name}", f"#print axioms {name}"])
    with tempfile.TemporaryDirectory() as temp:
        audit = Path(temp) / "Audit.lean"
        audit.write_text("\n".join(source) + "\n", encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(audit)],
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding="utf-8", errors="replace")
    print(result.stdout, end="")
    if result.returncode:
        raise SystemExit(result.returncode)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in args.declarations:
        if f"'{name}' does not depend on any axioms" in result.stdout:
            continue
        match = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]",
                          result.stdout)
        if not match:
            raise SystemExit(f"Missing axiom report for {name}")
        axioms = {s.strip() for s in match.group(1).split(",") if s.strip()}
        if axioms - allowed:
            raise SystemExit(f"{name} uses unexpected axioms: {sorted(axioms - allowed)}")


if __name__ == "__main__":
    main()
