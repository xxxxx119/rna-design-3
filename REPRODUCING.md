# Reproducing public-v1

The publication includes the complete project source and fixed certificates.
It does not require access to private conversations or an AI service.

## 1. Verify the publication files

From the repository or extracted archive root:

```sh
python3 scripts/verify_manifest.py
```

The manifest includes every distributed file except itself. Files generated
locally by a later build are not part of the publication manifest.

## 2. Use the pinned environment

| Component | Fixed version or revision |
| --- | --- |
| Lean | `leanprover/lean4:v4.34.0-rc1` |
| Lean compiler commit | `3447a668783dbce1a8fdb97101dd067687b2b418` |
| Mathlib | `de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11` |
| Upstream project | `bf7541f36d03d935f44745d4fc0a2ffc5f5e20be` |

Install Lean through its official Elan distribution. `formal/lean-toolchain`
selects the toolchain and `formal/lake-manifest.json` fixes the dependencies.
Do not run an unrequested dependency update or substitute a newer Lean release.
The generation and audit scripts use only Python's standard library. The
independent Linux regeneration used Python 3.12.14; the supplied Windows
execution recorded Python 3.14.2.

## 3. Build the actual new declarations

Run in `formal/`:

```sh
lake --version
lake exe cache get
lake build RNA +RNA.AtMostThree.Designability +RNA.AtMostThree.Minimum
lake env lean tools/check_statements.lean
python3 tools/audit_declarations.py RNA.AtMostThree.Minimum RNA.atMostThreeShortHelices_modEightSeparated RNA.atMostThreeShortHelixDesignability RNA.minimumUniversalModulusEight
lake env lean ../tools/IndependentModelAudit.lean
```

On Windows, use `python -X utf8` in place of `python3` if necessary. `+` is
Lake's explicit module-target syntax. The upstream root module and default
target are unchanged. A bare `lake build` is not a substitute for the command
above.

The expected transitive axiom set for each of A1, A2, and B is:

```text
[propext, Classical.choice, Quot.sound]
```

`tools/IndependentModelAudit.lean` is an additional publication-root check.
It explicitly expands the target conditions, modulo separation, universal
predicate, and the full competitor quantification in unique designability.

For a clean **project** build, use a fresh extraction or remove only the
project's own `formal/.lake/build/` directory before the build. Reuse of the
fixed dependency cache is compatible with this project-level clean check.

## 4. Regenerate all generated Lean data

Still in `formal/`:

```sh
python3 tools/verify_generation.py --archive input/RNA_DESIGN_3_RECONCILED_20261130.zip --report generation-local.json
```

The expected result is byte identity for 48 generated Lean files. The input
archive and three JSON inputs are included. Their existing hashes and paths
are retained, so the supplied generation checker runs without a change.

## 5. Evidence included in the release

`evidence/` contains the supplied Windows logs, the independently executed
Linux build and expanded-model checks, source-provenance and regeneration
audits, and the positive/negative semantic audits. The publication transform
manifest explains neutral substitutions for private working-directory paths.

The Linux project build began with zero project `.olean` files, completed
in 514.46 seconds in that environment, explicitly built all 66 new modules,
and exited with code 0. The time is a recorded run, not a performance
guarantee. The official Lean binary was downloaded from the Lean release
and its SHA-256 was matched to the official release asset digest. The pinned
Mathlib cache was used. Neither Lean nor Mathlib was rebuilt from source.

The formal sources in this publication match the sources used for those
checks. Publication preparation changes documents and log path prefixes,
not the Lean proof.

## 6. Rebuild the research note

The release PDF was successfully built with Tectonic 0.17.0. From `paper/`:

```sh
tectonic --untrusted --bundle https://data1.fullyjustified.net/tlextras-2022.0r0.tar --keep-logs paper.tex
```

See `paper/MANUSCRIPT_BUILD.md` for the exact build scope and an alternative
using a complete pdfLaTeX installation.

The repository contains `paper/paper.pdf`; the standalone release asset
`rna_design_3.pdf` is a byte-identical copy. A rebuilt PDF uses the same source,
but byte identity is not promised across TeX versions or PDF
metadata settings. The mathematical verification depends on the Lean source,
not on a PDF renderer.

## Scope of the checks

Kernel acceptance checks the stated formal propositions. The additional
model audit, source provenance, and readable paper address their connection
to the intended combinatorial question. Human expert review and exhaustive
novelty/priority assessment remain separate publication matters.
