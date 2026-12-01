# Public evidence scope

These files document the supplied Windows proof check, a separate Linux
rebuild, and static semantic/provenance reviews of RNA-DESIGN-3. The formal
sources are in `../formal/`; the independent statement check is in
`../tools/IndependentModelAudit.lean`.

## Selection

- `windows/`: the final aggregate build, theorem/axiom and statement logs,
  source/generation provenance, and the earlier finite-certificate replay.
  Individual intermediate module logs and download/cache progress are omitted.
- `linux/`: the separate project rebuild, its result, fresh transitive axioms,
  supplied and expanded model statement checks, source inventory, and the
  dependency-cache result. Lean and Mathlib themselves were not rebuilt from
  source; the project started without compiled project oleans.
- `reviews/`: source-level A1/A2 and B reviews, provenance/regeneration checks,
  and the publication preparation review. Their own static scope remains
  distinct from the successful Linux build recorded in `linux/`.

The source-review helper scripts depended on the historical audit workspace
layout and are not included here. The publication README supplies the portable
proof reproduction commands. No raw supplied or independent-audit ZIP is
distributed in this evidence directory. The nested generation input retained
in `../formal/input/` is a separate, required research input.

## Publication transformations

Copies of evidence logs and JSON replace personal home directories with
`<USER_HOME>` and session scratch prefixes with `<WORKSPACE>`. Private chat or
Library identifiers, if present, are replaced with descriptive placeholders.
Exit results, theorem identifiers, axiom names, mathematical statements and
proof-source hashes are preserved. JSON is reserialized only when values need
these substitutions. Original source files are untouched.

`PUBLICATION_TRANSFORM.json` records each selected original file's source
identity and SHA-256, its public destination and SHA-256, and substitution
counts by kind. It contains no secret values or private prefix mapping. The
manifest does not hash itself; the publication's outer manifest may do so.

Known credential/private-key patterns were checked before copying. A file with
such a candidate would be excluded and identified only by location and rule.
This pattern scan is not a proof that every possible secret format is absent.
Published upstream author names, commit IDs, DOIs and normal research metadata
are preserved. Public upstream files in `../formal/` were not sanitized or
modified by this evidence preparation.

The repository's rights notice applies. This scope note makes no additional
license grant and does not change existing third-party rights.
