# Upstream attribution and source boundaries

## Formal foundation

**Ashutosh S. Jogalekar.** *Designability of RNA Targets with Up to Two Length-2
Helices*. arXiv:2608.25194 (2026).

- Paper: <https://arxiv.org/abs/2608.25194>
- Repository: <https://github.com/ajogalekar/rna-at-most-two-short-helices>
- Pinned commit: `bf7541f36d03d935f44745d4fc0a2ffc5f5e20be`
- Upstream artifact DOI: <https://doi.org/10.5281/zenodo.22101755>

The supplied original structure definitions, maximal-helix and motif
definitions, level and coloring definitions, and the unique-designability
theorem `RNA.uniqueDesigns_sequenceOfProperSeparatedColoring` are retained
unchanged. The 173 upstream files are listed in `UPSTREAM_FILES.json`.

The present extension adds `formal/RNA/AtMostThree/`, fixed input data and
generation tools, and the publication-level explanatory and audit material.
All 251 files in the supplied `formal/` directory are preserved byte for byte
in this release; this includes both the 173 upstream files and the 78 added
paths. The complete file hashes are in `MANIFEST.sha256`.

## Publication identities

The upstream paper, README, CITATION, and Zenodo metadata are intentionally
kept at their original paths under `formal/`. Their author and DOI identify
the **at-most-two** publication. They are not the citation metadata for this
new work. This release's identity is at the repository root:

- author: xxxxx119;
- title: *Designability of RNA Targets with Up to Three Length-2 Helices:
  A Lean-Verified Modulo-8 Theorem and Optimal Universal Modulus*;
- DOI: <https://doi.org/10.5281/zenodo.24705571>;
- repository: <https://github.com/xxxxx119/rna-design-3>.

## Related mathematical work

The separated-coloring sufficient condition and earlier designability results
belong to the cited literature, including Haleš and coauthors and the 2025
work of Boury, Gardelle, Bulteau, and Ponty. The finite-state method itself is
not claimed as a new invention of this release. The paper gives the detailed
references and distinguishes the new certificate and universal connection.

ArtificialZeng's follow-up is cited separately:

- PR #1, *Add exact three-helix placement notes and independent checks*:
  <https://github.com/ajogalekar/rna-at-most-two-short-helices/pull/1>;
- fork commit `be8977293c390dfa1502600960729e8ef5fc7700`:
  <https://github.com/ArtificialZeng/rna-at-most-two-short-helices/tree/be8977293c390dfa1502600960729e8ef5fc7700>.

Its exact-three-helix modulo-2 classification and other sufficient conditions
are credited without treating them as a proof of the arbitrary-long-helix
at-most-three theorem proved here.

## License notices

The original upstream license and font notices are included without edits.
See `RIGHTS.md` for the distinction between preserved upstream permissions
and the new material. No endorsement or authorship of this extension by the
upstream authors is implied.
