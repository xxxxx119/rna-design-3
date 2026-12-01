# RNA-DESIGN-3

## Designability of RNA Targets with Up to Three Length-2 Helices

**A Lean-Verified Modulo-8 Theorem and Optimal Universal Modulus**

[日本語](README.ja.md) · [Research paper](paper/paper.pdf) · [Proof outline](paper/paper.md) · [Reproduction](REPRODUCING.md) · [AI disclosure](AI_DISCLOSURE.md)

**Author / public research identity:** xxxxx119 (no institutional affiliation claimed)  
**Version:** public-v1 · **Date:** 2026-12-01  
**Archival DOI:** [10.5281/zenodo.24705571](https://doi.org/10.5281/zenodo.24705571)  
**Repository:** <https://github.com/xxxxx119/rna-design-3>

This release proves unique designability for a precise class of pseudoknot-free
RNA secondary structures with at most three maximal helices of length two.
It also proves that **8 is the smallest positive modulus that supplies a proper
separated coloring uniformly for the whole target class**.

**AI-developed research:** ChatGPT/GPT developed the mathematical construction
and computational certificates; Codex constructed the Lean formalization;
separate ChatGPT/GPT and Claude sessions performed the checks described in
[AI_DISCLOSURE.md](AI_DISCLOSURE.md). The human contributor directed the
research, coordinated the workflow, and authorized publication. AI systems
are disclosed as tools, not listed as authors.

## Theorems

| Claim | Statement | Public Lean declaration |
| --- | --- | --- |
| A1 | Every target in the class has a proper modulo-8 separated coloring. | `RNA.atMostThreeShortHelices_modEightSeparated` |
| A2 | Every target in the class has a sequence for which it is the unique maximum-pair structure. | `RNA.atMostThreeShortHelixDesignability` |
| B | 8 is the least universally sufficient positive modulus for proper separated coloring on this class. | `RNA.minimumUniversalModulusEight` |

All three declarations were checked in the pinned Lean environment. Each has
the transitive axiom set `[propext, Classical.choice, Quot.sound]`. No admitted
lemma, project-defined axiom, `sorry`, or `native_decide` is used in their
proof dependencies.

### Exact model and target class

The model uses the alphabet `{A,C,G,U}`, with A-U and G-C pairs in either
orientation. Structures are noncrossing partial matchings on the complete
ordered sequence. Adjacent positions may pair; there is no positive minimum
pair span. The energy is exactly minus the number of pairs.

A target belongs to `RNA.InTargetClassKLeThree` when:

1. it has at most three **maximal** helices of length exactly two;
2. no maximal helix has length one;
3. every maximal helix not of length two has length at least three;
4. the forbidden motif `m5` is absent; and
5. the forbidden motif `m3-dot` is absent.

There is **no bound** on the number, lengths, nesting depths, or arrangements
of the long helices. The definitions of the two forbidden motifs are inherited
from the pinned upstream formalization and explained in the paper.

In A2, competitors range over **all** compatible noncrossing structures on the
same complete sequence. Competitors need not satisfy the target restrictions.
The theorem is about this combinatorial model; thermodynamic energies,
pseudoknots, and three-dimensional folding are outside its scope.

```lean
∀ {n : Nat} (T : RNA.SecondaryStructure n),
  RNA.InTargetClassKLeThree T →
    ∃ w : RNA.Sequence n, RNA.UniqueDesigns w T
```

### Why a finite certificate proves an unbounded theorem

The positive certificate consists of 15 lower-bound states, distributed by
the exact short-helix resource as 3, 4, 4, and 4 states. It uses a
translation-closed family of 22 residue palettes. The Lean proof connects:

- original structures to a grammar of maximal helices;
- local state inclusions and root acceptance to a structural induction;
- the checked long lengths 3 through 10 to every length at least three by
  inserting eight equal-colored pairs;
- the local palettes to one common global palette; and
- the resulting coloring to the upstream unique-designability theorem.

The finite checks cover 265 terminal multisets, 2,261 closure inclusions, and
699 root cases, including the empty root and the all-unpaired case. The proof
does not impose a maximum structure size or assume that a bounded sample
represents every structure.

### Optimality of the modulus

For each modulus 1 through 7, an explicit target in the same class has no
proper separated coloring modulo that modulus.

| Modulus | Counterexample size | Proof |
| --- | ---: | --- |
| 1 | 15 nucleotides | `rejectMod1` |
| 2, 3, 4, 5, 6 | 162 nucleotides | Each `rejectMod2` through `rejectMod6` separately |
| 7 | 137 nucleotides | `rejectMod7`, all 128 residue palettes |

The negative dynamic program is proved to contain every actual coloring.
Rejecting all its root possibilities therefore proves nonexistence. Its
palette enumeration is unrestricted: the positive proof's 22-palette
restriction is not used in the negative proof. No monotonicity between
different moduli is assumed. These are counterexamples to a coloring
certificate at a particular modulus; A2 still guarantees their designability.
No claim is made that the counterexamples have the smallest possible size.

## Reproduce the Lean verification

Install Lean via Elan, then run from the `formal/` directory:

```sh
lake --version
lake exe cache get
lake build RNA +RNA.AtMostThree.Designability +RNA.AtMostThree.Minimum
lake env lean tools/check_statements.lean
python3 tools/audit_declarations.py RNA.AtMostThree.Minimum RNA.atMostThreeShortHelices_modEightSeparated RNA.atMostThreeShortHelixDesignability RNA.minimumUniversalModulusEight
lake env lean ../tools/IndependentModelAudit.lean
python3 tools/verify_generation.py --archive input/RNA_DESIGN_3_RECONCILED_20261130.zip --report generation-local.json
```

**The explicit `+RNA.AtMostThree...` targets are required.** The original
upstream default build target is preserved, so `lake build` alone does not
establish that the three new declarations were checked.

The Lean toolchain is `leanprover/lean4:v4.34.0-rc1`; the Mathlib revision is
`de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11`. See
[REPRODUCING.md](REPRODUCING.md) for commands, trust scope, and evidence.

## Validation and review status

The supplied Windows build and a separately executed Linux build both
completed successfully. The Linux project build began with zero project
`.olean` files, explicitly built all 66 new modules, and exited with code 0.
It used the official pinned Lean binary and the pinned Mathlib dependency
cache; Lean and Mathlib were not themselves rebuilt from source.

An additional Lean file checks the expanded target class, separation
definition, universal modulus predicate, and unrestricted competitor
quantification. All 48 generated Lean files were independently regenerated
and matched byte for byte. The 173 unchanged upstream files were matched to
the pinned public Git tree by Git blob hash and size.

The proof has not received a completed independent review by a human
subject-matter expert. Literature checks have not established an exhaustive
priority claim. This is a formally verified preprint and reproducible
research artifact, with these publication-review questions left explicit.

## Upstream work and attribution

The formal foundation is Ashutosh S. Jogalekar's
[*Designability of RNA Targets with Up to Two Length-2 Helices*](https://arxiv.org/abs/2608.25194),
repository <https://github.com/ajogalekar/rna-at-most-two-short-helices>,
fixed at commit `bf7541f36d03d935f44745d4fc0a2ffc5f5e20be`.

All 173 upstream files are preserved unchanged under `formal/`. Consequently,
`formal/README.md`, `formal/CITATION.cff`, `formal/.zenodo.json`, and
`formal/paper/` describe and cite the **upstream at-most-two work**. The
root-level metadata and `paper/` describe **this at-most-three release**.

The existing separated-coloring method and designability implications are
credited to their original authors. The new contributions are the mod-8
universal certificate and its full connection to arbitrary target structures,
the extension to three short helices, and the proof of the optimal universal
modulus. See the paper and [UPSTREAM.md](UPSTREAM.md).

## Files and rights

| Path | Contents |
| --- | --- |
| `paper/` | This research note, its LaTeX source, and readable proof outline |
| `formal/` | Preserved formal project, new `RNA/AtMostThree/` modules, inputs, and generators |
| `tools/IndependentModelAudit.lean` | Additional expanded-model theorem checks |
| `evidence/` | Windows and Linux build/axiom evidence and audit records |
| `scripts/verify_manifest.py` | Checks the publication file hashes |
| `MANIFEST.sha256` | Hashes of the fixed publication files |
| `RIGHTS.md`, `UPSTREAM.md` | Rights scopes, licenses, and attribution |

Upstream licenses and notices remain in force. This release does not grant
an additional license for the new material; see [RIGHTS.md](RIGHTS.md).
Published log copies replace private local working-directory prefixes with
neutral placeholders, with raw and published hashes recorded in
`evidence/PUBLICATION_TRANSFORM.json`. Lean source files are unchanged.

Please cite the DOI above; machine-readable metadata are in
[CITATION.cff](CITATION.cff).
