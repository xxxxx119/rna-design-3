# AI use, contributions, and responsibility

This is AI-developed mathematical research directed and published by the human
contributor using the public identity **xxxxx119**. No institutional affiliation
is claimed. Generative AI was involved in the mathematical work itself, not
only in writing or translation.

## Roles

| Participant or tool | Role in this release |
| --- | --- |
| xxxxx119 | Selected and directed the research, fixed the intended problem scope, coordinated the AI/tool workflow, requested independent checks, and authorized the final release. |
| ChatGPT / GPT | Developed the modulo-8 construction and finite certificates; investigated obstructions to smaller moduli; developed proof explanations and computational checks; executed a separate Linux rebuild and declaration/model audits; prepared and checked release material. |
| Codex | Constructed the Lean formalization, generated formal data from the fixed inputs, connected the certificate to the original structure model, and performed the supplied Windows build and axiom checks. |
| Claude | Supplied separate computational and semantic/source audits reported in the research history. The later source review explicitly did not execute Lean; it is not represented as another Lean rebuild. |
| Lean 4 kernel | Checked the proof terms for the stated declarations in the pinned environment. Lean is a proof checker, not an author or a human referee. |

The exact model/version of every historical AI session is not established by
the preserved artifacts. No unsupported fine-grained model attribution is
claimed. The platform names above describe the recorded workflow.

## What was checked independently

The supplied Windows verification was followed by a separately executed Linux
project build from the same fixed sources. It explicitly built the new A1/A2/B
modules and re-ran statement and transitive-axiom checks. A further Lean module
expands the target-class and competitor definitions to check the intended
model. Separate AI audit sessions read the positive proof, negative proof,
and source provenance. Their exact scopes are retained in `evidence/`.

These are separate executions and source analyses, not independent human
expert review. Multiple AI judgments alone are not used as proof of the
mathematical assertions: the released formal declarations and their
kernel-checked dependencies provide the formal evidence.

## Human contribution and scientific claims

The public author directed and approved the research and publication. This
description does not claim that the author personally wrote every mathematical
argument or every line of Lean, or independently checked all details by hand.
The released package makes the formal claims, evidence, and provenance
available for inspection and correction.

The work has not yet received a completed independent review by a human
subject-matter expert. No claim of exhaustive novelty or priority verification
is made. The theorem concerns the specified combinatorial model, with no claim
of thermodynamic or three-dimensional biological validation.

## Attribution to prior work

The original definitions and separated-coloring designability theorem in the
formal dependency graph are from the pinned Jogalekar repository and the
mathematical literature it formalizes. Those contributions and their licenses
are preserved and cited. The upstream author's separate AI disclosure is
retained in the upstream files and should not be confused with the roles in
this extension.

AI systems are not named as authors in the citation metadata. Their substantive
roles are disclosed here, in the paper, in both READMEs, and in the Zenodo
record description.
