# Designability of RNA Targets with Up to Three Length-2 Helices

## A Lean-Verified Modulo-8 Theorem and Optimal Universal Modulus

**xxxxx119**  
1 December 2026

## Abstract

We study unique designability in the four-letter Watson–Crick maximum-pair model, with noncrossing structures and zero minimum pair span. Every target avoiding the local motifs $m_5$ and $m_{3\bullet}$, having no maximal helix of length one, and having at most three maximal helices of length two admits a proper coloring that separates gray-pair and unpaired-position levels modulo eight. There is no bound on the number, length, depth, or arrangement of the remaining helices. A certificate consisting of 15 lower-bound signatures on 22 residue palettes proves this statement by structural induction. A padding lemma reduces all long helix lengths to eight representatives. The established separated-coloring theorem then supplies a sequence uniquely designed against every compatible noncrossing competitor on the complete sequence. We also prove that eight is the least positive modulus with this universal guarantee: explicit targets fail at every modulus from one through seven, using upper-bound dynamic programs over all residue subsets. The positive theorem, its connection to designability, and modulus optimality are formalized in Lean 4 and were rebuilt independently from project source. This research note distinguishes those verified claims from biological applicability, structural minimality, and priority. The work used substantial generative-AI assistance under human direction and has not received independent human expert peer review.

<!-- Release metadata: author xxxxx119; repository
     https://github.com/xxxxx119/rna-design-3; archival DOI
     10.5281/zenodo.24705571. The upstream DOI 10.5281/zenodo.22101755
     is not this work's DOI. -->

# Introduction and contribution

An RNA target may be compatible with many sequences without being the unique optimal fold of any of them. In the combinatorial model considered here, optimality means maximizing the number of Watson–Crick pairs. The question is therefore global: a proposed sequence must defeat every alternative noncrossing matching on all of its positions.

Haleš et al. introduced proper separated colorings as a sufficient certificate for this property and identified the local obstruction motifs $m_5$ and $m_{3\bullet}$ ([Haleš et al. 2017](#ref-hales2017)). Boury, Bulteau, and Ponty developed modulo-$m$ separation and an algorithmic framework at WABI 2024; the journal extension includes Gardelle ([Boury, Bulteau, and Ponty 2024](#ref-boury2024); [Boury et al. 2025](#ref-boury2025)). Their all-long guarantee covers motif-free targets whose maximal helices contain at least three pairs. Their fixed-modulus procedure already provides a linear-time decision and construction method. Jogalekar subsequently proved a modulo-two guarantee with at most two length-two helices and formalized the designability implication in Lean ([Jogalekar 2026a](#ref-jogalekar2026), [2026b](#ref-jogalekarartifact)).

The three-short-helix case requires a different universal certificate. An October 2026 follow-up classified a normalized family containing exactly three length-two helices and no long helices, and gave a sufficient condition for arbitrarily many comparable short helices ([ArtificialZeng 2026](#ref-placementnotes2026)). Those research notes did not prove the general at-most-three theorem with arbitrary long decorations. They were useful starting evidence, but neither their classification nor a cyclic rerooting argument is required by the proof below.

Our contributions are a universal modulo-eight certificate for the full at-most-three class, its connection to the original matching-based design problem, and a proof that no smaller positive modulus is universally sufficient for that class. We do not introduce the general modulo-$m$ algorithm or the separated-coloring implication. The finite signatures discovered during exploration become a proof only after their closure, their complete coverage of the target grammar, and their connection to the original model are established.

The title’s optimality refers specifically to a **single positive integer modulus that works for every target in the class**. Different targets may use different palettes and colorings. It does not assert that each target needs modulus eight, that ordinary integer separation needs eight levels, or that any displayed counterexample has minimum length. We make no claim of an exhaustive literature-priority determination.

# Model and statements

## Structures, helices, and the target class

A secondary structure on $[n]=\{1,\ldots,n\}$ is a partial matching $T$ whose arcs $(i,j)$ satisfy $i<j$ and do not cross. Thus $i<k<j<\ell$ is forbidden for two arcs $(i,j)$ and $(k,\ell)$. There is no lower bound on $j-i$ beyond positivity. A sequence $w\in\{\mathrm A,\mathrm C,\mathrm G,\mathrm U\}^n$ is compatible with $T$ when every target pair is A–U or C–G, in either orientation. G–U pairs are excluded.

The score is $|T|$, the number of arcs. A sequence uniquely designs $T$ if it is compatible with $T$ and

$$
  S\ne T\text{ and }S\text{ compatible with }w
  \quad\Longrightarrow\quad |S|<|T|
  \tag{1}
$$

for **every** noncrossing partial matching $S$ on $[n]$. Target restrictions defined below impose no restrictions on these competitors.

Use the rooted ordered pair tree: a paired node represents an arc, its paired children are the immediately enclosed arcs, and directly enclosed unpaired positions are attached to the same node. The virtual root represents the exterior loop. If a node has $d$ paired children, its paired degree is $d$ at the virtual root and $d+1$ at every paired node, including a direct child of the root. The extra incidence is its own closing pair.

A target is motif-free if every paired degree is at most four and every loop containing an unpaired position has paired degree at most two. These are the exclusions of $m_5$ and $m_{3\bullet}$, respectively. A maximal helix is a maximal run

$$
 (i,j),(i+1,j-1),\ldots,(i+h-1,j-h+1)
$$

of consecutive stacked target pairs; its length is $h$. Equivalently, every nonterminal node in that run has exactly one paired child and no unpaired child. We call a maximal helix of length two *short*, and one of length at least three *long*.

Let $\mathcal C_3$ be the class of motif-free targets with no length-one maximal helix and at most three short maximal helices. All remaining helices are long, with no bound on their number or lengths. Empty and all-unpaired targets are included.

## Main results

**Theorem 1 (universal coloring and designability).** Every $T\in\mathcal C_3$ admits a proper modulo-eight separated coloring. Consequently, there exists a sequence satisfying (1).

Write $P(m)$ for the statement that every $T\in\mathcal C_3$ admits a proper modulo-$m$ separated coloring, using the definitions in Section 3.

**Theorem 2 (least universal modulus).**

$$
 P(8)\quad\text{and}\quad
 \forall m\in\mathbb N,\qquad 1\le m<8\Longrightarrow\neg P(m).
 \tag{2}
$$

Theorem 1 is a structural guarantee for an existing design method. Theorem 2 is an optimality statement about this certificate family, not a counterexample to designability. Indeed, all targets used to disprove $P(1),\ldots,P(7)$ are designable by Theorem 1.

# Proper colorings and levels

Assign each paired node one of three colors $B,W,\Gamma$, where $\Gamma$ denotes gray. Define

$$
 \delta(B)=1,\qquad\delta(W)=-1,\qquad\delta(\Gamma)=0,
 \qquad \overline B=W,\quad\overline W=B,\quad
 \overline\Gamma=\Gamma.
$$

At a paired node of color $c$ with child colors $c_1,\ldots,c_d$, the exposed multiset is

$$
 \{\overline c,c_1,\ldots,c_d\}.
$$

At the root it consists only of the child colors. A coloring is *proper* if each exposed multiset contains at most one $B$, one $W$, and two $\Gamma$’s. We abbreviate this capacity condition by $\operatorname{cap}$.

The level $\ell(v)$ of a paired node is the sum of color increments along its root path, including its own increment. The virtual root has level zero. An unpaired position has the level of its enclosing parent loop. A coloring is *separated* if no gray paired node and unpaired position share an integer level. For $m\ge1$, it is *modulo-$m$ separated* if

$$
 \chi(g)=\Gamma\quad\Longrightarrow\quad
 \ell(g)\not\equiv\ell(u)\pmod m
 \tag{3}
$$

for every paired node $g$ and every unpaired position $u$. Condition (3) implies ordinary separation.

An equivalent description chooses a global allowed set $U\subseteq\mathbb Z/m\mathbb Z$: all unpaired residues lie in $U$, and all gray residues lie outside $U$. The set $U$ need not be exactly the set occupied by unpaired positions. Conversely, a modulo-$m$ separated coloring always admits such a set by choosing its occupied unpaired residues. This distinction is essential when signatures are composed: all branches must obey the **same global set**, expressed in their respective local coordinates.

For the positive theorem we use only the following translation-closed family $\mathcal P$ of 22 sets in $\mathbb Z/8\mathbb Z$:

$$
 \mathcal P=\operatorname{Orb}\{0,4\}
 \cup\operatorname{Orb}\{0,2,5\}
 \cup\operatorname{Orb}\{0,1,2,5\}
 \cup\operatorname{Orb}\{0,2,4,6\}.
 \tag{4}
$$

The four translation orbits have sizes $4,8,8,2$. Restricting to these palettes strengthens the positive assertion; it is not used to restrict the negative tests in Section 8.

# Finite interfaces and their composition

## Subtree signatures

For a paired subtree $t$, normalize the level of its parent to zero. Its signature $\Sigma_t\subseteq\mathcal P\times\{B,W,\Gamma\}$ contains $(U,c)$ when $t$ admits a proper coloring with head color $c$, all unpaired residues in $U$, and all gray residues outside $U$. Each signature has 66 Boolean entries. The palette is an interface parameter, not an independently chosen set for each child.

The certificate uses abstract signatures that are lower bounds on $\Sigma_t$. Write $s\preceq t$ for pointwise implication, or set inclusion. The required invariant is

$$
  \text{some certified state }a\text{ has }a\preceq\Sigma_t.
  \tag{5}
$$

It is unnecessary to show that every certified state is exactly realizable by a target. Such a realizability claim is independent of the sufficient invariant (5).

## A paired node and the virtual root

Let $e\in\{0,1\}$ indicate the presence of direct unpaired positions, and let $s_1,\ldots,s_d$ be child signatures. Define $N_e(s_1,\ldots,s_d)$ by the following conditions for $(U,c)$:

$$
\begin{aligned}
 &c=\Gamma\ \Longrightarrow\ 0\notin U,\\
 &e=1\ \Longrightarrow\ \delta(c)\in U,\\
 &\exists c_1,\ldots,c_d:\quad
   (U-\delta(c),c_i)\in s_i\quad(1\le i\le d),\\
 &\hspace{38mm}\operatorname{cap}(\overline c,c_1,\ldots,c_d).
\end{aligned}
\tag{6}
$$

Here subtraction is modulo eight. The gray constraint uses the entry level because a gray node has increment zero. The dot constraint uses the inclusive level after applying the head increment. Every child sees the identical translated palette $U-\delta(c)$.

For actual child subtrees, (6) is exact: restriction of a coloring supplies the child witnesses, and compatible child witnesses glue on disjoint node sets. Translating their level origins restores a single global $U$. This gluing also proves that $N_e$ is monotone in every input. Let $Q(s)=N_0(s)$ denote the dot-free unary stack operation.

The root accepts $s_1,\ldots,s_d$ when there exist one palette $U$ and child colors $c_i$ satisfying

$$
 (U,c_i)\in s_i\quad(1\le i\le d),\qquad
 \operatorname{cap}(c_1,\ldots,c_d),\qquad
 e=1\Longrightarrow 0\in U.
 \tag{7}
$$

There is no incoming inverse color at the virtual root. Root acceptance is also monotone. In particular, an accepting tuple of lower bounds remains accepting when each component is replaced by its actual subtree signature.

# The full helix grammar and arbitrary lengths

## Coverage of actual structures

Motif avoidance and maximality give exactly the terminal shapes in Table 1. The missing one-child/no-dot shape is internal to a helix, so it cannot terminate a maximal helix.

| Paired children at the terminal pair | Direct unpaired positions |
|:------------------------------------:|:--------------------------|
|                  0                   | absent or present         |
|                  1                   | present                   |
|                  2                   | absent                    |
|                  3                   | absent                    |

Table 1: All permitted terminal configurations. The virtual root separately permits 0–4 paired children without dots, or 0–2 with dots.

The signature operation for a helix of length $h$ is

$$
 H_{h,e}(s_1,\ldots,s_d)
   =Q^{h-1}\bigl(N_e(s_1,\ldots,s_d)\bigr).
 \tag{8}
$$

If child subtrees contain exactly $k_1,\ldots,k_d$ short helices, the resulting subtree contains exactly

$$
 k=\sum_i k_i+\mathbf 1_{h=2}.
 \tag{9}
$$

This is a decomposition of actual maximal helices. An arbitrary length-two segment of a longer stack is never counted as a short helix.

The formal bridge constructs an ordered pair tree from every original matching, using all actual paired children. Consecutive members of a maximal helix become unary dot-free nodes. The exact short-count decomposition gives (9), and the root sum is the global short count. Recursion decreases the number of paired nodes in the complete subtree, not the number of short helices. It therefore remains valid through arbitrarily large subtrees with no short helix.

Collapsing the multiplicity of direct unpaired positions to a Boolean is safe for the coloring proof: their levels coincide. No nucleotide positions are removed from the original target, the constructed sequence, or the competitor set in (1).

## The eight-pair padding lemma

**Lemma 3.** For $h\ge1$, fixed terminal data, and arbitrary child signatures,

$$
 H_{h,e}(s_1,\ldots,s_d)
 \preceq H_{h+8,e}(s_1,\ldots,s_d).
 \tag{10}
$$

**Proof.** Take a witness with head color $c$ and add eight dot-free stacked pairs of color $c$ before its old head. Neighboring equal colors are proper: their exposures are $\{W,B\}$, $\{B,W\}$, or $\{\Gamma,\Gamma\}$. For $B$ and $W$, the old subtree shifts by $+8$ or $-8$; its residues do not change, and the added pairs are not gray. For $\Gamma$, no level changes. The old gray head already excluded residue zero from $U$, so the eight new gray nodes are permitted. No new dot condition is introduced. The head interface is unchanged. $\square$

Every $h\ge3$ can be written

$$
 h=r+8j,\qquad r=3+(h-3)\bmod8,\qquad 3\le r\le10,
 \tag{11}
$$

with $j\ge0$. Thus only lengths 3 through 10 require finite closure checks. Length two is checked separately and adds one to the short count. Neither periodic equality of signatures nor termination of an exploratory search is assumed: the one-way inclusion (10) supplies the needed coverage for all lengths.

# A 15-state universal certificate

## Complete state data

Index the palettes by increasing binary mask, where the bit at residue $r$ represents membership of $r$ in $U$. Their mask values are

$$
\begin{gathered}
17,34,37,39,41,57,68,73,74,78,82,85,\\
114,136,146,147,148,156,164,170,201,228.
\end{gathered}
\tag{12}
$$

For a state $i$, the three integers in Table 2 encode its $B,W,\Gamma$ columns: bit $j$ is set exactly when $(U_j,c)$ is allowed. This convention uses the **palette index** $j$ as the bit position; the numbers in (12) encode the residues inside that palette.

| State $i$ | Exact short cost $k_i$ | $B$ column | $W$ column | $\Gamma$ column |
|----------:|-----------------------:|-----------:|-----------:|----------------:|
|         0 |                      0 |    4193535 |    1835007 |         3110722 |
|         1 |                      0 |    4193783 |    1048575 |         3110722 |
|         2 |                      0 |    4008949 |    2887679 |         3110722 |
|         3 |                      1 |    2426956 |    1052608 |         1012994 |
|         4 |                      1 |    3997175 |    1043455 |         3110722 |
|         5 |                      1 |    1771696 |     531516 |         3086080 |
|         6 |                      1 |    3935156 |    2886588 |         3102464 |
|         7 |                      2 |     198656 |       7168 |         2884352 |
|         8 |                      2 |    2361356 |    1051520 |          742400 |
|         9 |                      2 |     355541 |      85463 |          877890 |
|        10 |                      2 |     526336 |     526336 |          524288 |
|        11 |                      3 |       2048 |       2048 |          524288 |
|        12 |                      3 |    1865106 |    1007902 |         2426688 |
|        13 |                      3 |     262148 |        384 |           82944 |
|        14 |                      3 |      65680 |       1044 |          328960 |

Table 2: The full lower-bound certificate. The family sizes at costs 0, 1, 2, 3 are respectively 3, 4, 4, 4.

## Finite obligations

Two statements about these explicit constants complete the finite part.

**Closure.** For every terminal shape, every tuple $(a_1,\ldots,a_d)$ of certified states, and $2\le h\le10$ with

$$
 k=\sum_i\operatorname{cost}(a_i)+\mathbf 1_{h=2}\le3,
$$

there is a certified state $a$ of **exactly** cost $k$ such that

$$
 a\preceq H_{h,e}(a_1,\ldots,a_d).
 \tag{13}
$$

**Root acceptance.** Every permitted root tuple of certified states with total cost at most three satisfies (7).

The Lean certificate checks 265 canonical terminal tuples, 2261 helix rows after applying the length and cost conditions, and 699 root rows. Each supplied helix row carries both its exact cost equality and its inclusion proof. Each root row carries a palette and a complete child-color witness. A separate finite coverage check verifies that lookup tables return a row with precisely the requested tuple, dot flag, and length.

These counts use nondecreasing state-ID lists. This is a compression of checking, not a quotient of the RNA targets. The local exposure condition depends only on a color multiset. If children are permuted, the associated color witnesses can be permuted with them, preserving all palette tests and capacities. The formal permutation lemmas lift canonical rows to every ordered tuple, including repeated state IDs.

The numerical checks are small enough for direct kernel computation. Their validity is not inferred from the search program’s termination or from a sampling success rate. The generated data and mathematical soundness lemmas are independent parts of the proof.

## Structural induction and actual coloring

**Proof of the coloring part of Theorem 1.** Induct over the full maximal-helix derivation of an actual target. By induction, each child subtree has a certified lower bound of its exact short count. For the current helix, use closure (13); if its length exceeds ten, first use (11) and then Lemma 3. Monotonicity replaces child lower bounds by actual child signatures. The resulting certified state has exactly the actual subtree’s short count, establishing (5). At the root, the sum is at most three, so root acceptance and monotonicity provide one common palette and consistent witnesses for the complete forest.

To return to the original matching, choose the complete witness row at each parent before selecting individual child assignments. The actual unique-parent relation then defines every paired node’s color. If the local palette at an interface of integer level $z$ is $U_z$, induction along parents gives

$$
  r\in U_z\quad\Longleftrightarrow\quad z+r\bmod8\in U_0.
  \tag{14}
$$

Consequently a gray node and an unpaired position cannot have equal residues: their common bit in $U_0$ would have to be both absent and present. Exposure capacities give properness at every actual node. The empty root forest is included in root acceptance. $\square$

The quantifier order is $\forall T\in\mathcal C_3\;\exists U_0\;\exists\chi$. No single palette is asserted to work for all targets.

# From coloring to unique design

The separated-coloring implication is due to Haleš et al. ([Haleš et al. 2017](#ref-hales2017)). The implementation reuses Jogalekar’s formal proof over the original matching model ([Jogalekar 2026b](#ref-jogalekarartifact)). We summarize the argument to identify exactly what is inherited and what guarantees all competitors are covered.

A proper coloring yields a sequence by assigning GC to black pairs, CG to white pairs, AU or UA to gray pairs, and A to target-unpaired positions. Gray orientations are selected consistently so that the nucleotide ports exposed at each loop are distinct. In particular, two gray incidences use the two possible orientations rather than the same port. Proper capacities are precisely what make this local assignment possible.

Every target pair contains exactly one C or one U, and every C and U belongs to a target pair. Hence

$$
 |T|=\#\mathrm C(w)+\#\mathrm U(w).
$$

Every compatible competitor pair also consumes one C or one U, so no competitor has more pairs. Suppose a competitor ties. It must pair every C and U, and also every G, since the constructed sequence has equally many G’s and C’s.

Consider the G-minus-C prefix balance. At a target-unpaired position this balance equals its level; at either endpoint of a gray pair it equals that gray pair’s level. Any AU arc in a tied noncrossing competitor has equal G-minus-C balances at its endpoints: all G/C positions inside it must pair internally, because an arc leaving that interval would cross the AU arc. Separation therefore prevents a target-unpaired A from pairing with any U. All target-unpaired positions remain unpaired in a tie.

Delete those same unpaired positions from the target and competitor. Both restrictions are saturated compatible matchings. The locally distinct ports give the standard saturated uniqueness lemma: recursive decomposition of a saturated word determines the same component boundaries and then the same nested pairs. In the formal development this is proved using atomic saturable components, rather than assumed as an RNA-specific axiom. The two restrictions coincide, and reinserting the unchanged unpaired positions shows that the original competitor equals the target.

Modulo-eight separation implies ordinary separation, so this argument completes Theorem 1. No thermodynamic energy, positive minimum hairpin length, or restriction on the competitor’s maximal helices enters the proof.

# Why no smaller modulus is universal

## Concrete obstruction targets

Table 3 lists targets in $\mathcal C_3$ used to establish the negative part of (2). Their dot-bracket strings are given in Appendix A and in the machine-readable artifact.

| Target length | Pairs | Unpaired positions | Short helices | Long helices | Rejected moduli |
|--------------:|------:|-------------------:|--------------:|-------------:|:----------------|
|            15 |     6 |                  3 |             3 |            0 | 1               |
|           162 |    72 |                 18 |             3 |           19 | 2, 3, 4, 5, 6   |
|           137 |    60 |                 17 |             3 |           17 | 7               |

Table 3: Counterexamples to smaller universal moduli. No structural minimality is asserted.

For modulus one, the 15-position target is `((.))((.))((.))`. Its three root branches require a gray head in every proper coloring, because only one black and one white are available at the root. The target also has unpaired positions. All levels have the same residue modulo one, so separation is impossible. The underlying three-branch geometry has earlier precedents ([Haleš et al. 2017](#ref-hales2017); [Jogalekar 2026a](#ref-jogalekar2026)).

The larger failures require exhaustive finite reasoning. Testing only the 22 positive palettes would be insufficient: nonexistence must exclude **every** subset of $\mathbb Z/m\mathbb Z$ and every proper coloring. The negative certificate uses a different representation for precisely this reason.

## Upper bounds over all palettes

Fix $m>0$. For each paired subtree $t$, entry residue $z\in\mathbb Z/m\mathbb Z$, and head color $c$, let $E_t(z,c)$ be the set of all masks $U<2^m$ for which a proper coloring with that interface exists. The negative certificate supplies an upper bound

$$
 E_t(z,c)\subseteq A_t(z,c).
 \tag{15}
$$

A table has $3m$ columns. Each column is a bit set with a bit for **each of the $2^m$ palette masks**. This is different from the $m$ bits encoding one palette. No orbit reduction or preselected palette family is used.

For a node with children $t_1,\ldots,t_d$, entry $z$, and color $c$, let $w=z+\delta(c)\pmod m$. Let $L_{e,c}(w)$ be the set of masks satisfying the node’s local requirements: $w\in U$ if it has dots, and $w\notin U$ if $c=\Gamma$. For every child-color tuple satisfying the exposure capacity, the checker requires

$$
 L_{e,c}(w)\cap\bigcap_{i=1}^d A_{t_i}(w,c_i)
       \subseteq A_t(z,c).
 \tag{16}
$$

The checker enumerates all tuples in $\{B,W,\Gamma\}^d$. Its formal completeness lemma proves that an arbitrary color list occurs in that enumeration. Intersections always use the same mask $U$; only the absolute residue changes.

Equation (16) preserves (15): take any actual coloring. Its child restrictions belong to the child upper bounds by induction, its own mask satisfies the local conditions, and its actual child-color tuple is one of those checked. Thus its interface is retained in the output table. The argument needs only an upper bound, not equality. Extra possibilities can prevent rejection, but cannot produce a false rejection.

At the virtual root, for every proper child-color tuple the checker verifies

$$
 L_{e}(0)\cap\bigcap_i A_{t_i}(0,c_i)=\varnothing,
 \tag{17}
$$

where $L_e(0)$ requires $0\in U$ when root dots are present and imposes no restriction otherwise. Equations (15)–(17) exclude every feasible root interface.

## Connection to the original targets

The formal negative bridge begins with any hypothetical proper modulo-$m$ coloring of an original target. It constructs the mask of all residues occupied by target-unpaired positions. This is an element of $\{0,\ldots,2^m-1\}$. Induction on the original pair tree shows that the coloring satisfies the semantic node conditions behind (15), including negative integer levels through Euclidean remainders. Therefore (17) contradicts an actual coloring, not merely an abstract table state.

For each displayed target, the dot-bracket parser is connected to an explicit arc set of the original `SecondaryStructure` type. Proofs identify its parent relation, ordered children, dot flags, maximal-helix counts, and motif bounds. Consequently the rejected finite tree is the tree of the same original target, and that target belongs to $\mathcal C_3$.

Applying the rejection proofs to moduli 1 through 7 and combining them with Theorem 1 proves Theorem 2. There is no appeal to monotonicity in the integer modulus; such monotonicity is not available in general.

# Formal verification and reproducibility

## Proof organization and provenance

The development uses Lean 4 ([Moura and Ullrich 2021](#ref-lean4)) and Mathlib ([The mathlib Community 2020](#ref-mathlib2020)). It extends Jogalekar’s at-most-two source artifact, which supplies the original sequence and matching model, interval-tree infrastructure, exact maximal-helix accounting, and the general no-tie theorem. Those contributions retain their upstream attribution. The upstream manuscript and software DOI are separate from this research note and its release.

The new positive bridge is organized around the following components:

| Component                         | Responsibility                                      |
|:----------------------------------|:----------------------------------------------------|
| `TargetClass`, `Structure`        | Original class and complete helix derivations       |
| `Grammar`, `GrammarInduction`     | Monotonicity, padding, structural induction         |
| `GrammarCoverage`, `Finite*`      | All finite rows and complete ordered coverage       |
| `StructurePorts`, `ColorTransfer` | Consistent coloring on the original matching        |
| `Designability`                   | Modulo-eight theorem and unique-design consequence  |
| `NegativeDP*`, `NegativeBridge`   | All-palette upper bounds and nonexistence           |
| `Concrete*`, `Minimum`            | Literal target identity and least universal modulus |

The three public theorem names, all in namespace `RNA`, are:

``` text
atMostThreeShortHelices_modEightSeparated
atMostThreeShortHelixDesignability
minimumUniversalModulusEight
```

The first two retain arbitrary $n$ and the original `SecondaryStructure n`; the third uses the same class in its universal predicate.

An independent Linux rebuild on 1 December 2026 started with zero project `.olean` files and completed all 66 added source modules. The command

``` text
lake --no-ansi build RNA \
  +RNA.AtMostThree.Designability +RNA.AtMostThree.Minimum
```

returned exit code zero in 514.46 seconds with `LEAN_NUM_THREADS=4` set in the environment. Pinned dependency caches were used; this was a clean rebuild of the project source, not a rebuild of the entire Lean and Mathlib toolchain. The project source bytes were unchanged by the check. The toolchain was Lean `v4.34.0-rc1`, with Mathlib commit

``` text
de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11
```

Fresh statement checks and transitive axiom queries succeeded. Each of the three main theorems depends only on `propext`, `Classical.choice`, and `Quot.sound`. These are the standard logical foundations reported by Lean; “verified” here does not mean axiom-free. No RNA-specific axiom or admitted proof is used. The finite computations are checked with kernel reduction, rather than being accepted as external solver assertions.

The release preserves source, generated certificate data, generator scripts, target literals, build logs, statement checks, and axiom output. Regeneration and source-provenance checks complement the Lean build. They serve different purposes: regeneration checks that data and generated source agree; kernel checking validates the formal implications; semantic review checks that the implications express the intended mathematics. Earlier exact-integer implementations and separately supplied Python checks were useful development cross-checks but are not assumptions of the final Lean theorems.

## Availability and review status

This work’s source repository: <https://github.com/xxxxx119/rna-design-3>.

This work’s archival DOI: [10.5281/zenodo.24705571](https://doi.org/10.5281/zenodo.24705571).

The source DOI `10.5281/zenodo.22101755` cited in the bibliography identifies **Jogalekar’s upstream at-most-two artifact**, not the present at-most-three contribution. The inherited `formal/paper` directory likewise contains the upstream manuscript. This manuscript is supplied separately as the paper for the present release. No additional reuse license is granted for newly authored material by this note; upstream files retain their original notices and license terms.

The build and audits establish a reproducible formal endpoint for the stated model. The research note has not received independent human subject-matter peer review. Automated review, independent implementations, and kernel checking address different risks and do not establish literature priority or biological efficacy.

# Scope, remaining questions, and AI disclosure

The proved result concerns a combinatorial matching model. It does not establish a thermodynamic folding guarantee, kinetic accessibility, tertiary structure, or experimental realizability. It excludes G–U pairing and does not formally extend the theorem to a positive minimum span. Although related literature treats broader models, those results are not silently imported into the statement verified here.

The class with four or more short maximal helices remains outside this theorem. Our proof also does not characterize all designable targets, all ordinarily separated targets, or all targets accepting a particular modulus. A lower-bound certificate can establish a universal sufficient condition without being an exact state classification. Similarly, the negative witnesses prove failure at a chosen modulus without being smallest witnesses.

The compact certificate leaves useful mathematical questions. One can ask for a conceptual explanation of the four palette orbits, for an equally short proof without finite tables, for structural descriptions of the small-modulus obstructions, and for success guarantees beyond three short helices. None of these is needed to justify Theorems 1 and 2.

**Human direction and generative-AI use.** The public author, **xxxxx119**, selected and directed the research problem, set the research and publication goals, coordinated the workflow and independent checks, and takes responsibility for releasing the claims and artifacts. GPT/ChatGPT-assisted phases developed mathematical arguments, computational exploration and certificate checks, source audits, the independent Linux rebuild, and this manuscript. Codex developed the supplied Lean formalization and performed its Windows build. Claude contributed a separately supplied Python checker and independent static/source-semantic reviews; Claude did not perform the Lean build. These roles involved substantial assistance with proofs and code, not merely proofreading. The work should not be read as a claim that the human author personally wrote every proof or line of code. No AI system is listed as an author. The formal artifacts, their provenance, and the disclosed checks are the evidence for the mathematical conclusions; the identity or confidence of an AI system is not evidence of correctness.

We acknowledge the foundational separated-coloring work of Haleš and collaborators, the modulo-separation and all-long results of Boury and collaborators, Jogalekar’s at-most-two theorem and formal infrastructure, and the subsequent placement notes that helped identify the research gap. Acknowledgment does not imply endorsement of this note by those authors.

# Appendix A: exact negative targets

The following are the complete target strings. Concatenate wrapped lines without spaces. Parentheses denote paired positions; dots denote target-unpaired positions. The literal identifiers match the `Case15`, `Case162`, and `Case137` formal modules.

**15 positions; modulus 1.**

``` text
((.))((.))((.))
```

**162 positions; moduli 2 through 6.**

``` text
(((.(((((((.))))((((.))))((((.))))))))))(((.(((((((.))))((((.)))
)((((.))))))))))(((.(((((((.))))((((.))))((((.))))))))))(((((.((
(.)))))((.(((.)))))((.(((.))))))))
```

**137 positions; modulus 7.**

``` text
((.))((.(((.)))))((.(((.)))))((((((.((((((.)))(((.)))(((.)))))))
))(((.((((((.((((.)))))))(((.((((.)))))))(((.((((.)))))))))))))(
((.))))))
```

The negative conclusion for a target refers only to its specified modulus or moduli. The universal positive theorem supplies a modulo-eight coloring and a unique-design sequence for each of these same targets.

# References

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-placementnotes2026" class="csl-entry">

ArtificialZeng. 2026. “Add Exact Three-Helix Placement Notes and Independent Checks.” <https://github.com/ajogalekar/rna-at-most-two-short-helices/pull/1>.

</div>

<div id="ref-boury2024" class="csl-entry">

Boury, Théo, Laurent Bulteau, and Yann Ponty. 2024. “RNA Inverse Folding Can Be Solved in Linear Time for Structures Without Isolated Stacks or Base Pairs.” In *24th International Workshop on Algorithms in Bioinformatics (WABI 2024)*, 312:19:1–23. Leibniz International Proceedings in Informatics (LIPIcs). Schloss Dagstuhl–Leibniz-Zentrum für Informatik. <https://doi.org/10.4230/LIPIcs.WABI.2024.19>.

</div>

<div id="ref-boury2025" class="csl-entry">

Boury, Théo, Samuel Gardelle, Laurent Bulteau, and Yann Ponty. 2025. “RNA Inverse Folding Can Be Solved in Linear Time for Structures Without Isolated Stacks or Base Pairs.” *Algorithms for Molecular Biology* 20: 20. <https://doi.org/10.1186/s13015-025-00278-6>.

</div>

<div id="ref-hales2017" class="csl-entry">

Haleš, Jozef, Alice Héliou, Ján Maňuch, Yann Ponty, and Ladislav Stacho. 2017. “Combinatorial RNA Design: Designability and Structure-Approximating Algorithm in Watson–Crick and Nussinov–Jacobson Energy Models.” *Algorithmica* 79 (3): 835–56. <https://doi.org/10.1007/s00453-016-0196-x>.

</div>

<div id="ref-jogalekar2026" class="csl-entry">

Jogalekar, Ashutosh S. 2026a. “Designability of RNA Targets with up to Two Length-2 Helices.” <https://arxiv.org/abs/2608.25194v1>.

</div>

<div id="ref-jogalekarartifact" class="csl-entry">

———. 2026b. “<span class="nocase">rna-at-most-two-short-helices</span>: Formal Proof and Publication Artifact.” <https://doi.org/10.5281/zenodo.22101755>.

</div>

<div id="ref-lean4" class="csl-entry">

Moura, Leonardo de, and Sebastian Ullrich. 2021. “The Lean 4 Theorem Prover and Programming Language.” In *Automated Deduction—CADE 28*, 12699:625–35. Lecture Notes in Computer Science. <https://doi.org/10.1007/978-3-030-79876-5_37>.

</div>

<div id="ref-mathlib2020" class="csl-entry">

The mathlib Community. 2020. “The Lean Mathematical Library.” In *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs*, 367–81. ACM. <https://doi.org/10.1145/3372885.3373824>.

</div>

</div>
