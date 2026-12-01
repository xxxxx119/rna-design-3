import RNA.AtMostThree.Structure

namespace RNA.Mod8.Concrete

private def scan : List Char → Nat → List Nat → List (Nat × Nat) →
    Option (List (Nat × Nat))
  | [], _, [], arcs => some arcs.reverse
  | [], _, _ :: _, _ => none
  | '(' :: cs, i, stack, arcs => scan cs (i+1) (i :: stack) arcs
  | ')' :: cs, i, a :: stack, arcs => scan cs (i+1) stack ((a,i) :: arcs)
  | '.' :: cs, i, stack, arcs => scan cs (i+1) stack arcs
  | _, _, _, _ => none

/-- The two ends of each matched pair, in closing order, with zero-based positions. -/
def decode (s : String) := scan s.toList 0 [] []

/-- Finite validity check using only the displayed endpoints. -/
theorem matching {n : Nat} (s : Finset (Arc n))
    (h : ∀ a ∈ s, ∀ b ∈ s,
      a.left = b.left ∨ a.left = b.right ∨ a.right = b.left ∨ a.right = b.right → a = b) :
    IsPartialMatching s := by
  intro a ha b hb hs
  obtain ⟨k, hk, hl⟩ := hs
  apply h a ha b hb
  rcases hk with hk | hk <;> rcases hl with hl | hl <;> aesop

def pairCheck {n : Nat} (a b : Arc n) : Bool :=
  (a == b || !(a.left == b.left || a.left == b.right ||
    a.right == b.left || a.right == b.right)) && !(decide (a.Crosses b))

def targetOfList {n : Nat} (arcs : List (Arc n))
    (ok : arcs.all (fun a => arcs.all (pairCheck a)) = true) : SecondaryStructure n where
  arcs := arcs.toFinset
  isPartialMatching := by
    apply matching
    intro a ha b hb h
    have safe := (List.all_eq_true.mp (List.all_eq_true.mp ok a (List.mem_toFinset.mp ha))
      b (List.mem_toFinset.mp hb))
    simp only [pairCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at safe
    rcases safe.1 with he | hs
    · exact he
    · tauto
  isNoncrossing := by
    intro a ha b hb
    have safe := List.all_eq_true.mp (List.all_eq_true.mp ok a (List.mem_toFinset.mp ha))
      b (List.mem_toFinset.mp hb)
    simp only [pairCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at safe
    exact safe.2

def headsAt {n : Nat} (T : SecondaryStructure n) (k : Nat) :=
  T.arcs.filter (fun a => IsMaximalHelixRun T a k)

theorem countAt {n : Nat} (T : SecondaryStructure n) (k : Nat) :
    (maximalHelicesOfLength T k).card = (headsAt T k).card := by
  let f := MaximalHelix.outer (T := T)
  have eq : (maximalHelicesOfLength T k).image f = headsAt T k := by
    ext a
    simp only [Finset.mem_image, mem_maximalHelicesOfLength_iff, headsAt, Finset.mem_filter]
    constructor
    · rintro ⟨H, rfl, rfl⟩
      exact ⟨H.outer_mem, H.property⟩
    · rintro ⟨_, hrun⟩
      obtain ⟨H, hout, hlen⟩ := (exists_maximalHelix_iff_run T a k).2 hrun
      exact ⟨H, hlen, hout⟩
  rw [← eq, Finset.card_image_of_injective _ MaximalHelix.outer_injective]

def outerHeads {n : Nat} (T : SecondaryStructure n) :=
  T.arcs.filter (fun a => ¬ ∃ b ∈ T.arcs, b.Stacked a)

theorem countAll {n : Nat} (T : SecondaryStructure n) :
    (maximalHelices T).card = (outerHeads T).card := by
  have eq : (maximalHelices T).image MaximalHelix.outer = outerHeads T := by
    ext a
    simp only [Finset.mem_image, mem_maximalHelices, true_and, outerHeads, Finset.mem_filter]
    constructor
    · rintro ⟨H, rfl⟩
      exact ⟨H.outer_mem, H.no_outward⟩
    · rintro ⟨ha, hno⟩
      obtain ⟨H, hH⟩ := exists_maximalHelix_containing T a ha
      exact ⟨H, H.head_eq_of_member_of_no_outward_at hH hno⟩
  rw [← eq, Finset.card_image_of_injective _ MaximalHelix.outer_injective]

theorem classOfChecks {n : Nat} (T : SecondaryStructure n)
    (short : (headsAt T 2).card ≤ 3) (one : (headsAt T 1).card = 0)
    (motifs : MotifFree T) : InTargetClassKLeThree T := by
  have noOne (H : MaximalHelix T) : H.length ≠ 1 := by
    intro eq
    have hempty := Finset.card_eq_zero.mp ((countAt T 1).trans one)
    have hm := (mem_maximalHelicesOfLength_iff T H 1).2 eq
    simp [hempty] at hm
  refine ⟨(countAt T 2).le.trans short, noOne, ?_, motifs.1, motifs.2⟩
  intro H hn
  have h1 := noOne H
  have hp := H.positive
  omega

/-- Re-indexing children by their backbone order agrees with mapping over
    the concrete sorted list. -/
theorem ordered_map {n : Nat} (T : SecondaryStructure n) (q : PairedOrRootNode T)
    {α : Type} (f : PairedNode T → α) :
    (List.ofFn fun i => f (orderedPairedChild T q i)) = (orderedPairedChildren T q).map f := by
  apply List.ext_getElem
  · simp
  · intros
    simp [orderedPairedChild]

theorem pairTreeRow {n : Nat} (T : SecondaryStructure n) (p : PairedNode T) :
    nodeTree T p = .pair (decide (HasUnpairedChild T (some p)))
      ((orderedPairedChildren T (some p)).map (nodeTree T)) := by
  rw [nodeTree_eq, ordered_map]

end RNA.Mod8.Concrete
