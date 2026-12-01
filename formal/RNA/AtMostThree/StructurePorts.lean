import RNA.AtMostThree.Structure
import RNA.AtMostThree.Ports

set_option autoImplicit false

namespace RNA.Mod8

variable {n : Nat} {T : SecondaryStructure n}

private theorem forest_vector {d : Nat} {u : Pal} (ts : Fin d → PairTree)
    (cs : List Col) (valid : RealizesForest u (List.ofFn ts) cs) :
    ∃ f : Fin d → Col, List.ofFn f = cs ∧ ∀ i, Realizes (ts i) u (f i) := by
  induction d generalizing cs with
  | zero =>
    rw [List.ofFn_zero] at valid
    cases valid
    exact ⟨Fin.elim0, List.ofFn_zero, fun i => Fin.elim0 i⟩
  | succ d ih =>
    rw [List.ofFn_succ] at valid
    cases valid with
    | cons first rest =>
      rename_i c tail
      obtain ⟨f, hlist, hchild⟩ := ih (fun i => ts i.succ) _ rest
      refine ⟨Fin.cases c f, ?_, ?_⟩
      · simpa only [List.ofFn_succ, Fin.cases_zero, Fin.cases_succ] using
          congrArg (List.cons c) hlist
      · intro i
        exact Fin.cases first (fun j => hchild j) i

private structure NodeAssignment (p : PairedNode T) where
  input : Pal
  color : Col
  valid : Realizes (nodeTree T p) input color

private structure PortsAt (q : PairedOrRootNode T) (u : Pal) where
  colors : Fin (pairedChildCount T q) → Col
  valid : ∀ i, Realizes (nodeTree T (orderedPairedChild T q i)) u (colors i)

private structure PairRow {p : PairedNode T} (s : NodeAssignment p)
    extends PortsAt (some p) (childPalette s.input s.color) where
  gray : s.color = 2 → (mask s.input).testBit 0 = false
  dots : HasUnpairedChild T (some p) → (mask s.input).testBit (delta s.color).val = true
  proper : capacity (inverse s.color :: List.ofFn colors)

private noncomputable def pairRow {p : PairedNode T} (s : NodeAssignment p) :
    PairRow s := Classical.choice (by
  have h := s.valid
  rw [nodeTree_eq] at h
  cases h with
  | pair gray dots kids proper =>
    obtain ⟨f, heq, hv⟩ := forest_vector _ _ kids
    exact ⟨⟨⟨f, hv⟩, gray, fun hd => dots (decide_eq_true hd), by simpa only [heq] using proper⟩⟩)

private noncomputable def PortsAt.atChild {q : PairedOrRootNode T} {u : Pal}
    (row : PortsAt q u) (p : PairedNode T) (hp : p ∈ pairedChildren T q) :
    NodeAssignment p :=
  let i := pairedChildIndex T q p hp
  { input := u
    color := row.colors i
    valid := by simpa [i] using row.valid i }

private noncomputable def routedState {u : Pal} (root : PortsAt (T := T) none u)
    (p : PairedNode T) : NodeAssignment p :=
  match hp : parent T (.inl p) with
  | none => root.atChild p (by simpa [pairedChildren] using hp)
  | some q =>
    (pairRow (routedState root q)).toPortsAt.atChild p
      (by simpa [pairedChildren] using hp)
termination_by p.val.left.val
decreasing_by exact (parent_pair_contains T hp).1

private theorem index_ordered (q : PairedOrRootNode T)
    (i : Fin (pairedChildCount T q))
    (hm : orderedPairedChild T q i ∈ pairedChildren T q) :
    pairedChildIndex T q (orderedPairedChild T q i) hm = i := by
  apply orderedPairedChild_injective T q
  exact orderedPairedChild_pairedChildIndex T q _ hm

private theorem routedState_some {u : Pal} (root : PortsAt (T := T) none u)
    (q : PairedNode T) (i : Fin (pairedChildCount T (some q))) :
    (routedState root (orderedPairedChild T (some q) i)).color =
      (pairRow (routedState root q)).colors i := by
  have hm := orderedPairedChild_mem T (some q) i
  have hp : parent T (.inl (orderedPairedChild T (some q) i)) = some q := by
    simpa [pairedChildren] using hm
  rw [routedState]
  split <;> simp_all [PortsAt.atChild]
  subst_vars
  rw [index_ordered]

private theorem routedState_none {u : Pal} (root : PortsAt (T := T) none u)
    (i : Fin (pairedChildCount T none)) :
    (routedState root (orderedPairedChild T none i)).color = root.colors i := by
  have hm := orderedPairedChild_mem T none i
  have hp : parent T (.inl (orderedPairedChild T none i)) = none := by
    simpa [pairedChildren] using hm
  rw [routedState]
  split <;> simp_all [PortsAt.atChild, index_ordered]

private noncomputable def routedPal {u : Pal} (root : PortsAt (T := T) none u) :
    PairedOrRootNode T → Pal
  | none => u
  | some p => childPalette (routedState root p).input (routedState root p).color

private theorem input_parent {u : Pal} (root : PortsAt (T := T) none u)
    (p : PairedNode T) :
    (routedState root p).input = routedPal root (parent T (.inl p)) := by
  rw [routedState]
  split <;> simp_all [PortsAt.atChild, routedPal]

/-- Choose one entire child row before projecting the witness for any
individual child. Its siblings therefore see the same palette and row.
The unique parent determines the chosen assignment at every actual pair. -/
theorem routedOfRootColoring (h : RootColoring (decide (HasUnpairedChild T none))
    (rootTrees T)) : Nonempty (Routed T) := by
  obtain ⟨u, cs, rootdots, valid, proper⟩ := h
  obtain ⟨f, heq, hv⟩ := forest_vector _ _ valid
  let root : PortsAt (T := T) none u := ⟨f, hv⟩
  refine ⟨{ head := fun p => (routedState root p).color
            pal := routedPal root
            step := ?_
            gray := ?_
            dots := ?_
            proper := ?_ }⟩
  · intro p
    exact congrArg (fun v => childPalette v (routedState root p).color)
      (input_parent root p)
  · intro p hgray
    change (mask (childPalette _ _)).testBit 0 = false
    rw [hgray, childPalette_gray]
    exact (pairRow (routedState root p)).gray hgray
  · intro q hd
    cases q with
    | none => exact rootdots (decide_eq_true hd)
    | some p =>
      change (mask (childPalette _ _)).testBit 0 = true
      rw [childPalette_zero]
      exact (pairRow (routedState root p)).dots hd
  · intro q
    cases q with
    | none =>
      change capacity (List.ofFn fun i => (routedState root (orderedPairedChild T none i)).color)
      simpa only [routedState_none, root, heq] using (show capacity cs from proper)
    | some p =>
      change capacity (inverse (routedState root p).color ::
        List.ofFn fun i => (routedState root (orderedPairedChild T (some p) i)).color)
      simpa only [routedState_some] using (pairRow (routedState root p)).proper

end RNA.Mod8
