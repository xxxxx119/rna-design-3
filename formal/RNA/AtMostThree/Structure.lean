import RNA.AtMostThree.TargetClass
import RNA.AtMostThree.Grammar
import RNA.AtMostTwoShort.ShortCount
import RNA.HelixTransferBridge

set_option autoImplicit false

namespace RNA.Mod8

variable {n : Nat} {T : SecondaryStructure n}

/-- A subtree keeps every paired child, in the same order as the upstream
interval tree.  The Boolean records the existence of a direct dot. -/
noncomputable def nodeTree (T : SecondaryStructure n) (p : PairedNode T) :
    PairTree :=
  .pair (decide (HasUnpairedChild T (some p)))
    (List.ofFn fun i => nodeTree T (orderedPairedChild T (some p) i))
termination_by p.val.right.val
decreasing_by
  have hm := orderedPairedChild_mem T (some p) i
  have hp : parent T (Sum.inl (orderedPairedChild T (some p) i)) = some p := by
    simpa [pairedChildren] using hm
  exact (parent_pair_contains T hp).2

noncomputable def rootTrees (T : SecondaryStructure n) : List PairTree :=
  List.ofFn fun i => nodeTree T (orderedPairedChild T none i)

theorem nodeTree_eq (p : PairedNode T) :
    nodeTree T p = .pair (decide (HasUnpairedChild T (some p)))
      (List.ofFn fun i => nodeTree T (orderedPairedChild T (some p) i)) := by
  rw [nodeTree]

private theorem nodeTree_unary {p q : PairedNode T}
    (hchildren : pairedChildren T (some p) = {q})
    (hdots : unpairedChildren T (some p) = ∅) :
    nodeTree T p = .pair false [nodeTree T q] := by
  have hcount : pairedChildCount T (some p) = 1 := by
    simp [pairedChildCount, hchildren]
  have hn : ¬ HasUnpairedChild T (some p) :=
    (noUnpairedChild_iff _).2 hdots
  rw [nodeTree_eq]
  simp only [decide_eq_false hn]
  congr 1
  apply List.ext_getElem
  · simpa using hcount
  · intro i hi hj
    have hzero : i = 0 := by simpa using hj
    subst i
    simp only [List.getElem_ofFn, List.getElem_cons_zero]
    congr 1
    have hm := orderedPairedChild_mem T (some p) ⟨0, by omega⟩
    simpa [hchildren] using hm

/-- All offsets before the terminal pair are dot-free unary nodes. -/
theorem nodeTree_head (H : MaximalHelix T) :
    nodeTree T H.headNode =
      stackPairs (H.length - 1) (nodeTree T H.terminalNode) := by
  have step (m k : Nat) (h : k + m + 1 = H.length) :
      nodeTree T (H.offsetNode ⟨k, by omega⟩) =
        stackPairs m (nodeTree T H.terminalNode) := by
    induction m generalizing k with
    | zero =>
      have hk : k = H.length - 1 := by omega
      subst k
      rfl
    | succ m ih =>
      have hk : k + 1 < H.length := by omega
      obtain ⟨hc, hd⟩ := maximalHelix_consecutive_tree_shape H k hk
      rw [nodeTree_unary hc hd, ih (k + 1) (by omega)]
      rfl
  rw [H.headNode_eq_offsetNode_zero]
  exact step (H.length - 1) 0 (by have := H.positive; omega)

theorem terminal_shape (hK : InTargetClassKLeThree T) (H : MaximalHelix T) :
    Terminal (pairedChildCount T (some H.terminalNode))
      (decide (HasUnpairedChild T (some H.terminalNode))) := by
  have hfree : MotifFree T := ⟨hK.2.2.2.1, hK.2.2.2.2⟩
  obtain ⟨e, he⟩ := loopNode_endpointType_exists hfree H.terminalNode ⟨H, rfl⟩
  cases e with
  | L =>
    obtain ⟨hd, h | h⟩ := he
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, decide_eq_true hd⟩)
  | M =>
    obtain ⟨hd, h⟩ := he
    exact Or.inr (Or.inr ⟨h, decide_eq_false hd⟩)
  | E =>
    exact Or.inl he.2

theorem root_shape (hK : InTargetClassKLeThree T) :
    RootLegal (rootTrees T).length (decide (HasUnpairedChild T none)) := by
  have hfree : MotifFree T := ⟨hK.2.2.2.1, hK.2.2.2.2⟩
  rw [rootTrees, List.length_ofFn]
  exact ⟨pairedDegree_le_four T hfree none, fun hd =>
    root_pairedChildren_le_two_of_unpaired T hfree (of_decide_eq_true hd)⟩

private theorem legalForest_ofFn {d : Nat} (ts : Fin d → PairTree)
    (ks : Fin d → Nat) (h : ∀ i, LegalHelix (ks i) (ts i)) :
    LegalForest (∑ i, ks i) (List.ofFn ts) := by
  induction d with
  | zero => simpa using LegalForest.nil
  | succ d ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun j => ts j.succ) (fun j => ks j.succ)
      (fun j => h j.succ))

/-- The exact number of short helices is the resource index of the
derivation. Recursion uses the full paired-node count of the subtree. -/
theorem legal_nodeTree (hK : InTargetClassKLeThree T) (H : MaximalHelix T) :
    LegalHelix (shortHelixSubtreeCount T H) (nodeTree T H.headNode) := by
  let d := pairedChildCount T (some H.terminalNode)
  let ks (i : Fin d) := shortHelixSubtreeCount T (outgoingHelix T H i)
  let ts (i : Fin d) := nodeTree T (orderedPairedChild T (some H.terminalNode) i)
  have hk (i : Fin d) : LegalHelix (ks i) (ts i) := by
    simpa only [ks, ts, outgoingHelix_headNode] using
      legal_nodeTree hK (outgoingHelix T H i)
  have hlen : 2 ≤ H.length := by
    by_cases ht : H.length = 2
    · omega
    · have hl := hK.2.2.1 H ht
      omega
  have hc := legalForest_ofFn ts ks hk
  have ht : Terminal (List.ofFn ts).length
      (decide (HasUnpairedChild T (some H.terminalNode))) := by
    simpa only [List.length_ofFn, d] using terminal_shape hK H
  rw [nodeTree_head H, nodeTree_eq H.terminalNode,
    shortHelixSubtreeCount_decomposition, Nat.add_comm]
  exact LegalHelix.branch hlen ht hc
termination_by helixSubtreePairCount T H
decreasing_by exact helixSubtreePairCount_outgoing_lt H i

theorem legal_rootTrees (hK : InTargetClassKLeThree T) :
    LegalForest (shortHelixCount T) (rootTrees T) := by
  rw [shortHelixCount_root_decomposition, rootTrees]
  apply legalForest_ofFn
  intro i
  simpa only [outgoingHelixAtRootSlot_head] using
    legal_nodeTree hK (outgoingHelixAtRootSlot T i)

end RNA.Mod8
