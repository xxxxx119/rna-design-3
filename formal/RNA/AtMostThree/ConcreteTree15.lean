import RNA.AtMostThree.Concrete15
import RNA.AtMostThree.ConcreteRows
import RNA.AtMostThree.ConcreteOrder

namespace RNA.Mod8.Concrete.Case15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def nodes : List (PairedNode target) := [p1, p0, p3, p2, p5, p4]
private theorem full : ∀ a, a ∈ nodes := coverNodes nodes (by decide +kernel)
private theorem sorted : nodes.Pairwise (· < ·) := by
  change nodes.Pairwise (fun a b => a.val.left < b.val.left)
  decide +kernel
private def table (i : Fin 15) : PairedOrRootNode target :=
  (#[none, some p1, some p0, some p1, none, none, some p3, some p2, some p3, none, none, some p5, some p4, some p5, none])[i.val]?.join
private theorem paired_table : ∀ a ∈ nodes, rowParent nodes (table a.val.left) (.inl a) := by decide +kernel
private theorem pairs_ok (p : PairedNode target) : parent target (.inl p) = table p.val.left :=
  parent_of_row full (paired_table p (full p))
private theorem dot_table : ∀ i : Fin 15, if h : ¬ target.positionPaired i then
    rowParent nodes (table i) (.inr ⟨i, h⟩) else True := by decide +kernel
private theorem dots_ok (u : UnpairedPosition target) : parent target (.inr u) = table u.val := by
  apply parent_of_row full
  simpa only [dite_eq_left u.property] using dot_table u.val

private theorem kids0 : orderedPairedChildren target (some p0) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p0)).trans (by decide +kernel)
private theorem dot0 : decide (HasUnpairedChild target (some p0)) = true :=
  (dotRowEq table dots_ok (some p0)).trans (by decide +kernel)
private theorem bound0 : allowedAt (some p0) := allowedOfRow _ kids0 dot0 (by decide)
private theorem tree0 : nodeTree target p0 = negativeTree0 := by
  rw [pairTreeRow, kids0, dot0]
  simp only [negativeTree0, List.map_nil]

private theorem kids1 : orderedPairedChildren target (some p1) = [p0] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p1)).trans (by decide +kernel)
private theorem dot1 : decide (HasUnpairedChild target (some p1)) = false :=
  (dotRowEq table dots_ok (some p1)).trans (by decide +kernel)
private theorem bound1 : allowedAt (some p1) := allowedOfRow _ kids1 dot1 (by decide)
private theorem tree1 : nodeTree target p1 = negativeTree1 := by
  rw [pairTreeRow, kids1, dot1]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree0]

private theorem kids2 : orderedPairedChildren target (some p2) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p2)).trans (by decide +kernel)
private theorem dot2 : decide (HasUnpairedChild target (some p2)) = true :=
  (dotRowEq table dots_ok (some p2)).trans (by decide +kernel)
private theorem bound2 : allowedAt (some p2) := allowedOfRow _ kids2 dot2 (by decide)
private theorem tree2 : nodeTree target p2 = negativeTree0 := by
  rw [pairTreeRow, kids2, dot2]
  simp only [negativeTree0, List.map_nil]

private theorem kids3 : orderedPairedChildren target (some p3) = [p2] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p3)).trans (by decide +kernel)
private theorem dot3 : decide (HasUnpairedChild target (some p3)) = false :=
  (dotRowEq table dots_ok (some p3)).trans (by decide +kernel)
private theorem bound3 : allowedAt (some p3) := allowedOfRow _ kids3 dot3 (by decide)
private theorem tree3 : nodeTree target p3 = negativeTree1 := by
  rw [pairTreeRow, kids3, dot3]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree2]

private theorem kids4 : orderedPairedChildren target (some p4) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p4)).trans (by decide +kernel)
private theorem dot4 : decide (HasUnpairedChild target (some p4)) = true :=
  (dotRowEq table dots_ok (some p4)).trans (by decide +kernel)
private theorem bound4 : allowedAt (some p4) := allowedOfRow _ kids4 dot4 (by decide)
private theorem tree4 : nodeTree target p4 = negativeTree0 := by
  rw [pairTreeRow, kids4, dot4]
  simp only [negativeTree0, List.map_nil]

private theorem kids5 : orderedPairedChildren target (some p5) = [p4] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p5)).trans (by decide +kernel)
private theorem dot5 : decide (HasUnpairedChild target (some p5)) = false :=
  (dotRowEq table dots_ok (some p5)).trans (by decide +kernel)
private theorem bound5 : allowedAt (some p5) := allowedOfRow _ kids5 dot5 (by decide)
private theorem tree5 : nodeTree target p5 = negativeTree1 := by
  rw [pairTreeRow, kids5, dot5]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree4]

theorem root_dots : decide (HasUnpairedChild target none) = case15Dots :=
  (dotRowEq table dots_ok none).trans (by decide +kernel)
private theorem roots_ok : orderedPairedChildren target none = [p1, p3, p5] :=
  (ordered_row_of_list nodes full sorted table pairs_ok none).trans (by decide +kernel)
theorem forest : rootTrees target = case15Trees := by
  rw [rootTrees, ordered_map, roots_ok]
  simp only [case15Trees, List.map_nil, List.map_cons, tree1, tree3, tree5]
theorem member : InTargetClassKLeThree target := by
  apply classOfChecks target ((countAt target 2).symm.le.trans short_count.le) no_one
  apply motifs_of_rows nodes full (allowedOfRow none roots_ok root_dots (by decide))
  simp only [nodes, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨bound1, bound0, bound3, bound2, bound5, bound4, fun _ => trivial⟩

end RNA.Mod8.Concrete.Case15
