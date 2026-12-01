import RNA.AtMostThree.Concrete

namespace RNA.Mod8.Concrete

/-- Read a sorted child list directly from an independently justified table
of parents. Strict left-endpoint order supplies both uniqueness and order. -/
theorem ordered_row_of_list {n : Nat} {T : SecondaryStructure n}
    (nodes : List (PairedNode T)) (complete : ∀ a, a ∈ nodes)
    (sorted : nodes.Pairwise (· < ·)) (table : Fin n → PairedOrRootNode T)
    (parents : ∀ a : PairedNode T, parent T (.inl a) = table a.val.left)
    (q : PairedOrRootNode T) :
    orderedPairedChildren T q = nodes.filter (fun a => decide (table a.val.left = q)) := by
  let choose := fun a : PairedNode T => decide (table a.val.left = q)
  have eqset : pairedChildren T q = (nodes.filter choose).toFinset := by
    ext a
    simp [pairedChildren, choose, complete a, parents a]
  have pairwise : (nodes.filter choose).Pairwise (· < ·) := sorted.filter choose
  unfold orderedPairedChildren
  rw [eqset]
  exact (List.toFinset_sort (· ≤ ·) pairwise.nodup).2 (pairwise.imp fun h => le_of_lt h)

end RNA.Mod8.Concrete
