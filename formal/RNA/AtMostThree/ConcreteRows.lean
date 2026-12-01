import RNA.AtMostThree.Concrete

namespace RNA.Mod8.Concrete

variable {n : Nat} {T : SecondaryStructure n}

theorem coverNodes (ns : List (PairedNode T))
    (eq : (ns.map Subtype.val).toFinset = T.arcs) (p : PairedNode T) : p ∈ ns := by
  have hm : p.val ∈ (ns.map Subtype.val).toFinset :=
    (congrArg (fun s : Finset (Arc n) => p.val ∈ s) eq).mpr p.property
  rw [List.mem_toFinset, List.mem_map] at hm
  obtain ⟨a, ha, he⟩ := hm
  exact (Subtype.ext he : a = p) ▸ ha

/-- Check the candidate parent against the finite list of actual target
pairs, using the same smallest-encloser relation as the upstream parent. -/
def rowParent (ns : List (PairedNode T)) (p : PairedOrRootNode T)
    (c : NonRootNode T) : Prop :=
  match p with
  | none => ∀ a ∈ ns, ¬ PairedNode.StrictlyContains T a c
  | some p =>
    PairedNode.StrictlyContains T p c ∧ ∀ a ∈ ns,
      PairedNode.StrictlyContains T a c → a = p ∨ PairedNode.StrictlyContains T a (.inl p)

instance (ns : List (PairedNode T)) (p : PairedOrRootNode T) (c : NonRootNode T) :
    Decidable (rowParent ns p c) := by cases p <;> unfold rowParent <;> infer_instance

theorem parent_of_row {ns : List (PairedNode T)} (full : ∀ a, a ∈ ns)
    {p : PairedOrRootNode T} {c : NonRootNode T} (h : rowParent ns p c) :
    parent T c = p := by
  apply isParent_unique T (parent_isParent T c)
  cases p with
  | none => exact fun a => h a (full a)
  | some a => exact ⟨h.1, fun b => h.2 b (full b)⟩

def dotInRow (T : SecondaryStructure n) (table : Fin n → PairedOrRootNode T)
    (q : PairedOrRootNode T) : Prop :=
  ∃ i : Fin n, table i = q ∧ ¬ T.positionPaired i

instance (table : Fin n → PairedOrRootNode T) (q : PairedOrRootNode T) :
    Decidable (dotInRow T table q) := by unfold dotInRow; infer_instance

theorem dotRowEq (table : Fin n → PairedOrRootNode T)
    (parent_ok : ∀ u : UnpairedPosition T, parent T (.inr u) = table u.val)
    (q : PairedOrRootNode T) :
    decide (HasUnpairedChild T q) = decide (dotInRow T table q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u.val, by simpa [unpairedChildren, parent_ok] using hu, u.property⟩
  · rintro ⟨i, hi, hdot⟩
    refine ⟨⟨i, hdot⟩, ?_⟩
    simpa [unpairedChildren, parent_ok] using hi

def allowedAt (q : PairedOrRootNode T) : Prop :=
  pairedDegree T q ≤ 4 ∧ (HasUnpairedChild T q → pairedDegree T q ≤ 2)

theorem allowedOfRow (q : PairedOrRootNode T) {ps : List (PairedNode T)} {b : Bool}
    (kids : orderedPairedChildren T q = ps) (dots : decide (HasUnpairedChild T q) = b)
    (check : ps.length + q.toList.length ≤ 4 ∧ (b = true → ps.length + q.toList.length ≤ 2)) :
    allowedAt q := by
  have len := congrArg List.length kids
  rw [orderedPairedChildren_length] at len
  have degree : pairedDegree T q = ps.length + q.toList.length := by
    cases q <;> simp [pairedDegree, len, Nat.add_comm]
  exact ⟨degree ▸ check.1, fun h => degree ▸ check.2 (dots ▸ decide_eq_true h)⟩

theorem motifs_of_rows (ns : List (PairedNode T)) (full : ∀ a, a ∈ ns)
    (root : allowedAt (T := T) none) (pairs : ∀ a ∈ ns, allowedAt (some a)) : MotifFree T := by
  have bounds (q : PairedOrRootNode T) : allowedAt q := by
    cases q with
    | none => exact root
    | some a => exact pairs a (full a)
  exact ⟨fun ⟨q, h⟩ => (Nat.not_lt_of_ge (bounds q).1) h,
    fun ⟨q, hu, h⟩ => (Nat.not_lt_of_ge ((bounds q).2 hu)) h⟩

end RNA.Mod8.Concrete
