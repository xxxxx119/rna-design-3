import RNA.AtMostThree.Ports

namespace RNA.Mod8

def asColor (c : Col) : Color :=
  if c = 0 then .black else if c = 1 then .white else .grey

private theorem asColor_inverse : ∀ c : Col, asColor (inverse c) = (asColor c).inv := by decide
private theorem asColor_eq_gray : ∀ c : Col, asColor c = .grey ↔ c = 2 := by decide

private theorem counts (cs : List Col) :
    (cs.map asColor).count .black = cs.count 0 ∧
    (cs.map asColor).count .white = cs.count 1 ∧
    (cs.map asColor).count .grey = cs.count 2 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hb, hw, hg⟩ := ih
    fin_cases c <;> simp [asColor, hb, hw, hg] at *

private theorem proper_of_capacity {cs : List Col} (h : capacity cs) :
    ProperExposure ((cs.map asColor : List Color) : Multiset Color) := by
  obtain ⟨hb, hw, hg⟩ := counts cs
  simpa only [ProperExposure, Multiset.coe_count, hb, hw, hg, capacity] using! h

variable {n : Nat} {T : SecondaryStructure n}

def Routed.coloring (R : Routed T) : Coloring T := fun p => asColor (R.head p)

private theorem children_eq (R : Routed T) (q : PairedOrRootNode T) :
    childColorMultiset R.coloring q =
      ((List.ofFn fun i => R.head (orderedPairedChild T q i)).map asColor : List Color) := by
  rw [childColorMultiset_eq_portMultiset_of_childPortsInstalled R.coloring q
    (fun i => R.coloring (orderedPairedChild T q i)) (fun _ => rfl)]
  simp only [portMultiset, Fin.univ_val_map, List.map_ofFn, Routed.coloring, Function.comp_def]

theorem Routed.properColoring (R : Routed T) : ProperColoring R.coloring := by
  intro q
  have h := proper_of_capacity (R.proper q)
  cases q with
  | none => simpa [exposedMultiset_root, children_eq] using h
  | some p =>
    simp only [exposedMultiset_paired, children_eq, Routed.coloring]
    simpa [asColor_inverse] using h

/-- Residue relative to the current loop, using Euclidean remainder for
    negative integer levels (in particular after a white pair). -/
def residue (z : Int) : Fin 8 := ⟨(z % 8).toNat, by omega⟩

private theorem shifted : ∀ (u : Pal) (c : Col) (r : Fin 8),
    (mask (childPalette u c)).testBit r.val =
      (mask u).testBit ((r + delta c).val) := by decide

private theorem residue_step (z : Int) (r : Fin 8) (c : Col) :
    residue (z + (asColor c).delta + (r.val : Int)) =
      residue (z + ((r + delta c).val : Int)) := by
  apply Fin.ext
  fin_cases c <;> simp [residue, asColor, delta, Fin.add_def] <;> omega

private def height (q : PairedOrRootNode T) : Nat :=
  match q with
  | none => 0
  | some p => p.val.left.val + 1

private theorem height_parent (p : PairedNode T) :
    height (parent T (.inl p)) < height (some p) := by
  cases hp : parent T (.inl p) with
  | none => simp [height]
  | some a =>
    have h := (parent_pair_contains T hp).1
    exact Nat.succ_lt_succ h

/-- Every local palette is the single root palette expressed in the level
    coordinates of that loop. -/
theorem Routed.lookup (R : Routed T) (q : PairedOrRootNode T) (r : Fin 8) :
    (mask (R.pal q)).testBit r.val =
      (mask (R.pal none)).testBit (residue (interfaceLevel R.coloring q + (r.val : Int))).val := by
  cases q with
  | none =>
    congr 1
    simp [interfaceLevel, residue, Int.emod_eq_of_lt,
      show (r.val : Int) < 8 by exact_mod_cast r.isLt]
  | some p =>
    rw [R.step, shifted, R.lookup (parent T (.inl p)) (r + delta (R.head p))]
    congr 2
    change residue (interfaceLevel R.coloring (parent T (.inl p)) + _) =
      residue ((entryLevel R.coloring p + (R.coloring p).delta) + _)
    rw [entryLevel_eq_interfaceLevel]
    exact (residue_step _ _ _).symm
termination_by height q
decreasing_by exact height_parent p

theorem Routed.moduloSeparated (R : Routed T) : ModuloSeparated 8 R.coloring := by
  intro g hg u hEq
  have gray := R.gray g ((asColor_eq_gray _).mp hg)
  let q := parent T (.inr u)
  have hdot : HasUnpairedChild T q := ⟨u, by simp [q, unpairedChildren]⟩
  have dot := R.dots q hdot
  have hg' := R.lookup (some g) 0
  have hu' := R.lookup q 0
  simp only [Fin.val_zero, Int.natCast_zero, add_zero] at hg' hu'
  change (mask (R.pal (some g))).testBit 0 =
    (mask (R.pal none)).testBit (residue (pairedLevel R.coloring g)).val at hg'
  change (mask (R.pal q)).testBit 0 =
    (mask (R.pal none)).testBit (residue (unpairedLevel R.coloring u)).val at hu'
  have same : residue (pairedLevel R.coloring g) = residue (unpairedLevel R.coloring u) := by
    apply Fin.ext
    exact congrArg Int.toNat hEq
  rw [hg', same, ← hu', dot] at gray
  contradiction

end RNA.Mod8
