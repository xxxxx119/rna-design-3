import RNA.AtMostThree.NegativeDPSemantics
import RNA.AtMostThree.Structure
import RNA.AtMostThree.ColorTransfer

namespace RNA.NegativeDP
open RNA.Mod8

variable {n : Nat} {T : SecondaryStructure n}

private def code : Color → Col
  | .black => 0
  | .white => 1
  | .grey => 2

private theorem code_inv (c : Color) : code (Color.inv c) = inverse (code c) := by
  cases c <;> rfl

private theorem capacity_of_proper (cs : List Color)
    (ok : ProperExposure (cs : Multiset Color)) : capacity (cs.map code) := by
  have counts :
      (cs.map code).count 0 = cs.count Color.black ∧
      (cs.map code).count 1 = cs.count Color.white ∧
      (cs.map code).count 2 = cs.count Color.grey := by
    clear ok
    induction cs with
    | nil => simp
    | cons c cs ih =>
      obtain ⟨b, w, g⟩ := ih
      cases c <;> simp [code, b, w, g]
  simp only [capacity, counts.1, counts.2.1, counts.2.2]
  simpa only [ProperExposure, Multiset.coe_count] using ok

private theorem proper_row (χ : Coloring T) (h : ProperColoring χ) (q : PairedOrRootNode T) :
    capacity ((q.toList.map fun a => inverse (code (χ a))) ++
      List.ofFn fun i => code (χ (orderedPairedChild T q i))) := by
  let cs := List.ofFn fun i => χ (orderedPairedChild T q i)
  have eqcs : childColorMultiset χ q = (cs : Multiset Color) := by
    rw [childColorMultiset_eq_portMultiset_of_childPortsInstalled χ q
      (fun i => χ (orderedPairedChild T q i)) (fun _ => rfl)]
    simp [cs, portMultiset, Fin.univ_val_map]
  have hq := h q
  cases q with
  | none =>
    rw [exposedMultiset_root, eqcs] at hq
    simpa [cs, List.map_ofFn, Function.comp_def] using capacity_of_proper cs hq
  | some p =>
    rw [exposedMultiset_paired, eqcs] at hq
    change capacity (inverse (code (χ p)) :: List.ofFn fun i => code (χ (orderedPairedChild T (some p) i)))
    simpa only [cs, List.map_ofFn, List.map_cons, Function.comp_def, code_inv] using
      capacity_of_proper ((Color.inv (χ p)) :: cs) hq

private def lev (m : Nat) (z : Int) : Nat := (z % (m : Int)).toNat

private theorem lev_cast (hm : 0 < m) (z : Int) :
    ((lev m z : Nat) : Int) = z % (m : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem lev_lt (hm : 0 < m) (z : Int) : lev m z < m := by
  have h₁ := lev_cast hm z
  have h₂ := Int.emod_lt_of_pos z (show 0 < (m : Int) by omega)
  omega

private theorem lev_advance (hm : 0 < m) (z : Int) (c : Color) :
    advance m (lev m z) (code c) = lev m (z + c.delta) := by
  apply Int.ofNat_inj.mp
  rw [lev_cast hm]
  unfold advance
  rw [Int.natCast_emod, Int.natCast_add, lev_cast hm]
  cases c with
  | black =>
    change (z % (m : Int) + 1) % (m : Int) = (z + 1) % (m : Int)
    simp
  | grey =>
    change (z % (m : Int) + 0) % (m : Int) = (z + 0) % (m : Int)
    simp
  | white =>
    change (z % (m : Int) + ((m - 1 : Nat) : Int)) % (m : Int) = (z + (-1)) % (m : Int)
    rw [Int.ofNat_sub (by omega)]
    simp only [Int.natCast_one]
    have he : z % (m : Int) + ((m : Int) - 1) = (z % (m : Int) + (-1)) + m := by omega
    rw [he]
    simp

private noncomputable def dotBits (χ : Coloring T) (m : Nat) : List Bool := by
  classical
  exact List.ofFn fun i : Fin m => decide (∃ u : UnpairedPosition T, lev m (unpairedLevel χ u) = i.val)

private noncomputable def maskOf (χ : Coloring T) (m : Nat) : Fin (2^m) :=
  let bv := BitVec.ofBoolListLE (dotBits χ m)
  ⟨bv.toNat, by simpa [bv, dotBits] using bv.isLt⟩

private theorem mask_spec (χ : Coloring T) (m r : Nat) (hr : r < m) :
    (maskOf χ m).val.testBit r = true ↔
      ∃ u : UnpairedPosition T, lev m (unpairedLevel χ u) = r := by
  classical
  change (BitVec.ofBoolListLE (dotBits χ m)).getLsbD r = true ↔ _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp only [dotBits, List.getElem?_ofFn, hr, ↓reduceDIte, Option.getD_some, decide_eq_true_eq]

private theorem forest_ofFn {m U z d : Nat} (ts : Fin d → PairTree) (cs : Fin d → Col)
    (h : ∀ i, PairOK m U z (ts i) (cs i)) :
    ForestOK m U z (List.ofFn ts) (List.ofFn cs) := by
  induction d with
  | zero => simp only [List.ofFn_zero]; exact .nil
  | succ d ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => ts i.succ) (fun i => cs i.succ) (fun i => h i.succ))

private theorem pair_ok {m : Nat} (hm : 0 < m) (χ : Coloring T) (hp : ProperColoring χ)
    (hs : ModuloSeparated m χ) (p : PairedNode T) :
    PairOK m (maskOf χ m).val (lev m (entryLevel χ p)) (nodeTree T p) (code (χ p)) := by
  have next : advance m (lev m (entryLevel χ p)) (code (χ p)) =
      lev m (pairedLevel χ p) := lev_advance hm _ _
  rw [nodeTree_eq]
  apply PairOK.pair (cs := List.ofFn fun i => code (χ (orderedPairedChild T (some p) i)))
  · intro hg
    rw [next, Bool.eq_false_iff]
    intro bad
    obtain ⟨u, hu⟩ := (mask_spec χ _ _ (lev_lt hm _)).1 bad
    have hgrey : χ p = .grey := by cases h : χ p <;> simp_all [code]
    apply hs p hgrey u
    simpa only [lev_cast hm] using congrArg (fun x : Nat => (x : Int)) hu.symm
  · intro hd
    obtain ⟨u, hu⟩ := (of_decide_eq_true hd : HasUnpairedChild T (some p))
    rw [next]
    exact (mask_spec χ _ _ (lev_lt hm _)).2 ⟨u, congrArg (lev m)
      (unpairedLevel_of_mem_pairedChildren χ hu)⟩
  · rw [next]
    apply forest_ofFn
    intro i
    have hc := orderedPairedChild_mem T (some p) i
    rw [← entryLevel_of_mem_pairedChildren χ hc]
    exact pair_ok hm χ hp hs _
  · exact proper_row χ hp (some p)
termination_by p.val.right.val
decreasing_by
  have hc := orderedPairedChild_mem T (some p) i
  have hpar : parent T (.inl (orderedPairedChild T (some p) i)) = some p := by
    simpa [pairedChildren] using hc
  exact (parent_pair_contains T hpar).2

/-- Every proper, modulo-separated coloring of the upstream target induces
an accepted root with the mask of its actually occupied dot residues. -/
theorem rootOK_of_coloring {m : Nat} (hm : 0 < m) (χ : Coloring T)
    (hp : ProperColoring χ) (hs : ModuloSeparated m χ) :
    ∃ U : Fin (2^m), RootOK m U.val (decide (HasUnpairedChild T none)) (rootTrees T) := by
  refine ⟨maskOf χ m, List.ofFn (fun i => code (χ (orderedPairedChild T none i))), ?_, ?_, ?_⟩
  · intro hd
    obtain ⟨u, hu⟩ := (of_decide_eq_true hd : HasUnpairedChild T none)
    apply (mask_spec χ _ 0 hm).2
    exact ⟨u, by simp [unpairedLevel_of_mem_rootChildren χ hu, lev]⟩
  · apply forest_ofFn
    intro i
    have hc := orderedPairedChild_mem T none i
    simpa [entryLevel_of_mem_rootChildren χ hc, lev] using
      pair_ok hm χ hp hs (orderedPairedChild T none i)
  · exact proper_row χ hp none

end RNA.NegativeDP
