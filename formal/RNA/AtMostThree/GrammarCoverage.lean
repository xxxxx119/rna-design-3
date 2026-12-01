import RNA.AtMostThree.GrammarInduction

namespace RNA.Mod8

structure TermEntry where
  ids : List (Fin 15)
  dot : Bool
  h : Nat
  i : Fin 15
  cost_ok : cost i = (ids.map cost).sum + (if h = 2 then 1 else 0)
  ok : Below (stateSig i) (HelixSig h dot (ids.map stateSig))

structure RootEntry where
  ids : List (Fin 15)
  dot : Bool
  ok : Root dot (ids.map stateSig)

private theorem aligned_perm {α β : Type} {r : α → β → Prop}
    {xs ys : List α} {cs : List β} (perm : xs.Perm ys) (align : Aligned r xs cs) :
    ∃ ds, cs.Perm ds ∧ Aligned r ys ds := by
  induction perm generalizing cs with
  | nil => cases align; exact ⟨[], .nil, .nil⟩
  | cons x _ ih =>
    cases align with
    | cons head tail =>
      obtain ⟨ds, pd, hd⟩ := ih tail
      exact ⟨_ :: ds, .cons _ pd, .cons head hd⟩
  | swap x y xs =>
    cases align with
    | cons a rest => cases rest with
      | cons b tail => exact ⟨_, .swap _ _ _, .cons b (.cons a tail)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨mid, lhs, ok⟩ := ih₁ align
    obtain ⟨ds, rhs, out⟩ := ih₂ ok
    exact ⟨ds, lhs.trans rhs, out⟩

private theorem capacity_perm {cs ds : List Col} (p : cs.Perm ds) :
    capacity cs → capacity ds := by
  simp only [capacity, p.count_eq]
  exact id

theorem node_perm {ss ts : List Sig} (p : ss.Perm ts) (e : Bool) :
    Below (Node e ss) (Node e ts) := by
  rintro u c ⟨gray, dots, cs, choices, caps⟩
  obtain ⟨ds, perm, color⟩ := aligned_perm p choices
  exact ⟨gray, dots, ds, color, capacity_perm (.cons _ perm) caps⟩

theorem helix_perm {ss ts : List Sig} (p : ss.Perm ts) (h : Nat) (e : Bool) :
    Below (HelixSig h e ss) (HelixSig h e ts) :=
  stacks_mono (node_perm p e) (h-1)

theorem root_perm {ss ts : List Sig} (p : ss.Perm ts) (e : Bool) :
    Root e ss → Root e ts := by
  rintro ⟨u, cs, dots, choices, caps⟩
  obtain ⟨ds, perm, color⟩ := aligned_perm p choices
  exact ⟨u, ds, dots, color, capacity_perm perm caps⟩

def canonical (ids : List (Fin 15)) := ids.mergeSort

private theorem canonical_sorted (ids : List (Fin 15)) :
    (canonical ids).Pairwise (fun a b => a.val ≤ b.val) := by
  have trans : ∀ (a b c : Fin 15), decide (a ≤ b) = true → decide (b ≤ c) = true →
      decide (a ≤ c) = true := by simp; omega
  have total : ∀ (a b : Fin 15), (decide (a ≤ b) || decide (b ≤ a)) = true := by simp; omega
  simpa [canonical, Fin.le_def] using List.pairwise_mergeSort trans total ids

/-- Nondecreasing lists of a fixed length, under an exact remaining budget.
The initial minimum state index is zero. Duplicate state IDs remain legal. -/
def budgetTuples : Nat → Nat → Nat → List (List (Fin 15))
  | 0, _, _ => [[]]
  | d+1, budget, low => (List.finRange 15).flatMap fun i =>
      if low ≤ i.val ∧ cost i ≤ budget then
        (budgetTuples d (budget - cost i) i.val).map (i :: ·)
      else []

private theorem tuples_complete (ids : List (Fin 15)) (budget low : Nat)
    (sorted : ids.Pairwise (fun a b => a.val ≤ b.val))
    (admissible : ∀ i ∈ ids, low ≤ i.val) (limit : (ids.map cost).sum ≤ budget) :
    ids ∈ budgetTuples ids.length budget low := by
  induction ids generalizing budget low with
  | nil => simp [budgetTuples]
  | cons i ids ih =>
    simp only [List.map_cons, List.sum_cons] at limit
    have entry : low ≤ i.val ∧ cost i ≤ budget :=
      ⟨admissible i (by simp), by omega⟩
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_finRange i, ?_⟩
    simp only [entry]
    exact List.mem_map.mpr ⟨ids, ih _ _ (List.pairwise_cons.mp sorted).2
      (List.pairwise_cons.mp sorted).1 (by omega), rfl⟩

def termShapes : List (Nat × Bool) := [(0,false),(0,true),(1,true),(2,false),(3,false)]
def rootShapes : List (Nat × Bool) :=
  [(0,false),(1,false),(2,false),(3,false),(4,false),(0,true),(1,true),(2,true)]

private theorem mem_termShapes {d : Nat} {e : Bool} (h : Terminal d e) :
    (d,e) ∈ termShapes := by
  cases e <;> simp_all [Terminal, termShapes] <;> omega

private theorem mem_rootShapes {d : Nat} {e : Bool} (h : RootLegal d e) :
    (d,e) ∈ rootShapes := by
  cases e <;> simp_all [RootLegal, rootShapes] <;> omega

def termMatch (row : TermEntry) (ids : List (Fin 15)) (dot : Bool) (h : Nat) : Bool :=
  row.ids == ids && row.dot == dot && row.h == h

def rootMatch (row : RootEntry) (ids : List (Fin 15)) (dot : Bool) : Bool :=
  row.ids == ids && row.dot == dot

def checkTermCoverage (lookup : List (Fin 15) → Bool → Nat → TermEntry) : Bool :=
  termShapes.all fun (d,e) =>
    (budgetTuples d 3 0).all fun ids =>
      (List.range' 2 9).all fun h =>
        if (ids.map cost).sum + (if h = 2 then 1 else 0) ≤ 3 then
          termMatch (lookup ids e h) ids e h
        else true

def checkRootCoverage (lookup : List (Fin 15) → Bool → RootEntry) : Bool :=
  rootShapes.all fun (d,e) =>
    (budgetTuples d 3 0).all fun ids => rootMatch (lookup ids e) ids e

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
/-- Independent kernel counts of the domain on which lookups are checked. -/
theorem coverage_counts :
    ((termShapes.map (fun shape => (budgetTuples shape.1 3 0).length)).sum = 265) ∧
    ((termShapes.map (fun shape => ((budgetTuples shape.1 3 0).map fun ids =>
        ((List.range' 2 9).filter fun h =>
          (ids.map cost).sum + (if h = 2 then 1 else 0) ≤ 3).length).sum)).sum = 2261) ∧
    ((rootShapes.map (fun shape => (budgetTuples shape.1 3 0).length)).sum = 699) := by
  decide

private theorem canonical_in {ids : List (Fin 15)} (budget : (ids.map cost).sum ≤ 3) :
    canonical ids ∈ budgetTuples ids.length 3 0 := by
  have p : (canonical ids).Perm ids := List.mergeSort_perm _ _
  have g := tuples_complete (canonical ids) 3 0 (canonical_sorted ids) (by simp)
    (by rwa [(p.map cost).sum_nat])
  rwa [p.length_eq] at g

theorem closure_of_coverage {lookup} (passed : checkTermCoverage lookup = true) : ClosureSpec := by
  intro ids h dot term lo hi budget
  have p : (canonical ids).Perm ids := List.mergeSort_perm _ _
  have sc : ((canonical ids).map cost).sum = (ids.map cost).sum := (p.map cost).sum_nat
  have g := List.all_eq_true.mp passed (ids.length,dot) (mem_termShapes term)
  have row := List.all_eq_true.mp (List.all_eq_true.mp g (canonical ids) (canonical_in (by omega)))
    h (List.mem_range'_1.mpr ⟨lo, by omega⟩)
  change (if _ then termMatch _ _ _ _ else true) = true at row
  have cap : ((canonical ids).map cost).sum + (if h = 2 then 1 else 0) ≤ 3 := by rwa [sc]
  simp only [cap, ↓reduceIte] at row
  simp only [termMatch, Bool.and_eq_true, beq_iff_eq] at row
  let item := lookup (canonical ids) dot h
  have hids : item.ids = canonical ids := row.1.1
  have hdot : item.dot = dot := row.1.2
  have hlen : item.h = h := row.2
  refine ⟨item.i, by simpa only [hids, hlen, sc] using item.cost_ok, ?_⟩
  have ok := item.ok
  rw [hids, hlen, hdot] at ok
  exact fun u c hu => helix_perm (p.map stateSig) h dot u c (ok u c hu)

theorem root_of_coverage {lookup} (passed : checkRootCoverage lookup = true) : RootSpec := by
  intro ids dot shape budget
  have p : (canonical ids).Perm ids := List.mergeSort_perm _ _
  have g := List.all_eq_true.mp passed (ids.length,dot) (mem_rootShapes shape)
  have row := List.all_eq_true.mp g (canonical ids) (canonical_in budget)
  change rootMatch _ _ _ = true at row
  simp only [rootMatch, Bool.and_eq_true, beq_iff_eq] at row
  let item := lookup (canonical ids) dot
  have ok := item.ok
  change item.ids = _ ∧ item.dot = _ at row
  rw [row.1, row.2] at ok
  exact root_perm (p.map stateSig) dot ok

end RNA.Mod8
