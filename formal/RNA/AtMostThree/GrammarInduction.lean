import RNA.AtMostThree.Grammar

namespace RNA.Mod8

/-- Finite obligations use exact costs of child states in their original order. -/
def ClosureSpec : Prop :=
  ∀ (is : List (Fin 15)) (h : Nat) (dot : Bool),
    Terminal is.length dot → 2 ≤ h → h ≤ 10 →
    (is.map cost).sum + (if h = 2 then 1 else 0) ≤ 3 →
    ∃ i : Fin 15, cost i = (is.map cost).sum + (if h = 2 then 1 else 0) ∧
      Below (stateSig i) (HelixSig h dot (is.map stateSig))

def RootSpec : Prop :=
  ∀ (is : List (Fin 15)) (dot : Bool), RootLegal is.length dot →
    (is.map cost).sum ≤ 3 → Root dot (is.map stateSig)

theorem closure_all_lengths (closure : ClosureSpec)
    (is : List (Fin 15)) (h : Nat) (dot : Bool)
    (term : Terminal is.length dot) (len : 2 ≤ h)
    (budget : (is.map cost).sum + (if h = 2 then 1 else 0) ≤ 3) :
    ∃ i, cost i = (is.map cost).sum + (if h = 2 then 1 else 0) ∧
      Below (stateSig i) (HelixSig h dot (is.map stateSig)) := by
  by_cases short : h = 2
  · exact closure is h dot term len (by omega) budget
  · let r := 3 + (h-3) % 8
    have long : 3 ≤ h := by omega
    have rep : 3 ≤ r ∧ r ≤ 10 := by dsimp [r]; omega
    have same : (if r = 2 then 1 else 0 : Nat) = (if h = 2 then 1 else 0) := by
      simp [show r ≠ 2 by omega, short]
    obtain ⟨i, eqCost, sub⟩ := closure is r dot term (by omega) rep.2 (by rwa [same])
    exact ⟨i, same ▸ eqCost, fun u c hs =>
      representative_below h long dot _ u c (sub u c hs)⟩

private def HelixBound (k : Nat) (t : PairTree) : Prop :=
  ∃ i, cost i = k ∧ Below (stateSig i) (exactSig t)

private def ForestBound (k : Nat) (ts : List PairTree) : Prop :=
  ∃ is : List (Fin 15), (is.map cost).sum = k ∧
    Aligned Below (is.map stateSig) (ts.map exactSig)

private theorem aligned_length {α β : Type} {r : α → β → Prop} {as bs}
    (align : Aligned r as bs) : as.length = bs.length := by
  induction align with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem bound_branch (closure : ClosureSpec) {h : Nat} {e : Bool}
    {ts : List PairTree} {k : Nat} (len : 2 ≤ h) (term : Terminal ts.length e)
    (_kids : LegalForest k ts) (ih : k ≤ 3 → ForestBound k ts)
    (budget : k + (if h = 2 then 1 else 0) ≤ 3) :
    HelixBound (k + (if h = 2 then 1 else 0)) (stackPairs (h-1) (.pair e ts)) := by
  obtain ⟨is, costEq, subs⟩ := ih (by omega)
  have sameLength : is.length = ts.length := by simpa using aligned_length subs
  obtain ⟨i, rowCost, good⟩ := closure_all_lengths closure is h e
    (sameLength.symm ▸ term) len (by rwa [costEq])
  refine ⟨i, by rwa [costEq] at rowCost, fun u c hs => ?_⟩
  exact helix_sound h e ts u c (helix_mono subs h e u c (good u c hs))

private theorem bound_nil : 0 ≤ 3 → ForestBound 0 [] :=
  fun _ => ⟨[], rfl, .nil⟩

private theorem bound_cons {k j t ts} (_head : LegalHelix k t) (_tail : LegalForest j ts)
    (ih₁ : k ≤ 3 → HelixBound k t) (ih₂ : j ≤ 3 → ForestBound j ts)
    (budget : k+j ≤ 3) : ForestBound (k+j) (t :: ts) := by
  obtain ⟨i, costI, head⟩ := ih₁ (by omega)
  obtain ⟨is, costIs, tail⟩ := ih₂ (by omega)
  exact ⟨i :: is, by simp [costI, costIs], .cons head tail⟩

/-- Structural induction on the derivation recursively visits whole child helices.
The child short count may equal its parent's count. -/
theorem helix_lower_bound (closure : ClosureSpec) {k t} (h : LegalHelix k t) (hk : k ≤ 3) :
    ∃ i, cost i = k ∧ Below (stateSig i) (exactSig t) :=
  LegalHelix.rec
    (motive_1 := fun k t _ => k ≤ 3 → HelixBound k t)
    (motive_2 := fun k ts _ => k ≤ 3 → ForestBound k ts)
    (bound_branch closure) bound_nil bound_cons h hk

/-- Includes both choices of root dot flag with an empty forest. -/
theorem grammar_coloring (closure : ClosureSpec) (accept : RootSpec)
    {k : Nat} {ts : List PairTree} {e : Bool}
    (h : LegalForest k ts) (shape : RootLegal ts.length e) (hk : k ≤ 3) :
    RootColoring e ts := by
  have result : ForestBound k ts := LegalForest.rec
    (motive_1 := fun k t _ => k ≤ 3 → HelixBound k t)
    (motive_2 := fun k ts _ => k ≤ 3 → ForestBound k ts)
    (bound_branch closure) bound_nil bound_cons h hk
  obtain ⟨is, costEq, subs⟩ := result
  have sameLength : is.length = ts.length := by simpa using aligned_length subs
  exact root_sound (root_mono subs (accept is e (sameLength.symm ▸ shape) (by omega)))

end RNA.Mod8
