import RNA.AtMostThree.FiniteData
import Lean.Elab.Tactic.Omega

/-! A pair tree records the order of its paired children. The Boolean at a
loop records the presence of positions attached directly to it. All such
positions share the same level, wherever they occur between the children. -/
namespace RNA.Mod8

def inverse (c : Col) : Col := if c = 0 then 1 else if c = 1 then 0 else 2
def delta (c : Col) : Fin 8 := if c = 0 then 1 else if c = 1 then 7 else 0

def capacity (cs : List Col) : Prop :=
  cs.count 0 ≤ 1 ∧ cs.count 1 ≤ 1 ∧ cs.count 2 ≤ 2

inductive Aligned {α β : Type} (r : α → β → Prop) : List α → List β → Prop where
  | nil : Aligned r [] []
  | cons {a b as bs} : r a b → Aligned r as bs → Aligned r (a :: as) (b :: bs)

def Node (dot : Bool) (ss : List Sig) : Sig := fun u c =>
  (c = 2 → (mask u).testBit 0 = false) ∧
  (dot = true → (mask u).testBit (delta c).val = true) ∧
  ∃ cs, Aligned (fun s k => s (childPalette u c) k) ss cs ∧ capacity (inverse c :: cs)

def Root (dot : Bool) (ss : List Sig) : Prop :=
  ∃ u cs, (dot = true → (mask u).testBit 0 = true) ∧
    Aligned (fun s c => s u c) ss cs ∧ capacity cs

def Stacks : Nat → Sig → Sig
  | 0, s => s
  | n+1, s => Node false [Stacks n s]

def HelixSig (h : Nat) (dot : Bool) (ss : List Sig) : Sig :=
  Stacks (h-1) (Node dot ss)

def Terminal (d : Nat) (e : Bool) : Prop :=
  d = 0 ∨ d = 1 ∧ e = true ∨ (d = 2 ∨ d = 3) ∧ e = false

def RootLegal (d : Nat) (e : Bool) : Prop := d ≤ 4 ∧ (e = true → d ≤ 2)

inductive PairTree where
  | pair (dot : Bool) (children : List PairTree)

def stackPairs : Nat → PairTree → PairTree
  | 0, t => t
  | n+1, t => .pair false [stackPairs n t]

mutual
  inductive Realizes : PairTree → Pal → Col → Prop where
    | pair {dot ts u c cs}
        (gray : c = 2 → (mask u).testBit 0 = false)
        (dots : dot = true → (mask u).testBit (delta c).val = true)
        (kids : RealizesForest (childPalette u c) ts cs)
        (proper : capacity (inverse c :: cs)) : Realizes (.pair dot ts) u c

  inductive RealizesForest : Pal → List PairTree → List Col → Prop where
    | nil {u} : RealizesForest u [] []
    | cons {u t ts c cs} (head : Realizes t u c) (tail : RealizesForest u ts cs) :
        RealizesForest u (t :: ts) (c :: cs)
end

def RootColoring (dot : Bool) (ts : List PairTree) : Prop :=
  ∃ u cs, (dot = true → (mask u).testBit 0 = true) ∧ RealizesForest u ts cs ∧ capacity cs

mutual
  inductive LegalHelix : Nat → PairTree → Prop where
    | branch {h : Nat} {e : Bool} {ts : List PairTree} {k : Nat}
        (len : 2 ≤ h) (term : Terminal ts.length e) (kids : LegalForest k ts) :
        LegalHelix (k + (if h = 2 then 1 else 0)) (stackPairs (h-1) (.pair e ts))

  inductive LegalForest : Nat → List PairTree → Prop where
    | nil : LegalForest 0 []
    | cons {k j t ts} (head : LegalHelix k t) (tail : LegalForest j ts) :
        LegalForest (k+j) (t :: ts)
end

def Below (s t : Sig) : Prop := ∀ u c, s u c → t u c

private theorem aligned_lift {α β γ : Type}
    {r : α → β → Prop} {p : α → γ → Prop} {q : β → γ → Prop}
    (lift : ∀ {a b c}, r a b → p a c → q b c) {as bs cs}
    (rel : Aligned r as bs) (choices : Aligned p as cs) : Aligned q bs cs := by
  induction rel generalizing cs with
  | nil => cases choices; exact .nil
  | cons hab _ ih =>
    cases choices with
    | cons hac tail => exact .cons (lift hab hac) (ih tail)

theorem node_mono {ss ts : List Sig} (inc : Aligned Below ss ts) (e : Bool) :
    Below (Node e ss) (Node e ts) := by
  rintro u c ⟨gray, dots, cs, choices, capacities⟩
  exact ⟨gray, dots, cs, aligned_lift (fun h hx => h _ _ hx) inc choices, capacities⟩

theorem root_mono {ss ts : List Sig} (inc : Aligned Below ss ts) {e : Bool} :
    Root e ss → Root e ts := by
  rintro ⟨u, cs, dots, choices, capacities⟩
  exact ⟨u, cs, dots, aligned_lift (fun h hx => h _ _ hx) inc choices, capacities⟩

theorem stacks_mono {s t : Sig} (inc : Below s t) (n : Nat) :
    Below (Stacks n s) (Stacks n t) := by
  induction n with
  | zero => exact inc
  | succ n ih => exact node_mono (.cons ih .nil) false

theorem helix_mono {ss ts : List Sig} (inc : Aligned Below ss ts) (h : Nat) (e : Bool) :
    Below (HelixSig h e ss) (HelixSig h e ts) :=
  stacks_mono (node_mono inc e) (h-1)

private def paletteAfter : Nat → Pal → Col → Pal
  | 0, u, _ => u
  | n+1, u, c => paletteAfter n (childPalette u c) c

set_option maxRecDepth 8192 in
private theorem eight_steps : ∀ u c, paletteAfter 8 u c = u := by decide

private theorem gray_stays : ∀ u, childPalette u 2 = u := by decide

private theorem same_capacity : ∀ c, capacity [inverse c, c] := by
  unfold capacity inverse
  decide

private theorem stack_same {s : Sig} (n : Nat) {u : Pal} {c : Col}
    (gray : c = 2 → (mask u).testBit 0 = false) :
    s (paletteAfter n u c) c → Stacks n s u c := by
  induction n generalizing u with
  | zero => exact id
  | succ n ih =>
    intro hs
    refine ⟨gray, by simp, [c], .cons (ih ?_ hs) .nil, same_capacity c⟩
    intro hc
    subst c
    simpa [gray_stays] using gray rfl

private theorem stacks_add (n k : Nat) (s : Sig) :
    Stacks (n+k) s = Stacks k (Stacks n s) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun t => Node false [t]) ih

private theorem stacks_gray (n : Nat) (e : Bool) (ss : List Sig) {u : Pal} {c : Col}
    (hs : Stacks n (Node e ss) u c) : c = 2 → (mask u).testBit 0 = false := by
  cases n <;> exact hs.1

/-- Eight equal-colored heads preserve each previous witness. -/
theorem helix_pad (h : Nat) (pos : 1 ≤ h) (e : Bool) (ss : List Sig) :
    Below (HelixSig h e ss) (HelixSig (h+8) e ss) := by
  intro u c hs
  unfold HelixSig
  rw [show h+8-1 = (h-1)+8 by omega, stacks_add]
  apply stack_same 8 (stacks_gray _ _ _ hs)
  simpa only [eight_steps, HelixSig] using hs

theorem helix_pad_many (h j : Nat) (pos : 1 ≤ h) (e : Bool) (ss : List Sig) :
    Below (HelixSig h e ss) (HelixSig (h+8*j) e ss) := by
  induction j with
  | zero => exact fun _ _ a => a
  | succ j ih =>
    intro u c hs
    have next := helix_pad (h+8*j) (by omega) e ss u c (ih u c hs)
    simpa only [Nat.mul_succ, Nat.add_assoc] using next

/-- All lengths at least three are reached from a representative in [3,10]. -/
theorem representative_below (h : Nat) (long : 3 ≤ h) (e : Bool) (ss : List Sig) :
    Below (HelixSig (3+(h-3)%8) e ss) (HelixSig h e ss) := by
  have pad := helix_pad_many (3+(h-3)%8) ((h-3)/8) (by omega) e ss
  rwa [show 3+(h-3)%8+8*((h-3)/8) = h by omega] at pad

def exactSig (t : PairTree) : Sig := Realizes t

private theorem realizes_forest {u : Pal} {ts : List PairTree} {cs : List Col}
    (choices : Aligned (fun s c => s u c) (ts.map exactSig) cs) :
    RealizesForest u ts cs := by
  induction ts generalizing cs with
  | nil => cases choices; exact .nil
  | cons t ts ih =>
    cases choices with
    | cons head tail => exact .cons head (ih tail)

theorem node_sound (e : Bool) (ts : List PairTree) :
    Below (Node e (ts.map exactSig)) (exactSig (.pair e ts)) := by
  rintro u c ⟨gray, dots, cs, choices, cap⟩
  exact .pair gray dots (realizes_forest choices) cap

theorem root_sound {e : Bool} {ts : List PairTree} :
    Root e (ts.map exactSig) → RootColoring e ts := by
  rintro ⟨u, cs, dots, choices, cap⟩
  exact ⟨u, cs, dots, realizes_forest choices, cap⟩

theorem stacks_sound {s : Sig} {t : PairTree} (below : Below s (exactSig t)) (n : Nat) :
    Below (Stacks n s) (exactSig (stackPairs n t)) := by
  induction n with
  | zero => exact below
  | succ n ih =>
    intro u c hs
    apply node_sound false [stackPairs n t] u c
    exact node_mono (.cons ih .nil) false u c hs

theorem helix_sound (h : Nat) (e : Bool) (ts : List PairTree) :
    Below (HelixSig h e (ts.map exactSig)) (exactSig (stackPairs (h-1) (.pair e ts))) :=
  stacks_sound (node_sound e ts) (h-1)

end RNA.Mod8
