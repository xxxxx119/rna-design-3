import RNA.AtMostThree.NegativeDPSemantics
import RNA.AtMostThree.FiniteCheck

namespace RNA.NegativeDP
open RNA.Mod8

/-- For entry residue z and head color c the bit at U in column 3z+c
is an upper bound on feasibility of the global palette U. -/
abbrev Table := Array Nat

def column (tab : Table) (z : Nat) (c : Col) : Nat := tab[3*z+c.val]?.getD 0

def Upper (m : Nat) (t : PairTree) (tab : Table) : Prop :=
  ∀ U, U < 2^m → ∀ z, z < m → ∀ c, PairOK m U z t c → (column tab z c).testBit U = true

inductive UpperForest (m : Nat) : List PairTree → List Table → Prop where
  | nil : UpperForest m [] []
  | cons {t ts tab tabs} (head : Upper m t tab) (tail : UpperForest m ts tabs) :
      UpperForest m (t :: ts) (tab :: tabs)

private def allMasks (m : Nat) : Nat := 2^(2^m)-1

private theorem allMasks_bit {m U} (hu : U < 2^m) : (allMasks m).testBit U = true := by
  simp [allMasks, Nat.testBit_two_pow_sub_one, hu]

/-- Bit U records whether residue r in palette U has the requested value. -/
private def selectMasks (r : Nat) (b : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if n.testBit r = b then selectMasks r b n ||| (1 <<< n) else selectMasks r b n

private theorem selectMasks_bit {n r U : Nat} {b : Bool} (hu : U < n) (hit : U.testBit r = b) :
    (selectMasks r b n).testBit U = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : U = n
    · subst U
      simp [selectMasks, hit, Nat.testBit_shiftLeft]
    · have prev := ih (by omega)
      simp only [selectMasks]
      split <;> simp [prev]

private def allowed (m z : Nat) (dot gray : Bool) : Nat :=
  (if dot then selectMasks z true (2^m) else allMasks m) &&&
  (if gray then selectMasks z false (2^m) else allMasks m)

private theorem allowed_bit {m z U : Nat} {dot gray : Bool} (hu : U < 2^m)
    (hdot : dot = true → U.testBit z = true) (hgray : gray = true → U.testBit z = false) :
    (allowed m z dot gray).testBit U = true := by
  rw [allowed, Nat.testBit_and, Bool.and_eq_true]
  constructor
  · cases dot with
    | false => exact allMasks_bit hu
    | true => exact selectMasks_bit hu (hdot rfl)
  · cases gray with
    | false => exact allMasks_bit hu
    | true => exact selectMasks_bit hu (hgray rfl)

private def joint (m z : Nat) : List Table → List Col → Nat
  | [], [] => allMasks m
  | tab::tabs, c::cs => column tab z c &&& joint m z tabs cs
  | _, _ => 0

private theorem joint_bit {m U z ts tabs cs} (hu : U < 2^m) (hz : z < m)
    (upper : UpperForest m ts tabs) (colors : ForestOK m U z ts cs) :
    (joint m z tabs cs).testBit U = true := by
  induction upper generalizing cs with
  | nil => cases colors; exact allMasks_bit hu
  | cons hd _ ih =>
    cases colors with
    | cons c cs =>
      rw [joint, Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hd _ hu _ hz _ c, ih cs⟩

private theorem same_length {m U z ts cs tabs} (upper : UpperForest m ts tabs)
    (colors : ForestOK m U z ts cs) : tabs.length = cs.length := by
  induction upper generalizing cs with
  | nil => cases colors; rfl
  | cons hd _ ih => cases colors with | cons _ cs => simp [ih cs]

private theorem all_choices (cs : List Col) : cs ∈ headChoices cs.length := by
  induction cs with
  | nil => simp [headChoices]
  | cons c cs ih =>
    exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, List.mem_map.mpr ⟨cs, ih, rfl⟩⟩

def checkNode (m : Nat) (e : Bool) (tabs : List Table) (out : Table) : Bool :=
  (List.range m).all fun z => (List.finRange 3).all fun c =>
    let w := advance m z c
    (headChoices tabs.length).all fun cs =>
      if fits (inverse c :: cs) then
        let possible := allowed m w e (c == 2) &&& joint m w tabs cs
        (possible &&& column out z c) == possible
      else true

theorem checked_pair {m e ts tabs out} (pos : 0 < m) (kids : UpperForest m ts tabs)
    (ok : checkNode m e tabs out = true) : Upper m (.pair e ts) out := by
  intro U hu z hz c good
  cases good with
  | @pair _ _ _ _ cs gray dots forest cap =>
    have atZ := List.all_eq_true.mp ok z (List.mem_range.mpr hz)
    have atC := List.all_eq_true.mp atZ c (List.mem_finRange c)
    have row := List.all_eq_true.mp atC cs (same_length kids forest ▸ all_choices cs)
    have fits' : fits (inverse c :: cs) = true := decide_eq_true cap
    simp only [fits', ↓reduceIte, beq_iff_eq] at row
    have bits := congrArg (fun x : Nat => x.testBit U) row
    have a := allowed_bit hu dots (fun h => gray (beq_iff_eq.mp h))
    have j : (joint m (advance m z c) tabs cs).testBit U = true :=
      joint_bit hu (Nat.mod_lt _ pos) kids forest
    simpa only [Nat.testBit_and, a, j, Bool.true_and] using bits

def checkRoot (m : Nat) (e : Bool) (tabs : List Table) : Bool :=
  (headChoices tabs.length).all fun cs =>
    if fits cs then (allowed m 0 e false &&& joint m 0 tabs cs) == 0 else true

theorem checked_root {m e ts tabs} (pos : 0 < m) (kids : UpperForest m ts tabs)
    (ok : checkRoot m e tabs = true) : ∀ U, U < 2^m → ¬ RootOK m U e ts := by
  rintro U hu ⟨cs, dot, forest, cap⟩
  have row := List.all_eq_true.mp ok cs (same_length kids forest ▸ all_choices cs)
  have fits' : fits cs = true := decide_eq_true cap
  simp only [fits', ↓reduceIte, beq_iff_eq] at row
  have bits := congrArg (fun x : Nat => x.testBit U) row
  have a : (allowed m 0 e false).testBit U = true := allowed_bit hu dot (by simp)
  have j := joint_bit hu pos kids forest
  simp [Nat.testBit_and, a, j] at bits

end RNA.NegativeDP
