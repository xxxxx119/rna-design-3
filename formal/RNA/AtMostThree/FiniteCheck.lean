import RNA.AtMostThree.Grammar

namespace RNA.Mod8

/-- Check a supplied child head assignment against the same palette in every slot. -/
def compatible (u : Pal) : List Bits → List Col → Bool
  | [], [] => true
  | x :: xs, c :: cs => x.holds u c && compatible u xs cs
  | _, _ => false

theorem compatible_sound {u : Pal} {xs : List Bits} {cs : List Col}
    (h : compatible u xs cs = true) :
    Aligned (fun s c => s u c) (xs.map Bits.denote) cs := by
  induction xs generalizing cs with
  | nil => cases cs with
    | nil => exact .nil
    | cons => contradiction
  | cons x xs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp only [compatible, Bool.and_eq_true] at h
      exact .cons h.1 (ih h.2)

def fits (cs : List Col) : Bool :=
  decide (cs.count 0 ≤ 1 ∧ cs.count 1 ≤ 1 ∧ cs.count 2 ≤ 2)

def checkRootWitness (is : List (Fin 15)) (dot : Bool) (u : Pal) (cs : List Col) : Bool :=
  (!dot || (mask u).testBit 0) && compatible u (is.map stateBits) cs && fits cs

theorem rootWitness {is : List (Fin 15)} {dot : Bool} {u : Pal} {cs : List Col}
    (ok : checkRootWitness is dot u cs = true) : Root dot (is.map stateSig) := by
  simp only [checkRootWitness, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    fits, decide_eq_true_eq] at ok
  refine ⟨u, cs, ?_, ?_, ok.2⟩
  · intro hd
    rcases ok.1.1 with h | h
    · simp [hd] at h
    · exact h
  · have h := compatible_sound ok.1.2
    rw [List.map_map] at h
    exact h

def headChoices : Nat → List (List Col)
  | 0 => [[]]
  | n + 1 => (List.finRange 3).flatMap fun c => (headChoices n).map (c :: ·)

def checkCell (xs : List Bits) (dot : Bool) (u : Pal) (c : Col) : Bool :=
  (c != 2 || !(mask u).testBit 0) &&
  (!dot || (mask u).testBit (delta c).val) &&
  (headChoices xs.length).any fun cs =>
     fits (inverse c :: cs) && compatible (childPalette u c) xs cs

theorem checkCell_sound {xs : List Bits} {e : Bool} {u : Pal} {c : Col}
    (ok : checkCell xs e u c = true) : Node e (xs.map Bits.denote) u c := by
  simp only [checkCell, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, bne_iff_ne, fits, decide_eq_true_eq] at ok
  obtain ⟨⟨hgray, hdot⟩, cs, _, hcap, hcomp⟩ := ok
  refine ⟨fun h => hgray.resolve_left (by simpa [h]), fun h => hdot.resolve_left (by simp [h]),
    cs, compatible_sound hcomp, hcap⟩

def checkNode (out : Bits) (dot : Bool) (xs : List Bits) : Bool :=
  (List.finRange 22).all fun u => (List.finRange 3).all fun c =>
    !out.holds u c || checkCell xs dot u c

theorem checkedNode {out : Bits} {dot : Bool} {xs : List Bits}
    (ok : checkNode out dot xs = true) : Below out.denote (Node dot (xs.map Bits.denote)) := by
  intro u c hu
  simp only [checkNode, List.all_eq_true, List.mem_finRange, forall_const] at ok
  have hc := ok u c
  simp only [Bits.denote] at hu
  simp only [hu, Bool.not_true, Bool.false_or] at hc
  exact checkCell_sound hc

def fitsBelow (a b : Bits) : Bool :=
  a.black &&& b.black == a.black && a.white &&& b.white == a.white &&
  a.gray &&& b.gray == a.gray

private theorem testBit_of_and {x y : Nat} (h : x &&& y = x) (i : Nat)
    (hx : x.testBit i = true) : y.testBit i = true := by
  have eq := congrArg (fun n : Nat => n.testBit i) h
  simpa [Nat.testBit_and, hx] using eq

theorem fitsBelow_sound {a b : Bits} (ok : fitsBelow a b = true) : Below a.denote b.denote := by
  intro u c hu
  simp only [fitsBelow, Bool.and_eq_true, beq_iff_eq] at ok
  simp only [Bits.denote, Bits.holds, Bits.column] at *
  split at hu <;> rename_i hc
  · simpa [hc] using testBit_of_and ok.1.1 u.val hu
  · split at hu <;> rename_i hc'
    · simpa [hc, hc'] using testBit_of_and ok.1.2 u.val hu
    · simpa [hc, hc'] using testBit_of_and ok.2 u.val hu

theorem helixFirst {out : Bits} {ids : List (Fin 15)} {e : Bool}
    (ok : Below out.denote (Node e ((ids.map stateBits).map Bits.denote))) :
    Below out.denote (HelixSig 1 e (ids.map stateSig)) := by
  rw [List.map_map] at ok
  exact ok

theorem helixNext {x y : Bits} {h : Nat} {e : Bool} {ids : List (Fin 15)}
    (hp : 0 < h) (prev : Below x.denote (HelixSig h e (ids.map stateSig)))
    (step : Below y.denote (Node false [x.denote])) :
    Below y.denote (HelixSig (h+1) e (ids.map stateSig)) := by
  have grow := node_mono (.cons prev .nil) false
  intro u c hy
  have a := grow u c (step u c hy)
  simpa only [HelixSig, show h+1-1 = (h-1)+1 by omega, Stacks] using a

theorem stateBelowHelix {i : Fin 15} {x : Bits} {h : Nat} {e : Bool} {ids : List (Fin 15)}
    (path : Below x.denote (HelixSig h e (ids.map stateSig)))
    (sub : fitsBelow (stateBits i) x = true) : Below (stateSig i) (HelixSig h e (ids.map stateSig)) :=
  fun u c hi => path u c (fitsBelow_sound sub u c hi)

end RNA.Mod8
