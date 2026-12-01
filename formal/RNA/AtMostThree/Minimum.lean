import RNA.AtMostThree.Designability
import RNA.AtMostThree.NegativeCases
import RNA.AtMostThree.NegativeBridge
import RNA.AtMostThree.ConcreteTree15
import RNA.AtMostThree.ConcreteTree162
import RNA.AtMostThree.ConcreteTree137

namespace RNA

/-- Universal proper separated colorability for the exact C3 class. -/
def UniversalModuloSeparated (m : Nat) : Prop :=
  ∀ {n : Nat} (T : SecondaryStructure n), InTargetClassKLeThree T →
    ∃ χ : Coloring T, ProperColoring χ ∧ ModuloSeparated m χ

open Mod8 Mod8.Concrete NegativeDP

private theorem obstruct {m n : Nat} (hm : 0 < m) (T : SecondaryStructure n)
    (h : InTargetClassKLeThree T) {e ts}
    (dot : decide (HasUnpairedChild T none) = e) (forest : rootTrees T = ts)
    (reject : ∀ U : Nat, U < 2^m → ¬ RootOK m U e ts) :
    ¬ UniversalModuloSeparated m := by
  intro all
  obtain ⟨χ, proper, sep⟩ := all T h
  obtain ⟨u, ok⟩ := rootOK_of_coloring hm χ proper sep
  rw [dot, forest] at ok
  exact reject u.val u.isLt ok

theorem minimumUniversalModulusEight :
    UniversalModuloSeparated 8 ∧
      ∀ m : Nat, 1 ≤ m → m < 8 → ¬ UniversalModuloSeparated m := by
  refine ⟨@atMostThreeShortHelices_modEightSeparated, ?_⟩
  intro m lo hi
  have cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact obstruct lo _ Case15.member Case15.root_dots Case15.forest rejectMod1
  · exact obstruct lo _ Case162.member Case162.root_dots Case162.forest rejectMod2
  · exact obstruct lo _ Case162.member Case162.root_dots Case162.forest rejectMod3
  · exact obstruct lo _ Case162.member Case162.root_dots Case162.forest rejectMod4
  · exact obstruct lo _ Case162.member Case162.root_dots Case162.forest rejectMod5
  · exact obstruct lo _ Case162.member Case162.root_dots Case162.forest rejectMod6
  · exact obstruct lo _ Case137.member Case137.root_dots Case137.forest rejectMod7

private theorem count_short_and_long {n : Nat} (T : SecondaryStructure n)
    (h : InTargetClassKLeThree T) :
    shortHelixCount T + ((maximalHelices T).filter (fun H => 3 ≤ H.length)).card =
      (maximalHelices T).card := by
  have split := (maximalHelices T).card_filter_add_card_filter_not
    (fun H => H.length = 2)
  have sides : (maximalHelices T).filter (fun H => ¬ H.length = 2) =
      (maximalHelices T).filter (fun H => 3 ≤ H.length) := by
    ext H
    simp only [Finset.mem_filter, mem_maximalHelices, true_and]
    exact ⟨h.2.2.1 H, fun hl eq => by omega⟩
  rw [sides] at split
  exact split

/-- On the 137-position decoded matching, the other 17 maximal helices are long. -/
theorem case137_long_count :
    ((maximalHelices Case137.target).filter (fun H => 3 ≤ H.length)).card = 17 := by
  have split := count_short_and_long _ Case137.member
  rw [Case137.short_count, Case137.helix_count] at split
  omega

end RNA
