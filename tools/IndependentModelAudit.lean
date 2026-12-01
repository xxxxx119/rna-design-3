import RNA.AtMostThree.Minimum

open RNA

set_option autoImplicit false

namespace RNAIndependentAudit

-- Check the scientific hypotheses after unfolding the supplied class.
theorem exact_target_class {n : Nat} (T : SecondaryStructure n) :
    InTargetClassKLeThree T ↔
      (shortHelixCount T ≤ 3 ∧
        (∀ H : MaximalHelix T, H.length ≠ 1) ∧
        (∀ H : MaximalHelix T, H.length ≠ 2 → 3 ≤ H.length) ∧
        ¬ HasM5 T ∧ ¬ HasM3Dot T) := Iff.rfl

-- Check that every compatible noncrossing matching remains a competitor.
theorem exact_unique_design {n : Nat} (w : Sequence n) (T : SecondaryStructure n) :
    UniqueDesigns w T ↔
      (StructureCompatible w T ∧
        ∀ S : SecondaryStructure n,
          StructureCompatible w S → S ≠ T → pairCount S < pairCount T) := Iff.rfl

-- Check the separation definition against the original integer level functions.
theorem exact_modulo_separation {n : Nat} {T : SecondaryStructure n}
    (m : Nat) (χ : Coloring T) :
    ModuloSeparated m χ ↔
      (∀ g : PairedNode T, χ g = Color.grey → ∀ u : UnpairedPosition T,
        pairedLevel χ g % (m : Int) ≠ unpairedLevel χ u % (m : Int)) := Iff.rfl

theorem exact_universal_predicate (m : Nat) :
    UniversalModuloSeparated m ↔
      (∀ {n : Nat} (T : SecondaryStructure n), InTargetClassKLeThree T →
        ∃ χ : Coloring T, ProperColoring χ ∧ ModuloSeparated m χ) := Iff.rfl

-- These statements have no additional certificate or bridge assumptions.
theorem checked_A1 : ∀ {n : Nat} (T : SecondaryStructure n),
    InTargetClassKLeThree T →
      ∃ χ : Coloring T, ProperColoring χ ∧ ModuloSeparated 8 χ :=
  @RNA.atMostThreeShortHelices_modEightSeparated

theorem checked_A2 : ∀ {n : Nat} (T : SecondaryStructure n),
    InTargetClassKLeThree T →
      ∃ w : Sequence n,
        StructureCompatible w T ∧
          ∀ S : SecondaryStructure n,
            StructureCompatible w S → S ≠ T → pairCount S < pairCount T :=
  @RNA.atMostThreeShortHelixDesignability

theorem checked_B :
    (∀ {n : Nat} (T : SecondaryStructure n), InTargetClassKLeThree T →
      ∃ χ : Coloring T, ProperColoring χ ∧ ModuloSeparated 8 χ) ∧
    (∀ m : Nat, 1 ≤ m → m < 8 →
      ¬ (∀ {n : Nat} (T : SecondaryStructure n), InTargetClassKLeThree T →
        ∃ χ : Coloring T, ProperColoring χ ∧ ModuloSeparated m χ)) :=
  RNA.minimumUniversalModulusEight

#check @checked_A1
#check @checked_A2
#check checked_B
#print axioms checked_A1
#print axioms checked_A2
#print axioms checked_B
#print axioms exact_target_class
#print axioms exact_unique_design
#print axioms exact_modulo_separation
#print axioms exact_universal_predicate

end RNAIndependentAudit
