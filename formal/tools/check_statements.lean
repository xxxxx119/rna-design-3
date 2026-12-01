import RNA.AtMostThree.Minimum

open RNA

/-- These annotations check the public quantifiers, original structure and sequence
    types, and the exact meaning of the universal predicate appearing in B. -/
example : ∀ {n : Nat} (T : SecondaryStructure n), InTargetClassKLeThree T →
    ∃ χ : Coloring T, ProperColoring χ ∧ ModuloSeparated 8 χ :=
  @atMostThreeShortHelices_modEightSeparated

example : ∀ {n : Nat} (T : SecondaryStructure n), InTargetClassKLeThree T →
    ∃ w : Sequence n, UniqueDesigns w T :=
  @atMostThreeShortHelixDesignability

example : (∀ {n : Nat} (T : SecondaryStructure n), InTargetClassKLeThree T →
    ∃ χ : Coloring T, ProperColoring χ ∧ ModuloSeparated 8 χ) ∧
    (∀ m : Nat, 1 ≤ m → m < 8 → ¬ (∀ {n : Nat} (T : SecondaryStructure n),
      InTargetClassKLeThree T → ∃ χ : Coloring T, ProperColoring χ ∧ ModuloSeparated m χ)) :=
  minimumUniversalModulusEight

#check @RNA.atMostThreeShortHelices_modEightSeparated
#check @RNA.atMostThreeShortHelixDesignability
#check RNA.minimumUniversalModulusEight
#print RNA.InTargetClassKLeThree
#print RNA.ModuloSeparated
#print RNA.UniversalModuloSeparated
#print axioms RNA.atMostThreeShortHelices_modEightSeparated
#print axioms RNA.atMostThreeShortHelixDesignability
#print axioms RNA.minimumUniversalModulusEight

open RNA.Mod8.Concrete in
#check Case15.decoded
open RNA.Mod8.Concrete in
#check Case162.decoded
open RNA.Mod8.Concrete in
#check Case137.decoded
open RNA.Mod8.Concrete in
#check Case137.pair_count
open RNA.Mod8.Concrete in
#check Case137.short_count
#check RNA.case137_long_count
