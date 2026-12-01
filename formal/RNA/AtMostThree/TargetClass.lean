module

public import RNA.AtMostTwoShort.TargetClass
public import RNA.Coloring

@[expose] public section
namespace RNA

def InTargetClassKLeThree {n : Nat} (T : SecondaryStructure n) : Prop :=
  shortHelixCount T ≤ 3 ∧
    (∀ H : MaximalHelix T, H.length ≠ 1) ∧
    (∀ H : MaximalHelix T, H.length ≠ 2 → 3 ≤ H.length) ∧
    ¬ HasM5 T ∧ ¬ HasM3Dot T

instance {n : Nat} (T : SecondaryStructure n) : Decidable (InTargetClassKLeThree T) := by
  unfold InTargetClassKLeThree
  infer_instance

theorem InTargetClassKLeThree.motifFree {n : Nat} {T : SecondaryStructure n}
    (h : InTargetClassKLeThree T) : MotifFree T := ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Grey and unpaired levels occupy disjoint residue classes. -/
def ModuloSeparated {n : Nat} {T : SecondaryStructure n} (m : Nat) (χ : Coloring T) : Prop :=
  ∀ g : PairedNode T, χ g = Color.grey → ∀ u : UnpairedPosition T,
    pairedLevel χ g % (m : Int) ≠ unpairedLevel χ u % (m : Int)

theorem ModuloSeparated.separated {n m : Nat} {T : SecondaryStructure n}
    {χ : Coloring T} (h : ModuloSeparated m χ) : Separated χ := by
  intro g hg u heq
  exact h g hg u (congrArg (fun z : Int => z % (m : Int)) heq)

end RNA
