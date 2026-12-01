import RNA.AtMostThree.Finite
import RNA.AtMostThree.StructurePorts
import RNA.AtMostThree.ColorTransfer
import RNA.NoTie

namespace RNA

/-- Every target with at most three short maximal helices admits a proper
    coloring separating grey and unpaired levels modulo eight. -/
theorem atMostThreeShortHelices_modEightSeparated {n : Nat} (T : SecondaryStructure n)
    (h : InTargetClassKLeThree T) :
    ∃ χ : Coloring T, ProperColoring χ ∧ ModuloSeparated 8 χ := by
  have root := Mod8.grammar_coloring Mod8.finiteClosure Mod8.finiteRoots
    (Mod8.legal_rootTrees h) (Mod8.root_shape h) h.1
  obtain ⟨R⟩ := Mod8.routedOfRootColoring root
  exact ⟨R.coloring, R.properColoring, R.moduloSeparated⟩

/-- The competitors in UniqueDesigns are all compatible noncrossing
    structures on the same complete sequence. -/
theorem atMostThreeShortHelixDesignability {n : Nat} (T : SecondaryStructure n)
    (h : InTargetClassKLeThree T) : ∃ w : Sequence n, UniqueDesigns w T := by
  obtain ⟨χ, proper, sep⟩ := atMostThreeShortHelices_modEightSeparated T h
  exact ⟨sequenceOfProperColoring χ proper,
    uniqueDesigns_sequenceOfProperSeparatedColoring χ proper sep.separated⟩

end RNA
