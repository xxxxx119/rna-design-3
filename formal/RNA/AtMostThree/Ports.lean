import RNA.AtMostThree.Grammar
import RNA.AtMostThree.TargetClass
import RNA.Milestone3Local

namespace RNA.Mod8

structure Routed {n : Nat} (T : SecondaryStructure n) where
  head : PairedNode T → Col
  pal : PairedOrRootNode T → Pal
  step : ∀ p, pal (some p) = childPalette (pal (parent T (.inl p))) (head p)
  gray : ∀ p, head p = 2 → (mask (pal (some p))).testBit 0 = false
  dots : ∀ q, HasUnpairedChild T q → (mask (pal q)).testBit 0 = true
  proper : ∀ q, capacity ((q.toList.map fun p => inverse (head p)) ++
    List.ofFn fun i => head (orderedPairedChild T q i))

theorem childPalette_zero : ∀ (u : Pal) (c : Col),
    (mask (childPalette u c)).testBit 0 = (mask u).testBit (delta c).val := by decide

theorem childPalette_gray : ∀ u : Pal, childPalette u 2 = u := by decide

end RNA.Mod8
