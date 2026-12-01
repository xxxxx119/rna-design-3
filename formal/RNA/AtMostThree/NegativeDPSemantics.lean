import RNA.AtMostThree.Grammar

namespace RNA.NegativeDP
open RNA.Mod8

/-- Child levels use absolute residues and the allowed palette remains global. -/
def advance (m z : Nat) (c : Col) : Nat :=
  (z + (if c = 0 then 1 else if c = 1 then m-1 else 0)) % m

mutual
  inductive PairOK : Nat → Nat → Nat → PairTree → Col → Prop where
    | pair {m U z e ts c cs}
        (gray : c = 2 → U.testBit (advance m z c) = false)
        (dots : e = true → U.testBit (advance m z c) = true)
        (kids : ForestOK m U (advance m z c) ts cs)
        (proper : capacity (inverse c :: cs)) :
        PairOK m U z (.pair e ts) c

  inductive ForestOK : Nat → Nat → Nat → List PairTree → List Col → Prop where
    | nil {m U z} : ForestOK m U z [] []
    | cons {m U z t c ts cs} (head : PairOK m U z t c) (tail : ForestOK m U z ts cs) :
        ForestOK m U z (t :: ts) (c :: cs)
end

def RootOK (m U : Nat) (e : Bool) (ts : List PairTree) : Prop :=
  ∃ cs, (e = true → U.testBit 0 = true) ∧ ForestOK m U 0 ts cs ∧ capacity cs

end RNA.NegativeDP
