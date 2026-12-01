import RNA.AtMostThree.FiniteLookup

namespace RNA.Mod8

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem finiteClosure : ClosureSpec :=
  closure_of_coverage (lookup := termLookup) (by decide +kernel)

theorem finiteRoots : RootSpec :=
  root_of_coverage (lookup := rootLookup) (by decide +kernel)

end RNA.Mod8
