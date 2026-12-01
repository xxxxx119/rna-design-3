import RNA.AtMostThree.Concrete
import RNA.AtMostThree.NegativeTrees

-- Generated from the fixed dot-bracket input.
namespace RNA.Mod8.Concrete.Case15
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def a0 : Arc 15 := ⟨1, 3, by decide⟩
def a1 : Arc 15 := ⟨0, 4, by decide⟩
def a2 : Arc 15 := ⟨6, 8, by decide⟩
def a3 : Arc 15 := ⟨5, 9, by decide⟩
def a4 : Arc 15 := ⟨11, 13, by decide⟩
def a5 : Arc 15 := ⟨10, 14, by decide⟩

def arcs : List (Arc 15) := [a0, a1, a2, a3, a4, a5]
theorem decoded : case15DBN.length = 15 ∧ decode case15DBN =
    some (arcs.map fun a => (a.left.val, a.right.val)) := by decide +kernel
def target : SecondaryStructure 15 := targetOfList arcs (by decide +kernel)
theorem pair_count : pairCount target = 6 := by decide +kernel
theorem short_count : shortHelixCount target = 3 := (countAt target 2).trans (by decide +kernel)
theorem no_one : (headsAt target 1).card = 0 := by decide +kernel
def p0 : PairedNode target := ⟨a0, List.mem_toFinset.mpr (List.get_mem arcs ⟨0, by decide⟩)⟩
def p1 : PairedNode target := ⟨a1, List.mem_toFinset.mpr (List.get_mem arcs ⟨1, by decide⟩)⟩
def p2 : PairedNode target := ⟨a2, List.mem_toFinset.mpr (List.get_mem arcs ⟨2, by decide⟩)⟩
def p3 : PairedNode target := ⟨a3, List.mem_toFinset.mpr (List.get_mem arcs ⟨3, by decide⟩)⟩
def p4 : PairedNode target := ⟨a4, List.mem_toFinset.mpr (List.get_mem arcs ⟨4, by decide⟩)⟩
def p5 : PairedNode target := ⟨a5, List.mem_toFinset.mpr (List.get_mem arcs ⟨5, by decide⟩)⟩

end RNA.Mod8.Concrete.Case15
