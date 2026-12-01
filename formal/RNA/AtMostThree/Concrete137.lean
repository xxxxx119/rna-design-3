import RNA.AtMostThree.Concrete
import RNA.AtMostThree.NegativeTrees

-- Generated from the fixed dot-bracket input.
namespace RNA.Mod8.Concrete.Case137
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def a0 : Arc 137 := ⟨1, 3, by decide⟩
def a1 : Arc 137 := ⟨0, 4, by decide⟩
def a2 : Arc 137 := ⟨10, 12, by decide⟩
def a3 : Arc 137 := ⟨9, 13, by decide⟩
def a4 : Arc 137 := ⟨8, 14, by decide⟩
def a5 : Arc 137 := ⟨6, 15, by decide⟩
def a6 : Arc 137 := ⟨5, 16, by decide⟩
def a7 : Arc 137 := ⟨22, 24, by decide⟩
def a8 : Arc 137 := ⟨21, 25, by decide⟩
def a9 : Arc 137 := ⟨20, 26, by decide⟩
def a10 : Arc 137 := ⟨18, 27, by decide⟩
def a11 : Arc 137 := ⟨17, 28, by decide⟩
def a12 : Arc 137 := ⟨41, 43, by decide⟩
def a13 : Arc 137 := ⟨40, 44, by decide⟩
def a14 : Arc 137 := ⟨39, 45, by decide⟩
def a15 : Arc 137 := ⟨48, 50, by decide⟩
def a16 : Arc 137 := ⟨47, 51, by decide⟩
def a17 : Arc 137 := ⟨46, 52, by decide⟩
def a18 : Arc 137 := ⟨55, 57, by decide⟩
def a19 : Arc 137 := ⟨54, 58, by decide⟩
def a20 : Arc 137 := ⟨53, 59, by decide⟩
def a21 : Arc 137 := ⟨38, 60, by decide⟩
def a22 : Arc 137 := ⟨37, 61, by decide⟩
def a23 : Arc 137 := ⟨36, 62, by decide⟩
def a24 : Arc 137 := ⟨34, 63, by decide⟩
def a25 : Arc 137 := ⟨33, 64, by decide⟩
def a26 : Arc 137 := ⟨32, 65, by decide⟩
def a27 : Arc 137 := ⟨80, 82, by decide⟩
def a28 : Arc 137 := ⟨79, 83, by decide⟩
def a29 : Arc 137 := ⟨78, 84, by decide⟩
def a30 : Arc 137 := ⟨77, 85, by decide⟩
def a31 : Arc 137 := ⟨75, 86, by decide⟩
def a32 : Arc 137 := ⟨74, 87, by decide⟩
def a33 : Arc 137 := ⟨73, 88, by decide⟩
def a34 : Arc 137 := ⟨96, 98, by decide⟩
def a35 : Arc 137 := ⟨95, 99, by decide⟩
def a36 : Arc 137 := ⟨94, 100, by decide⟩
def a37 : Arc 137 := ⟨93, 101, by decide⟩
def a38 : Arc 137 := ⟨91, 102, by decide⟩
def a39 : Arc 137 := ⟨90, 103, by decide⟩
def a40 : Arc 137 := ⟨89, 104, by decide⟩
def a41 : Arc 137 := ⟨112, 114, by decide⟩
def a42 : Arc 137 := ⟨111, 115, by decide⟩
def a43 : Arc 137 := ⟨110, 116, by decide⟩
def a44 : Arc 137 := ⟨109, 117, by decide⟩
def a45 : Arc 137 := ⟨107, 118, by decide⟩
def a46 : Arc 137 := ⟨106, 119, by decide⟩
def a47 : Arc 137 := ⟨105, 120, by decide⟩
def a48 : Arc 137 := ⟨72, 121, by decide⟩
def a49 : Arc 137 := ⟨71, 122, by decide⟩
def a50 : Arc 137 := ⟨70, 123, by decide⟩
def a51 : Arc 137 := ⟨68, 124, by decide⟩
def a52 : Arc 137 := ⟨67, 125, by decide⟩
def a53 : Arc 137 := ⟨66, 126, by decide⟩
def a54 : Arc 137 := ⟨129, 131, by decide⟩
def a55 : Arc 137 := ⟨128, 132, by decide⟩
def a56 : Arc 137 := ⟨127, 133, by decide⟩
def a57 : Arc 137 := ⟨31, 134, by decide⟩
def a58 : Arc 137 := ⟨30, 135, by decide⟩
def a59 : Arc 137 := ⟨29, 136, by decide⟩

def arcs : List (Arc 137) := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57, a58, a59]
theorem decoded : case137DBN.length = 137 ∧ decode case137DBN =
    some (arcs.map fun a => (a.left.val, a.right.val)) := by decide +kernel
def target : SecondaryStructure 137 := targetOfList arcs (by decide +kernel)
theorem pair_count : pairCount target = 60 := by decide +kernel
theorem short_count : shortHelixCount target = 3 := (countAt target 2).trans (by decide +kernel)
theorem no_one : (headsAt target 1).card = 0 := by decide +kernel
def p0 : PairedNode target := ⟨a0, List.mem_toFinset.mpr (List.get_mem arcs ⟨0, by decide⟩)⟩
def p1 : PairedNode target := ⟨a1, List.mem_toFinset.mpr (List.get_mem arcs ⟨1, by decide⟩)⟩
def p2 : PairedNode target := ⟨a2, List.mem_toFinset.mpr (List.get_mem arcs ⟨2, by decide⟩)⟩
def p3 : PairedNode target := ⟨a3, List.mem_toFinset.mpr (List.get_mem arcs ⟨3, by decide⟩)⟩
def p4 : PairedNode target := ⟨a4, List.mem_toFinset.mpr (List.get_mem arcs ⟨4, by decide⟩)⟩
def p5 : PairedNode target := ⟨a5, List.mem_toFinset.mpr (List.get_mem arcs ⟨5, by decide⟩)⟩
def p6 : PairedNode target := ⟨a6, List.mem_toFinset.mpr (List.get_mem arcs ⟨6, by decide⟩)⟩
def p7 : PairedNode target := ⟨a7, List.mem_toFinset.mpr (List.get_mem arcs ⟨7, by decide⟩)⟩
def p8 : PairedNode target := ⟨a8, List.mem_toFinset.mpr (List.get_mem arcs ⟨8, by decide⟩)⟩
def p9 : PairedNode target := ⟨a9, List.mem_toFinset.mpr (List.get_mem arcs ⟨9, by decide⟩)⟩
def p10 : PairedNode target := ⟨a10, List.mem_toFinset.mpr (List.get_mem arcs ⟨10, by decide⟩)⟩
def p11 : PairedNode target := ⟨a11, List.mem_toFinset.mpr (List.get_mem arcs ⟨11, by decide⟩)⟩
def p12 : PairedNode target := ⟨a12, List.mem_toFinset.mpr (List.get_mem arcs ⟨12, by decide⟩)⟩
def p13 : PairedNode target := ⟨a13, List.mem_toFinset.mpr (List.get_mem arcs ⟨13, by decide⟩)⟩
def p14 : PairedNode target := ⟨a14, List.mem_toFinset.mpr (List.get_mem arcs ⟨14, by decide⟩)⟩
def p15 : PairedNode target := ⟨a15, List.mem_toFinset.mpr (List.get_mem arcs ⟨15, by decide⟩)⟩
def p16 : PairedNode target := ⟨a16, List.mem_toFinset.mpr (List.get_mem arcs ⟨16, by decide⟩)⟩
def p17 : PairedNode target := ⟨a17, List.mem_toFinset.mpr (List.get_mem arcs ⟨17, by decide⟩)⟩
def p18 : PairedNode target := ⟨a18, List.mem_toFinset.mpr (List.get_mem arcs ⟨18, by decide⟩)⟩
def p19 : PairedNode target := ⟨a19, List.mem_toFinset.mpr (List.get_mem arcs ⟨19, by decide⟩)⟩
def p20 : PairedNode target := ⟨a20, List.mem_toFinset.mpr (List.get_mem arcs ⟨20, by decide⟩)⟩
def p21 : PairedNode target := ⟨a21, List.mem_toFinset.mpr (List.get_mem arcs ⟨21, by decide⟩)⟩
def p22 : PairedNode target := ⟨a22, List.mem_toFinset.mpr (List.get_mem arcs ⟨22, by decide⟩)⟩
def p23 : PairedNode target := ⟨a23, List.mem_toFinset.mpr (List.get_mem arcs ⟨23, by decide⟩)⟩
def p24 : PairedNode target := ⟨a24, List.mem_toFinset.mpr (List.get_mem arcs ⟨24, by decide⟩)⟩
def p25 : PairedNode target := ⟨a25, List.mem_toFinset.mpr (List.get_mem arcs ⟨25, by decide⟩)⟩
def p26 : PairedNode target := ⟨a26, List.mem_toFinset.mpr (List.get_mem arcs ⟨26, by decide⟩)⟩
def p27 : PairedNode target := ⟨a27, List.mem_toFinset.mpr (List.get_mem arcs ⟨27, by decide⟩)⟩
def p28 : PairedNode target := ⟨a28, List.mem_toFinset.mpr (List.get_mem arcs ⟨28, by decide⟩)⟩
def p29 : PairedNode target := ⟨a29, List.mem_toFinset.mpr (List.get_mem arcs ⟨29, by decide⟩)⟩
def p30 : PairedNode target := ⟨a30, List.mem_toFinset.mpr (List.get_mem arcs ⟨30, by decide⟩)⟩
def p31 : PairedNode target := ⟨a31, List.mem_toFinset.mpr (List.get_mem arcs ⟨31, by decide⟩)⟩
def p32 : PairedNode target := ⟨a32, List.mem_toFinset.mpr (List.get_mem arcs ⟨32, by decide⟩)⟩
def p33 : PairedNode target := ⟨a33, List.mem_toFinset.mpr (List.get_mem arcs ⟨33, by decide⟩)⟩
def p34 : PairedNode target := ⟨a34, List.mem_toFinset.mpr (List.get_mem arcs ⟨34, by decide⟩)⟩
def p35 : PairedNode target := ⟨a35, List.mem_toFinset.mpr (List.get_mem arcs ⟨35, by decide⟩)⟩
def p36 : PairedNode target := ⟨a36, List.mem_toFinset.mpr (List.get_mem arcs ⟨36, by decide⟩)⟩
def p37 : PairedNode target := ⟨a37, List.mem_toFinset.mpr (List.get_mem arcs ⟨37, by decide⟩)⟩
def p38 : PairedNode target := ⟨a38, List.mem_toFinset.mpr (List.get_mem arcs ⟨38, by decide⟩)⟩
def p39 : PairedNode target := ⟨a39, List.mem_toFinset.mpr (List.get_mem arcs ⟨39, by decide⟩)⟩
def p40 : PairedNode target := ⟨a40, List.mem_toFinset.mpr (List.get_mem arcs ⟨40, by decide⟩)⟩
def p41 : PairedNode target := ⟨a41, List.mem_toFinset.mpr (List.get_mem arcs ⟨41, by decide⟩)⟩
def p42 : PairedNode target := ⟨a42, List.mem_toFinset.mpr (List.get_mem arcs ⟨42, by decide⟩)⟩
def p43 : PairedNode target := ⟨a43, List.mem_toFinset.mpr (List.get_mem arcs ⟨43, by decide⟩)⟩
def p44 : PairedNode target := ⟨a44, List.mem_toFinset.mpr (List.get_mem arcs ⟨44, by decide⟩)⟩
def p45 : PairedNode target := ⟨a45, List.mem_toFinset.mpr (List.get_mem arcs ⟨45, by decide⟩)⟩
def p46 : PairedNode target := ⟨a46, List.mem_toFinset.mpr (List.get_mem arcs ⟨46, by decide⟩)⟩
def p47 : PairedNode target := ⟨a47, List.mem_toFinset.mpr (List.get_mem arcs ⟨47, by decide⟩)⟩
def p48 : PairedNode target := ⟨a48, List.mem_toFinset.mpr (List.get_mem arcs ⟨48, by decide⟩)⟩
def p49 : PairedNode target := ⟨a49, List.mem_toFinset.mpr (List.get_mem arcs ⟨49, by decide⟩)⟩
def p50 : PairedNode target := ⟨a50, List.mem_toFinset.mpr (List.get_mem arcs ⟨50, by decide⟩)⟩
def p51 : PairedNode target := ⟨a51, List.mem_toFinset.mpr (List.get_mem arcs ⟨51, by decide⟩)⟩
def p52 : PairedNode target := ⟨a52, List.mem_toFinset.mpr (List.get_mem arcs ⟨52, by decide⟩)⟩
def p53 : PairedNode target := ⟨a53, List.mem_toFinset.mpr (List.get_mem arcs ⟨53, by decide⟩)⟩
def p54 : PairedNode target := ⟨a54, List.mem_toFinset.mpr (List.get_mem arcs ⟨54, by decide⟩)⟩
def p55 : PairedNode target := ⟨a55, List.mem_toFinset.mpr (List.get_mem arcs ⟨55, by decide⟩)⟩
def p56 : PairedNode target := ⟨a56, List.mem_toFinset.mpr (List.get_mem arcs ⟨56, by decide⟩)⟩
def p57 : PairedNode target := ⟨a57, List.mem_toFinset.mpr (List.get_mem arcs ⟨57, by decide⟩)⟩
def p58 : PairedNode target := ⟨a58, List.mem_toFinset.mpr (List.get_mem arcs ⟨58, by decide⟩)⟩
def p59 : PairedNode target := ⟨a59, List.mem_toFinset.mpr (List.get_mem arcs ⟨59, by decide⟩)⟩
theorem helix_count : (maximalHelices target).card = 20 :=
  (countAll target).trans (by decide +kernel)

end RNA.Mod8.Concrete.Case137
