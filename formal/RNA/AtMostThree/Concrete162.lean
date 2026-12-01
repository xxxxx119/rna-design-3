import RNA.AtMostThree.Concrete
import RNA.AtMostThree.NegativeTrees

-- Generated from the fixed dot-bracket input.
namespace RNA.Mod8.Concrete.Case162
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def a0 : Arc 162 := ⟨10, 12, by decide⟩
def a1 : Arc 162 := ⟨9, 13, by decide⟩
def a2 : Arc 162 := ⟨8, 14, by decide⟩
def a3 : Arc 162 := ⟨7, 15, by decide⟩
def a4 : Arc 162 := ⟨19, 21, by decide⟩
def a5 : Arc 162 := ⟨18, 22, by decide⟩
def a6 : Arc 162 := ⟨17, 23, by decide⟩
def a7 : Arc 162 := ⟨16, 24, by decide⟩
def a8 : Arc 162 := ⟨28, 30, by decide⟩
def a9 : Arc 162 := ⟨27, 31, by decide⟩
def a10 : Arc 162 := ⟨26, 32, by decide⟩
def a11 : Arc 162 := ⟨25, 33, by decide⟩
def a12 : Arc 162 := ⟨6, 34, by decide⟩
def a13 : Arc 162 := ⟨5, 35, by decide⟩
def a14 : Arc 162 := ⟨4, 36, by decide⟩
def a15 : Arc 162 := ⟨2, 37, by decide⟩
def a16 : Arc 162 := ⟨1, 38, by decide⟩
def a17 : Arc 162 := ⟨0, 39, by decide⟩
def a18 : Arc 162 := ⟨50, 52, by decide⟩
def a19 : Arc 162 := ⟨49, 53, by decide⟩
def a20 : Arc 162 := ⟨48, 54, by decide⟩
def a21 : Arc 162 := ⟨47, 55, by decide⟩
def a22 : Arc 162 := ⟨59, 61, by decide⟩
def a23 : Arc 162 := ⟨58, 62, by decide⟩
def a24 : Arc 162 := ⟨57, 63, by decide⟩
def a25 : Arc 162 := ⟨56, 64, by decide⟩
def a26 : Arc 162 := ⟨68, 70, by decide⟩
def a27 : Arc 162 := ⟨67, 71, by decide⟩
def a28 : Arc 162 := ⟨66, 72, by decide⟩
def a29 : Arc 162 := ⟨65, 73, by decide⟩
def a30 : Arc 162 := ⟨46, 74, by decide⟩
def a31 : Arc 162 := ⟨45, 75, by decide⟩
def a32 : Arc 162 := ⟨44, 76, by decide⟩
def a33 : Arc 162 := ⟨42, 77, by decide⟩
def a34 : Arc 162 := ⟨41, 78, by decide⟩
def a35 : Arc 162 := ⟨40, 79, by decide⟩
def a36 : Arc 162 := ⟨90, 92, by decide⟩
def a37 : Arc 162 := ⟨89, 93, by decide⟩
def a38 : Arc 162 := ⟨88, 94, by decide⟩
def a39 : Arc 162 := ⟨87, 95, by decide⟩
def a40 : Arc 162 := ⟨99, 101, by decide⟩
def a41 : Arc 162 := ⟨98, 102, by decide⟩
def a42 : Arc 162 := ⟨97, 103, by decide⟩
def a43 : Arc 162 := ⟨96, 104, by decide⟩
def a44 : Arc 162 := ⟨108, 110, by decide⟩
def a45 : Arc 162 := ⟨107, 111, by decide⟩
def a46 : Arc 162 := ⟨106, 112, by decide⟩
def a47 : Arc 162 := ⟨105, 113, by decide⟩
def a48 : Arc 162 := ⟨86, 114, by decide⟩
def a49 : Arc 162 := ⟨85, 115, by decide⟩
def a50 : Arc 162 := ⟨84, 116, by decide⟩
def a51 : Arc 162 := ⟨82, 117, by decide⟩
def a52 : Arc 162 := ⟨81, 118, by decide⟩
def a53 : Arc 162 := ⟨80, 119, by decide⟩
def a54 : Arc 162 := ⟨128, 130, by decide⟩
def a55 : Arc 162 := ⟨127, 131, by decide⟩
def a56 : Arc 162 := ⟨126, 132, by decide⟩
def a57 : Arc 162 := ⟨124, 133, by decide⟩
def a58 : Arc 162 := ⟨123, 134, by decide⟩
def a59 : Arc 162 := ⟨140, 142, by decide⟩
def a60 : Arc 162 := ⟨139, 143, by decide⟩
def a61 : Arc 162 := ⟨138, 144, by decide⟩
def a62 : Arc 162 := ⟨136, 145, by decide⟩
def a63 : Arc 162 := ⟨135, 146, by decide⟩
def a64 : Arc 162 := ⟨152, 154, by decide⟩
def a65 : Arc 162 := ⟨151, 155, by decide⟩
def a66 : Arc 162 := ⟨150, 156, by decide⟩
def a67 : Arc 162 := ⟨148, 157, by decide⟩
def a68 : Arc 162 := ⟨147, 158, by decide⟩
def a69 : Arc 162 := ⟨122, 159, by decide⟩
def a70 : Arc 162 := ⟨121, 160, by decide⟩
def a71 : Arc 162 := ⟨120, 161, by decide⟩

def arcs : List (Arc 162) := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68, a69, a70, a71]
theorem decoded : case162DBN.length = 162 ∧ decode case162DBN =
    some (arcs.map fun a => (a.left.val, a.right.val)) := by decide +kernel
def target : SecondaryStructure 162 := targetOfList arcs (by decide +kernel)
theorem pair_count : pairCount target = 72 := by decide +kernel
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
def p60 : PairedNode target := ⟨a60, List.mem_toFinset.mpr (List.get_mem arcs ⟨60, by decide⟩)⟩
def p61 : PairedNode target := ⟨a61, List.mem_toFinset.mpr (List.get_mem arcs ⟨61, by decide⟩)⟩
def p62 : PairedNode target := ⟨a62, List.mem_toFinset.mpr (List.get_mem arcs ⟨62, by decide⟩)⟩
def p63 : PairedNode target := ⟨a63, List.mem_toFinset.mpr (List.get_mem arcs ⟨63, by decide⟩)⟩
def p64 : PairedNode target := ⟨a64, List.mem_toFinset.mpr (List.get_mem arcs ⟨64, by decide⟩)⟩
def p65 : PairedNode target := ⟨a65, List.mem_toFinset.mpr (List.get_mem arcs ⟨65, by decide⟩)⟩
def p66 : PairedNode target := ⟨a66, List.mem_toFinset.mpr (List.get_mem arcs ⟨66, by decide⟩)⟩
def p67 : PairedNode target := ⟨a67, List.mem_toFinset.mpr (List.get_mem arcs ⟨67, by decide⟩)⟩
def p68 : PairedNode target := ⟨a68, List.mem_toFinset.mpr (List.get_mem arcs ⟨68, by decide⟩)⟩
def p69 : PairedNode target := ⟨a69, List.mem_toFinset.mpr (List.get_mem arcs ⟨69, by decide⟩)⟩
def p70 : PairedNode target := ⟨a70, List.mem_toFinset.mpr (List.get_mem arcs ⟨70, by decide⟩)⟩
def p71 : PairedNode target := ⟨a71, List.mem_toFinset.mpr (List.get_mem arcs ⟨71, by decide⟩)⟩

end RNA.Mod8.Concrete.Case162
