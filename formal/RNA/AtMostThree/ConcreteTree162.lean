import RNA.AtMostThree.Concrete162
import RNA.AtMostThree.ConcreteRows
import RNA.AtMostThree.ConcreteOrder

namespace RNA.Mod8.Concrete.Case162
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def nodes : List (PairedNode target) := [p17, p16, p15, p14, p13, p12, p3, p2, p1, p0, p7, p6, p5, p4, p11, p10, p9, p8, p35, p34, p33, p32, p31, p30, p21, p20, p19, p18, p25, p24, p23, p22, p29, p28, p27, p26, p53, p52, p51, p50, p49, p48, p39, p38, p37, p36, p43, p42, p41, p40, p47, p46, p45, p44, p71, p70, p69, p58, p57, p56, p55, p54, p63, p62, p61, p60, p59, p68, p67, p66, p65, p64]
private theorem full : ∀ a, a ∈ nodes := coverNodes nodes (by decide +kernel)
private theorem sorted : nodes.Pairwise (· < ·) := by
  change nodes.Pairwise (fun a b => a.val.left < b.val.left)
  decide +kernel
private def table (i : Fin 162) : PairedOrRootNode target :=
  (#[none, some p17, some p16, some p15, some p15, some p14, some p13, some p12, some p3, some p2, some p1, some p0, some p1, some p2, some p3, some p12, some p12, some p7, some p6, some p5, some p4, some p5, some p6, some p7, some p12, some p12, some p11, some p10, some p9, some p8, some p9, some p10, some p11, some p12, some p13, some p14, some p15, some p16, some p17, none, none, some p35, some p34, some p33, some p33, some p32, some p31, some p30, some p21, some p20, some p19, some p18, some p19, some p20, some p21, some p30, some p30, some p25, some p24, some p23, some p22, some p23, some p24, some p25, some p30, some p30, some p29, some p28, some p27, some p26, some p27, some p28, some p29, some p30, some p31, some p32, some p33, some p34, some p35, none, none, some p53, some p52, some p51, some p51, some p50, some p49, some p48, some p39, some p38, some p37, some p36, some p37, some p38, some p39, some p48, some p48, some p43, some p42, some p41, some p40, some p41, some p42, some p43, some p48, some p48, some p47, some p46, some p45, some p44, some p45, some p46, some p47, some p48, some p49, some p50, some p51, some p52, some p53, none, none, some p71, some p70, some p69, some p58, some p57, some p57, some p56, some p55, some p54, some p55, some p56, some p57, some p58, some p69, some p69, some p63, some p62, some p62, some p61, some p60, some p59, some p60, some p61, some p62, some p63, some p69, some p69, some p68, some p67, some p67, some p66, some p65, some p64, some p65, some p66, some p67, some p68, some p69, some p70, some p71, none])[i.val]?.join
private theorem paired_table : ∀ a ∈ nodes, rowParent nodes (table a.val.left) (.inl a) := by decide +kernel
private theorem pairs_ok (p : PairedNode target) : parent target (.inl p) = table p.val.left :=
  parent_of_row full (paired_table p (full p))
private theorem dot_table : ∀ i : Fin 162, if h : ¬ target.positionPaired i then
    rowParent nodes (table i) (.inr ⟨i, h⟩) else True := by decide +kernel
private theorem dots_ok (u : UnpairedPosition target) : parent target (.inr u) = table u.val := by
  apply parent_of_row full
  simpa only [dite_eq_left u.property] using dot_table u.val

private theorem kids0 : orderedPairedChildren target (some p0) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p0)).trans (by decide +kernel)
private theorem dot0 : decide (HasUnpairedChild target (some p0)) = true :=
  (dotRowEq table dots_ok (some p0)).trans (by decide +kernel)
private theorem bound0 : allowedAt (some p0) := allowedOfRow _ kids0 dot0 (by decide)
private theorem tree0 : nodeTree target p0 = negativeTree0 := by
  rw [pairTreeRow, kids0, dot0]
  simp only [negativeTree0, List.map_nil]

private theorem kids1 : orderedPairedChildren target (some p1) = [p0] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p1)).trans (by decide +kernel)
private theorem dot1 : decide (HasUnpairedChild target (some p1)) = false :=
  (dotRowEq table dots_ok (some p1)).trans (by decide +kernel)
private theorem bound1 : allowedAt (some p1) := allowedOfRow _ kids1 dot1 (by decide)
private theorem tree1 : nodeTree target p1 = negativeTree1 := by
  rw [pairTreeRow, kids1, dot1]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree0]

private theorem kids2 : orderedPairedChildren target (some p2) = [p1] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p2)).trans (by decide +kernel)
private theorem dot2 : decide (HasUnpairedChild target (some p2)) = false :=
  (dotRowEq table dots_ok (some p2)).trans (by decide +kernel)
private theorem bound2 : allowedAt (some p2) := allowedOfRow _ kids2 dot2 (by decide)
private theorem tree2 : nodeTree target p2 = negativeTree2 := by
  rw [pairTreeRow, kids2, dot2]
  simp only [negativeTree2, List.map_nil, List.map_cons, tree1]

private theorem kids3 : orderedPairedChildren target (some p3) = [p2] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p3)).trans (by decide +kernel)
private theorem dot3 : decide (HasUnpairedChild target (some p3)) = false :=
  (dotRowEq table dots_ok (some p3)).trans (by decide +kernel)
private theorem bound3 : allowedAt (some p3) := allowedOfRow _ kids3 dot3 (by decide)
private theorem tree3 : nodeTree target p3 = negativeTree3 := by
  rw [pairTreeRow, kids3, dot3]
  simp only [negativeTree3, List.map_nil, List.map_cons, tree2]

private theorem kids4 : orderedPairedChildren target (some p4) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p4)).trans (by decide +kernel)
private theorem dot4 : decide (HasUnpairedChild target (some p4)) = true :=
  (dotRowEq table dots_ok (some p4)).trans (by decide +kernel)
private theorem bound4 : allowedAt (some p4) := allowedOfRow _ kids4 dot4 (by decide)
private theorem tree4 : nodeTree target p4 = negativeTree0 := by
  rw [pairTreeRow, kids4, dot4]
  simp only [negativeTree0, List.map_nil]

private theorem kids5 : orderedPairedChildren target (some p5) = [p4] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p5)).trans (by decide +kernel)
private theorem dot5 : decide (HasUnpairedChild target (some p5)) = false :=
  (dotRowEq table dots_ok (some p5)).trans (by decide +kernel)
private theorem bound5 : allowedAt (some p5) := allowedOfRow _ kids5 dot5 (by decide)
private theorem tree5 : nodeTree target p5 = negativeTree1 := by
  rw [pairTreeRow, kids5, dot5]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree4]

private theorem kids6 : orderedPairedChildren target (some p6) = [p5] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p6)).trans (by decide +kernel)
private theorem dot6 : decide (HasUnpairedChild target (some p6)) = false :=
  (dotRowEq table dots_ok (some p6)).trans (by decide +kernel)
private theorem bound6 : allowedAt (some p6) := allowedOfRow _ kids6 dot6 (by decide)
private theorem tree6 : nodeTree target p6 = negativeTree2 := by
  rw [pairTreeRow, kids6, dot6]
  simp only [negativeTree2, List.map_nil, List.map_cons, tree5]

private theorem kids7 : orderedPairedChildren target (some p7) = [p6] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p7)).trans (by decide +kernel)
private theorem dot7 : decide (HasUnpairedChild target (some p7)) = false :=
  (dotRowEq table dots_ok (some p7)).trans (by decide +kernel)
private theorem bound7 : allowedAt (some p7) := allowedOfRow _ kids7 dot7 (by decide)
private theorem tree7 : nodeTree target p7 = negativeTree3 := by
  rw [pairTreeRow, kids7, dot7]
  simp only [negativeTree3, List.map_nil, List.map_cons, tree6]

private theorem kids8 : orderedPairedChildren target (some p8) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p8)).trans (by decide +kernel)
private theorem dot8 : decide (HasUnpairedChild target (some p8)) = true :=
  (dotRowEq table dots_ok (some p8)).trans (by decide +kernel)
private theorem bound8 : allowedAt (some p8) := allowedOfRow _ kids8 dot8 (by decide)
private theorem tree8 : nodeTree target p8 = negativeTree0 := by
  rw [pairTreeRow, kids8, dot8]
  simp only [negativeTree0, List.map_nil]

private theorem kids9 : orderedPairedChildren target (some p9) = [p8] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p9)).trans (by decide +kernel)
private theorem dot9 : decide (HasUnpairedChild target (some p9)) = false :=
  (dotRowEq table dots_ok (some p9)).trans (by decide +kernel)
private theorem bound9 : allowedAt (some p9) := allowedOfRow _ kids9 dot9 (by decide)
private theorem tree9 : nodeTree target p9 = negativeTree1 := by
  rw [pairTreeRow, kids9, dot9]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree8]

private theorem kids10 : orderedPairedChildren target (some p10) = [p9] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p10)).trans (by decide +kernel)
private theorem dot10 : decide (HasUnpairedChild target (some p10)) = false :=
  (dotRowEq table dots_ok (some p10)).trans (by decide +kernel)
private theorem bound10 : allowedAt (some p10) := allowedOfRow _ kids10 dot10 (by decide)
private theorem tree10 : nodeTree target p10 = negativeTree2 := by
  rw [pairTreeRow, kids10, dot10]
  simp only [negativeTree2, List.map_nil, List.map_cons, tree9]

private theorem kids11 : orderedPairedChildren target (some p11) = [p10] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p11)).trans (by decide +kernel)
private theorem dot11 : decide (HasUnpairedChild target (some p11)) = false :=
  (dotRowEq table dots_ok (some p11)).trans (by decide +kernel)
private theorem bound11 : allowedAt (some p11) := allowedOfRow _ kids11 dot11 (by decide)
private theorem tree11 : nodeTree target p11 = negativeTree3 := by
  rw [pairTreeRow, kids11, dot11]
  simp only [negativeTree3, List.map_nil, List.map_cons, tree10]

private theorem kids12 : orderedPairedChildren target (some p12) = [p3, p7, p11] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p12)).trans (by decide +kernel)
private theorem dot12 : decide (HasUnpairedChild target (some p12)) = false :=
  (dotRowEq table dots_ok (some p12)).trans (by decide +kernel)
private theorem bound12 : allowedAt (some p12) := allowedOfRow _ kids12 dot12 (by decide)
private theorem tree12 : nodeTree target p12 = negativeTree4 := by
  rw [pairTreeRow, kids12, dot12]
  simp only [negativeTree4, List.map_nil, List.map_cons, tree3, tree7, tree11]

private theorem kids13 : orderedPairedChildren target (some p13) = [p12] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p13)).trans (by decide +kernel)
private theorem dot13 : decide (HasUnpairedChild target (some p13)) = false :=
  (dotRowEq table dots_ok (some p13)).trans (by decide +kernel)
private theorem bound13 : allowedAt (some p13) := allowedOfRow _ kids13 dot13 (by decide)
private theorem tree13 : nodeTree target p13 = negativeTree5 := by
  rw [pairTreeRow, kids13, dot13]
  simp only [negativeTree5, List.map_nil, List.map_cons, tree12]

private theorem kids14 : orderedPairedChildren target (some p14) = [p13] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p14)).trans (by decide +kernel)
private theorem dot14 : decide (HasUnpairedChild target (some p14)) = false :=
  (dotRowEq table dots_ok (some p14)).trans (by decide +kernel)
private theorem bound14 : allowedAt (some p14) := allowedOfRow _ kids14 dot14 (by decide)
private theorem tree14 : nodeTree target p14 = negativeTree6 := by
  rw [pairTreeRow, kids14, dot14]
  simp only [negativeTree6, List.map_nil, List.map_cons, tree13]

private theorem kids15 : orderedPairedChildren target (some p15) = [p14] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p15)).trans (by decide +kernel)
private theorem dot15 : decide (HasUnpairedChild target (some p15)) = true :=
  (dotRowEq table dots_ok (some p15)).trans (by decide +kernel)
private theorem bound15 : allowedAt (some p15) := allowedOfRow _ kids15 dot15 (by decide)
private theorem tree15 : nodeTree target p15 = negativeTree7 := by
  rw [pairTreeRow, kids15, dot15]
  simp only [negativeTree7, List.map_nil, List.map_cons, tree14]

private theorem kids16 : orderedPairedChildren target (some p16) = [p15] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p16)).trans (by decide +kernel)
private theorem dot16 : decide (HasUnpairedChild target (some p16)) = false :=
  (dotRowEq table dots_ok (some p16)).trans (by decide +kernel)
private theorem bound16 : allowedAt (some p16) := allowedOfRow _ kids16 dot16 (by decide)
private theorem tree16 : nodeTree target p16 = negativeTree8 := by
  rw [pairTreeRow, kids16, dot16]
  simp only [negativeTree8, List.map_nil, List.map_cons, tree15]

private theorem kids17 : orderedPairedChildren target (some p17) = [p16] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p17)).trans (by decide +kernel)
private theorem dot17 : decide (HasUnpairedChild target (some p17)) = false :=
  (dotRowEq table dots_ok (some p17)).trans (by decide +kernel)
private theorem bound17 : allowedAt (some p17) := allowedOfRow _ kids17 dot17 (by decide)
private theorem tree17 : nodeTree target p17 = negativeTree9 := by
  rw [pairTreeRow, kids17, dot17]
  simp only [negativeTree9, List.map_nil, List.map_cons, tree16]

private theorem kids18 : orderedPairedChildren target (some p18) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p18)).trans (by decide +kernel)
private theorem dot18 : decide (HasUnpairedChild target (some p18)) = true :=
  (dotRowEq table dots_ok (some p18)).trans (by decide +kernel)
private theorem bound18 : allowedAt (some p18) := allowedOfRow _ kids18 dot18 (by decide)
private theorem tree18 : nodeTree target p18 = negativeTree0 := by
  rw [pairTreeRow, kids18, dot18]
  simp only [negativeTree0, List.map_nil]

private theorem kids19 : orderedPairedChildren target (some p19) = [p18] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p19)).trans (by decide +kernel)
private theorem dot19 : decide (HasUnpairedChild target (some p19)) = false :=
  (dotRowEq table dots_ok (some p19)).trans (by decide +kernel)
private theorem bound19 : allowedAt (some p19) := allowedOfRow _ kids19 dot19 (by decide)
private theorem tree19 : nodeTree target p19 = negativeTree1 := by
  rw [pairTreeRow, kids19, dot19]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree18]

private theorem kids20 : orderedPairedChildren target (some p20) = [p19] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p20)).trans (by decide +kernel)
private theorem dot20 : decide (HasUnpairedChild target (some p20)) = false :=
  (dotRowEq table dots_ok (some p20)).trans (by decide +kernel)
private theorem bound20 : allowedAt (some p20) := allowedOfRow _ kids20 dot20 (by decide)
private theorem tree20 : nodeTree target p20 = negativeTree2 := by
  rw [pairTreeRow, kids20, dot20]
  simp only [negativeTree2, List.map_nil, List.map_cons, tree19]

private theorem kids21 : orderedPairedChildren target (some p21) = [p20] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p21)).trans (by decide +kernel)
private theorem dot21 : decide (HasUnpairedChild target (some p21)) = false :=
  (dotRowEq table dots_ok (some p21)).trans (by decide +kernel)
private theorem bound21 : allowedAt (some p21) := allowedOfRow _ kids21 dot21 (by decide)
private theorem tree21 : nodeTree target p21 = negativeTree3 := by
  rw [pairTreeRow, kids21, dot21]
  simp only [negativeTree3, List.map_nil, List.map_cons, tree20]

private theorem kids22 : orderedPairedChildren target (some p22) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p22)).trans (by decide +kernel)
private theorem dot22 : decide (HasUnpairedChild target (some p22)) = true :=
  (dotRowEq table dots_ok (some p22)).trans (by decide +kernel)
private theorem bound22 : allowedAt (some p22) := allowedOfRow _ kids22 dot22 (by decide)
private theorem tree22 : nodeTree target p22 = negativeTree0 := by
  rw [pairTreeRow, kids22, dot22]
  simp only [negativeTree0, List.map_nil]

private theorem kids23 : orderedPairedChildren target (some p23) = [p22] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p23)).trans (by decide +kernel)
private theorem dot23 : decide (HasUnpairedChild target (some p23)) = false :=
  (dotRowEq table dots_ok (some p23)).trans (by decide +kernel)
private theorem bound23 : allowedAt (some p23) := allowedOfRow _ kids23 dot23 (by decide)
private theorem tree23 : nodeTree target p23 = negativeTree1 := by
  rw [pairTreeRow, kids23, dot23]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree22]

private theorem kids24 : orderedPairedChildren target (some p24) = [p23] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p24)).trans (by decide +kernel)
private theorem dot24 : decide (HasUnpairedChild target (some p24)) = false :=
  (dotRowEq table dots_ok (some p24)).trans (by decide +kernel)
private theorem bound24 : allowedAt (some p24) := allowedOfRow _ kids24 dot24 (by decide)
private theorem tree24 : nodeTree target p24 = negativeTree2 := by
  rw [pairTreeRow, kids24, dot24]
  simp only [negativeTree2, List.map_nil, List.map_cons, tree23]

private theorem kids25 : orderedPairedChildren target (some p25) = [p24] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p25)).trans (by decide +kernel)
private theorem dot25 : decide (HasUnpairedChild target (some p25)) = false :=
  (dotRowEq table dots_ok (some p25)).trans (by decide +kernel)
private theorem bound25 : allowedAt (some p25) := allowedOfRow _ kids25 dot25 (by decide)
private theorem tree25 : nodeTree target p25 = negativeTree3 := by
  rw [pairTreeRow, kids25, dot25]
  simp only [negativeTree3, List.map_nil, List.map_cons, tree24]

private theorem kids26 : orderedPairedChildren target (some p26) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p26)).trans (by decide +kernel)
private theorem dot26 : decide (HasUnpairedChild target (some p26)) = true :=
  (dotRowEq table dots_ok (some p26)).trans (by decide +kernel)
private theorem bound26 : allowedAt (some p26) := allowedOfRow _ kids26 dot26 (by decide)
private theorem tree26 : nodeTree target p26 = negativeTree0 := by
  rw [pairTreeRow, kids26, dot26]
  simp only [negativeTree0, List.map_nil]

private theorem kids27 : orderedPairedChildren target (some p27) = [p26] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p27)).trans (by decide +kernel)
private theorem dot27 : decide (HasUnpairedChild target (some p27)) = false :=
  (dotRowEq table dots_ok (some p27)).trans (by decide +kernel)
private theorem bound27 : allowedAt (some p27) := allowedOfRow _ kids27 dot27 (by decide)
private theorem tree27 : nodeTree target p27 = negativeTree1 := by
  rw [pairTreeRow, kids27, dot27]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree26]

private theorem kids28 : orderedPairedChildren target (some p28) = [p27] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p28)).trans (by decide +kernel)
private theorem dot28 : decide (HasUnpairedChild target (some p28)) = false :=
  (dotRowEq table dots_ok (some p28)).trans (by decide +kernel)
private theorem bound28 : allowedAt (some p28) := allowedOfRow _ kids28 dot28 (by decide)
private theorem tree28 : nodeTree target p28 = negativeTree2 := by
  rw [pairTreeRow, kids28, dot28]
  simp only [negativeTree2, List.map_nil, List.map_cons, tree27]

private theorem kids29 : orderedPairedChildren target (some p29) = [p28] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p29)).trans (by decide +kernel)
private theorem dot29 : decide (HasUnpairedChild target (some p29)) = false :=
  (dotRowEq table dots_ok (some p29)).trans (by decide +kernel)
private theorem bound29 : allowedAt (some p29) := allowedOfRow _ kids29 dot29 (by decide)
private theorem tree29 : nodeTree target p29 = negativeTree3 := by
  rw [pairTreeRow, kids29, dot29]
  simp only [negativeTree3, List.map_nil, List.map_cons, tree28]

private theorem kids30 : orderedPairedChildren target (some p30) = [p21, p25, p29] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p30)).trans (by decide +kernel)
private theorem dot30 : decide (HasUnpairedChild target (some p30)) = false :=
  (dotRowEq table dots_ok (some p30)).trans (by decide +kernel)
private theorem bound30 : allowedAt (some p30) := allowedOfRow _ kids30 dot30 (by decide)
private theorem tree30 : nodeTree target p30 = negativeTree4 := by
  rw [pairTreeRow, kids30, dot30]
  simp only [negativeTree4, List.map_nil, List.map_cons, tree21, tree25, tree29]

private theorem kids31 : orderedPairedChildren target (some p31) = [p30] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p31)).trans (by decide +kernel)
private theorem dot31 : decide (HasUnpairedChild target (some p31)) = false :=
  (dotRowEq table dots_ok (some p31)).trans (by decide +kernel)
private theorem bound31 : allowedAt (some p31) := allowedOfRow _ kids31 dot31 (by decide)
private theorem tree31 : nodeTree target p31 = negativeTree5 := by
  rw [pairTreeRow, kids31, dot31]
  simp only [negativeTree5, List.map_nil, List.map_cons, tree30]

private theorem kids32 : orderedPairedChildren target (some p32) = [p31] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p32)).trans (by decide +kernel)
private theorem dot32 : decide (HasUnpairedChild target (some p32)) = false :=
  (dotRowEq table dots_ok (some p32)).trans (by decide +kernel)
private theorem bound32 : allowedAt (some p32) := allowedOfRow _ kids32 dot32 (by decide)
private theorem tree32 : nodeTree target p32 = negativeTree6 := by
  rw [pairTreeRow, kids32, dot32]
  simp only [negativeTree6, List.map_nil, List.map_cons, tree31]

private theorem kids33 : orderedPairedChildren target (some p33) = [p32] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p33)).trans (by decide +kernel)
private theorem dot33 : decide (HasUnpairedChild target (some p33)) = true :=
  (dotRowEq table dots_ok (some p33)).trans (by decide +kernel)
private theorem bound33 : allowedAt (some p33) := allowedOfRow _ kids33 dot33 (by decide)
private theorem tree33 : nodeTree target p33 = negativeTree7 := by
  rw [pairTreeRow, kids33, dot33]
  simp only [negativeTree7, List.map_nil, List.map_cons, tree32]

private theorem kids34 : orderedPairedChildren target (some p34) = [p33] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p34)).trans (by decide +kernel)
private theorem dot34 : decide (HasUnpairedChild target (some p34)) = false :=
  (dotRowEq table dots_ok (some p34)).trans (by decide +kernel)
private theorem bound34 : allowedAt (some p34) := allowedOfRow _ kids34 dot34 (by decide)
private theorem tree34 : nodeTree target p34 = negativeTree8 := by
  rw [pairTreeRow, kids34, dot34]
  simp only [negativeTree8, List.map_nil, List.map_cons, tree33]

private theorem kids35 : orderedPairedChildren target (some p35) = [p34] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p35)).trans (by decide +kernel)
private theorem dot35 : decide (HasUnpairedChild target (some p35)) = false :=
  (dotRowEq table dots_ok (some p35)).trans (by decide +kernel)
private theorem bound35 : allowedAt (some p35) := allowedOfRow _ kids35 dot35 (by decide)
private theorem tree35 : nodeTree target p35 = negativeTree9 := by
  rw [pairTreeRow, kids35, dot35]
  simp only [negativeTree9, List.map_nil, List.map_cons, tree34]

private theorem kids36 : orderedPairedChildren target (some p36) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p36)).trans (by decide +kernel)
private theorem dot36 : decide (HasUnpairedChild target (some p36)) = true :=
  (dotRowEq table dots_ok (some p36)).trans (by decide +kernel)
private theorem bound36 : allowedAt (some p36) := allowedOfRow _ kids36 dot36 (by decide)
private theorem tree36 : nodeTree target p36 = negativeTree0 := by
  rw [pairTreeRow, kids36, dot36]
  simp only [negativeTree0, List.map_nil]

private theorem kids37 : orderedPairedChildren target (some p37) = [p36] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p37)).trans (by decide +kernel)
private theorem dot37 : decide (HasUnpairedChild target (some p37)) = false :=
  (dotRowEq table dots_ok (some p37)).trans (by decide +kernel)
private theorem bound37 : allowedAt (some p37) := allowedOfRow _ kids37 dot37 (by decide)
private theorem tree37 : nodeTree target p37 = negativeTree1 := by
  rw [pairTreeRow, kids37, dot37]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree36]

private theorem kids38 : orderedPairedChildren target (some p38) = [p37] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p38)).trans (by decide +kernel)
private theorem dot38 : decide (HasUnpairedChild target (some p38)) = false :=
  (dotRowEq table dots_ok (some p38)).trans (by decide +kernel)
private theorem bound38 : allowedAt (some p38) := allowedOfRow _ kids38 dot38 (by decide)
private theorem tree38 : nodeTree target p38 = negativeTree2 := by
  rw [pairTreeRow, kids38, dot38]
  simp only [negativeTree2, List.map_nil, List.map_cons, tree37]

private theorem kids39 : orderedPairedChildren target (some p39) = [p38] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p39)).trans (by decide +kernel)
private theorem dot39 : decide (HasUnpairedChild target (some p39)) = false :=
  (dotRowEq table dots_ok (some p39)).trans (by decide +kernel)
private theorem bound39 : allowedAt (some p39) := allowedOfRow _ kids39 dot39 (by decide)
private theorem tree39 : nodeTree target p39 = negativeTree3 := by
  rw [pairTreeRow, kids39, dot39]
  simp only [negativeTree3, List.map_nil, List.map_cons, tree38]

private theorem kids40 : orderedPairedChildren target (some p40) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p40)).trans (by decide +kernel)
private theorem dot40 : decide (HasUnpairedChild target (some p40)) = true :=
  (dotRowEq table dots_ok (some p40)).trans (by decide +kernel)
private theorem bound40 : allowedAt (some p40) := allowedOfRow _ kids40 dot40 (by decide)
private theorem tree40 : nodeTree target p40 = negativeTree0 := by
  rw [pairTreeRow, kids40, dot40]
  simp only [negativeTree0, List.map_nil]

private theorem kids41 : orderedPairedChildren target (some p41) = [p40] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p41)).trans (by decide +kernel)
private theorem dot41 : decide (HasUnpairedChild target (some p41)) = false :=
  (dotRowEq table dots_ok (some p41)).trans (by decide +kernel)
private theorem bound41 : allowedAt (some p41) := allowedOfRow _ kids41 dot41 (by decide)
private theorem tree41 : nodeTree target p41 = negativeTree1 := by
  rw [pairTreeRow, kids41, dot41]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree40]

private theorem kids42 : orderedPairedChildren target (some p42) = [p41] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p42)).trans (by decide +kernel)
private theorem dot42 : decide (HasUnpairedChild target (some p42)) = false :=
  (dotRowEq table dots_ok (some p42)).trans (by decide +kernel)
private theorem bound42 : allowedAt (some p42) := allowedOfRow _ kids42 dot42 (by decide)
private theorem tree42 : nodeTree target p42 = negativeTree2 := by
  rw [pairTreeRow, kids42, dot42]
  simp only [negativeTree2, List.map_nil, List.map_cons, tree41]

private theorem kids43 : orderedPairedChildren target (some p43) = [p42] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p43)).trans (by decide +kernel)
private theorem dot43 : decide (HasUnpairedChild target (some p43)) = false :=
  (dotRowEq table dots_ok (some p43)).trans (by decide +kernel)
private theorem bound43 : allowedAt (some p43) := allowedOfRow _ kids43 dot43 (by decide)
private theorem tree43 : nodeTree target p43 = negativeTree3 := by
  rw [pairTreeRow, kids43, dot43]
  simp only [negativeTree3, List.map_nil, List.map_cons, tree42]

private theorem kids44 : orderedPairedChildren target (some p44) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p44)).trans (by decide +kernel)
private theorem dot44 : decide (HasUnpairedChild target (some p44)) = true :=
  (dotRowEq table dots_ok (some p44)).trans (by decide +kernel)
private theorem bound44 : allowedAt (some p44) := allowedOfRow _ kids44 dot44 (by decide)
private theorem tree44 : nodeTree target p44 = negativeTree0 := by
  rw [pairTreeRow, kids44, dot44]
  simp only [negativeTree0, List.map_nil]

private theorem kids45 : orderedPairedChildren target (some p45) = [p44] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p45)).trans (by decide +kernel)
private theorem dot45 : decide (HasUnpairedChild target (some p45)) = false :=
  (dotRowEq table dots_ok (some p45)).trans (by decide +kernel)
private theorem bound45 : allowedAt (some p45) := allowedOfRow _ kids45 dot45 (by decide)
private theorem tree45 : nodeTree target p45 = negativeTree1 := by
  rw [pairTreeRow, kids45, dot45]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree44]

private theorem kids46 : orderedPairedChildren target (some p46) = [p45] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p46)).trans (by decide +kernel)
private theorem dot46 : decide (HasUnpairedChild target (some p46)) = false :=
  (dotRowEq table dots_ok (some p46)).trans (by decide +kernel)
private theorem bound46 : allowedAt (some p46) := allowedOfRow _ kids46 dot46 (by decide)
private theorem tree46 : nodeTree target p46 = negativeTree2 := by
  rw [pairTreeRow, kids46, dot46]
  simp only [negativeTree2, List.map_nil, List.map_cons, tree45]

private theorem kids47 : orderedPairedChildren target (some p47) = [p46] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p47)).trans (by decide +kernel)
private theorem dot47 : decide (HasUnpairedChild target (some p47)) = false :=
  (dotRowEq table dots_ok (some p47)).trans (by decide +kernel)
private theorem bound47 : allowedAt (some p47) := allowedOfRow _ kids47 dot47 (by decide)
private theorem tree47 : nodeTree target p47 = negativeTree3 := by
  rw [pairTreeRow, kids47, dot47]
  simp only [negativeTree3, List.map_nil, List.map_cons, tree46]

private theorem kids48 : orderedPairedChildren target (some p48) = [p39, p43, p47] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p48)).trans (by decide +kernel)
private theorem dot48 : decide (HasUnpairedChild target (some p48)) = false :=
  (dotRowEq table dots_ok (some p48)).trans (by decide +kernel)
private theorem bound48 : allowedAt (some p48) := allowedOfRow _ kids48 dot48 (by decide)
private theorem tree48 : nodeTree target p48 = negativeTree4 := by
  rw [pairTreeRow, kids48, dot48]
  simp only [negativeTree4, List.map_nil, List.map_cons, tree39, tree43, tree47]

private theorem kids49 : orderedPairedChildren target (some p49) = [p48] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p49)).trans (by decide +kernel)
private theorem dot49 : decide (HasUnpairedChild target (some p49)) = false :=
  (dotRowEq table dots_ok (some p49)).trans (by decide +kernel)
private theorem bound49 : allowedAt (some p49) := allowedOfRow _ kids49 dot49 (by decide)
private theorem tree49 : nodeTree target p49 = negativeTree5 := by
  rw [pairTreeRow, kids49, dot49]
  simp only [negativeTree5, List.map_nil, List.map_cons, tree48]

private theorem kids50 : orderedPairedChildren target (some p50) = [p49] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p50)).trans (by decide +kernel)
private theorem dot50 : decide (HasUnpairedChild target (some p50)) = false :=
  (dotRowEq table dots_ok (some p50)).trans (by decide +kernel)
private theorem bound50 : allowedAt (some p50) := allowedOfRow _ kids50 dot50 (by decide)
private theorem tree50 : nodeTree target p50 = negativeTree6 := by
  rw [pairTreeRow, kids50, dot50]
  simp only [negativeTree6, List.map_nil, List.map_cons, tree49]

private theorem kids51 : orderedPairedChildren target (some p51) = [p50] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p51)).trans (by decide +kernel)
private theorem dot51 : decide (HasUnpairedChild target (some p51)) = true :=
  (dotRowEq table dots_ok (some p51)).trans (by decide +kernel)
private theorem bound51 : allowedAt (some p51) := allowedOfRow _ kids51 dot51 (by decide)
private theorem tree51 : nodeTree target p51 = negativeTree7 := by
  rw [pairTreeRow, kids51, dot51]
  simp only [negativeTree7, List.map_nil, List.map_cons, tree50]

private theorem kids52 : orderedPairedChildren target (some p52) = [p51] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p52)).trans (by decide +kernel)
private theorem dot52 : decide (HasUnpairedChild target (some p52)) = false :=
  (dotRowEq table dots_ok (some p52)).trans (by decide +kernel)
private theorem bound52 : allowedAt (some p52) := allowedOfRow _ kids52 dot52 (by decide)
private theorem tree52 : nodeTree target p52 = negativeTree8 := by
  rw [pairTreeRow, kids52, dot52]
  simp only [negativeTree8, List.map_nil, List.map_cons, tree51]

private theorem kids53 : orderedPairedChildren target (some p53) = [p52] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p53)).trans (by decide +kernel)
private theorem dot53 : decide (HasUnpairedChild target (some p53)) = false :=
  (dotRowEq table dots_ok (some p53)).trans (by decide +kernel)
private theorem bound53 : allowedAt (some p53) := allowedOfRow _ kids53 dot53 (by decide)
private theorem tree53 : nodeTree target p53 = negativeTree9 := by
  rw [pairTreeRow, kids53, dot53]
  simp only [negativeTree9, List.map_nil, List.map_cons, tree52]

private theorem kids54 : orderedPairedChildren target (some p54) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p54)).trans (by decide +kernel)
private theorem dot54 : decide (HasUnpairedChild target (some p54)) = true :=
  (dotRowEq table dots_ok (some p54)).trans (by decide +kernel)
private theorem bound54 : allowedAt (some p54) := allowedOfRow _ kids54 dot54 (by decide)
private theorem tree54 : nodeTree target p54 = negativeTree0 := by
  rw [pairTreeRow, kids54, dot54]
  simp only [negativeTree0, List.map_nil]

private theorem kids55 : orderedPairedChildren target (some p55) = [p54] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p55)).trans (by decide +kernel)
private theorem dot55 : decide (HasUnpairedChild target (some p55)) = false :=
  (dotRowEq table dots_ok (some p55)).trans (by decide +kernel)
private theorem bound55 : allowedAt (some p55) := allowedOfRow _ kids55 dot55 (by decide)
private theorem tree55 : nodeTree target p55 = negativeTree1 := by
  rw [pairTreeRow, kids55, dot55]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree54]

private theorem kids56 : orderedPairedChildren target (some p56) = [p55] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p56)).trans (by decide +kernel)
private theorem dot56 : decide (HasUnpairedChild target (some p56)) = false :=
  (dotRowEq table dots_ok (some p56)).trans (by decide +kernel)
private theorem bound56 : allowedAt (some p56) := allowedOfRow _ kids56 dot56 (by decide)
private theorem tree56 : nodeTree target p56 = negativeTree2 := by
  rw [pairTreeRow, kids56, dot56]
  simp only [negativeTree2, List.map_nil, List.map_cons, tree55]

private theorem kids57 : orderedPairedChildren target (some p57) = [p56] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p57)).trans (by decide +kernel)
private theorem dot57 : decide (HasUnpairedChild target (some p57)) = true :=
  (dotRowEq table dots_ok (some p57)).trans (by decide +kernel)
private theorem bound57 : allowedAt (some p57) := allowedOfRow _ kids57 dot57 (by decide)
private theorem tree57 : nodeTree target p57 = negativeTree10 := by
  rw [pairTreeRow, kids57, dot57]
  simp only [negativeTree10, List.map_nil, List.map_cons, tree56]

private theorem kids58 : orderedPairedChildren target (some p58) = [p57] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p58)).trans (by decide +kernel)
private theorem dot58 : decide (HasUnpairedChild target (some p58)) = false :=
  (dotRowEq table dots_ok (some p58)).trans (by decide +kernel)
private theorem bound58 : allowedAt (some p58) := allowedOfRow _ kids58 dot58 (by decide)
private theorem tree58 : nodeTree target p58 = negativeTree11 := by
  rw [pairTreeRow, kids58, dot58]
  simp only [negativeTree11, List.map_nil, List.map_cons, tree57]

private theorem kids59 : orderedPairedChildren target (some p59) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p59)).trans (by decide +kernel)
private theorem dot59 : decide (HasUnpairedChild target (some p59)) = true :=
  (dotRowEq table dots_ok (some p59)).trans (by decide +kernel)
private theorem bound59 : allowedAt (some p59) := allowedOfRow _ kids59 dot59 (by decide)
private theorem tree59 : nodeTree target p59 = negativeTree0 := by
  rw [pairTreeRow, kids59, dot59]
  simp only [negativeTree0, List.map_nil]

private theorem kids60 : orderedPairedChildren target (some p60) = [p59] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p60)).trans (by decide +kernel)
private theorem dot60 : decide (HasUnpairedChild target (some p60)) = false :=
  (dotRowEq table dots_ok (some p60)).trans (by decide +kernel)
private theorem bound60 : allowedAt (some p60) := allowedOfRow _ kids60 dot60 (by decide)
private theorem tree60 : nodeTree target p60 = negativeTree1 := by
  rw [pairTreeRow, kids60, dot60]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree59]

private theorem kids61 : orderedPairedChildren target (some p61) = [p60] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p61)).trans (by decide +kernel)
private theorem dot61 : decide (HasUnpairedChild target (some p61)) = false :=
  (dotRowEq table dots_ok (some p61)).trans (by decide +kernel)
private theorem bound61 : allowedAt (some p61) := allowedOfRow _ kids61 dot61 (by decide)
private theorem tree61 : nodeTree target p61 = negativeTree2 := by
  rw [pairTreeRow, kids61, dot61]
  simp only [negativeTree2, List.map_nil, List.map_cons, tree60]

private theorem kids62 : orderedPairedChildren target (some p62) = [p61] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p62)).trans (by decide +kernel)
private theorem dot62 : decide (HasUnpairedChild target (some p62)) = true :=
  (dotRowEq table dots_ok (some p62)).trans (by decide +kernel)
private theorem bound62 : allowedAt (some p62) := allowedOfRow _ kids62 dot62 (by decide)
private theorem tree62 : nodeTree target p62 = negativeTree10 := by
  rw [pairTreeRow, kids62, dot62]
  simp only [negativeTree10, List.map_nil, List.map_cons, tree61]

private theorem kids63 : orderedPairedChildren target (some p63) = [p62] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p63)).trans (by decide +kernel)
private theorem dot63 : decide (HasUnpairedChild target (some p63)) = false :=
  (dotRowEq table dots_ok (some p63)).trans (by decide +kernel)
private theorem bound63 : allowedAt (some p63) := allowedOfRow _ kids63 dot63 (by decide)
private theorem tree63 : nodeTree target p63 = negativeTree11 := by
  rw [pairTreeRow, kids63, dot63]
  simp only [negativeTree11, List.map_nil, List.map_cons, tree62]

private theorem kids64 : orderedPairedChildren target (some p64) = [] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p64)).trans (by decide +kernel)
private theorem dot64 : decide (HasUnpairedChild target (some p64)) = true :=
  (dotRowEq table dots_ok (some p64)).trans (by decide +kernel)
private theorem bound64 : allowedAt (some p64) := allowedOfRow _ kids64 dot64 (by decide)
private theorem tree64 : nodeTree target p64 = negativeTree0 := by
  rw [pairTreeRow, kids64, dot64]
  simp only [negativeTree0, List.map_nil]

private theorem kids65 : orderedPairedChildren target (some p65) = [p64] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p65)).trans (by decide +kernel)
private theorem dot65 : decide (HasUnpairedChild target (some p65)) = false :=
  (dotRowEq table dots_ok (some p65)).trans (by decide +kernel)
private theorem bound65 : allowedAt (some p65) := allowedOfRow _ kids65 dot65 (by decide)
private theorem tree65 : nodeTree target p65 = negativeTree1 := by
  rw [pairTreeRow, kids65, dot65]
  simp only [negativeTree1, List.map_nil, List.map_cons, tree64]

private theorem kids66 : orderedPairedChildren target (some p66) = [p65] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p66)).trans (by decide +kernel)
private theorem dot66 : decide (HasUnpairedChild target (some p66)) = false :=
  (dotRowEq table dots_ok (some p66)).trans (by decide +kernel)
private theorem bound66 : allowedAt (some p66) := allowedOfRow _ kids66 dot66 (by decide)
private theorem tree66 : nodeTree target p66 = negativeTree2 := by
  rw [pairTreeRow, kids66, dot66]
  simp only [negativeTree2, List.map_nil, List.map_cons, tree65]

private theorem kids67 : orderedPairedChildren target (some p67) = [p66] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p67)).trans (by decide +kernel)
private theorem dot67 : decide (HasUnpairedChild target (some p67)) = true :=
  (dotRowEq table dots_ok (some p67)).trans (by decide +kernel)
private theorem bound67 : allowedAt (some p67) := allowedOfRow _ kids67 dot67 (by decide)
private theorem tree67 : nodeTree target p67 = negativeTree10 := by
  rw [pairTreeRow, kids67, dot67]
  simp only [negativeTree10, List.map_nil, List.map_cons, tree66]

private theorem kids68 : orderedPairedChildren target (some p68) = [p67] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p68)).trans (by decide +kernel)
private theorem dot68 : decide (HasUnpairedChild target (some p68)) = false :=
  (dotRowEq table dots_ok (some p68)).trans (by decide +kernel)
private theorem bound68 : allowedAt (some p68) := allowedOfRow _ kids68 dot68 (by decide)
private theorem tree68 : nodeTree target p68 = negativeTree11 := by
  rw [pairTreeRow, kids68, dot68]
  simp only [negativeTree11, List.map_nil, List.map_cons, tree67]

private theorem kids69 : orderedPairedChildren target (some p69) = [p58, p63, p68] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p69)).trans (by decide +kernel)
private theorem dot69 : decide (HasUnpairedChild target (some p69)) = false :=
  (dotRowEq table dots_ok (some p69)).trans (by decide +kernel)
private theorem bound69 : allowedAt (some p69) := allowedOfRow _ kids69 dot69 (by decide)
private theorem tree69 : nodeTree target p69 = negativeTree12 := by
  rw [pairTreeRow, kids69, dot69]
  simp only [negativeTree12, List.map_nil, List.map_cons, tree58, tree63, tree68]

private theorem kids70 : orderedPairedChildren target (some p70) = [p69] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p70)).trans (by decide +kernel)
private theorem dot70 : decide (HasUnpairedChild target (some p70)) = false :=
  (dotRowEq table dots_ok (some p70)).trans (by decide +kernel)
private theorem bound70 : allowedAt (some p70) := allowedOfRow _ kids70 dot70 (by decide)
private theorem tree70 : nodeTree target p70 = negativeTree13 := by
  rw [pairTreeRow, kids70, dot70]
  simp only [negativeTree13, List.map_nil, List.map_cons, tree69]

private theorem kids71 : orderedPairedChildren target (some p71) = [p70] :=
  (ordered_row_of_list nodes full sorted table pairs_ok (some p71)).trans (by decide +kernel)
private theorem dot71 : decide (HasUnpairedChild target (some p71)) = false :=
  (dotRowEq table dots_ok (some p71)).trans (by decide +kernel)
private theorem bound71 : allowedAt (some p71) := allowedOfRow _ kids71 dot71 (by decide)
private theorem tree71 : nodeTree target p71 = negativeTree14 := by
  rw [pairTreeRow, kids71, dot71]
  simp only [negativeTree14, List.map_nil, List.map_cons, tree70]

theorem root_dots : decide (HasUnpairedChild target none) = case162Dots :=
  (dotRowEq table dots_ok none).trans (by decide +kernel)
private theorem roots_ok : orderedPairedChildren target none = [p17, p35, p53, p71] :=
  (ordered_row_of_list nodes full sorted table pairs_ok none).trans (by decide +kernel)
theorem forest : rootTrees target = case162Trees := by
  rw [rootTrees, ordered_map, roots_ok]
  simp only [case162Trees, List.map_nil, List.map_cons, tree17, tree35, tree53, tree71]
theorem member : InTargetClassKLeThree target := by
  apply classOfChecks target ((countAt target 2).symm.le.trans short_count.le) no_one
  apply motifs_of_rows nodes full (allowedOfRow none roots_ok root_dots (by decide))
  simp only [nodes, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨bound17, bound16, bound15, bound14, bound13, bound12, bound3, bound2, bound1, bound0, bound7, bound6, bound5, bound4, bound11, bound10, bound9, bound8, bound35, bound34, bound33, bound32, bound31, bound30, bound21, bound20, bound19, bound18, bound25, bound24, bound23, bound22, bound29, bound28, bound27, bound26, bound53, bound52, bound51, bound50, bound49, bound48, bound39, bound38, bound37, bound36, bound43, bound42, bound41, bound40, bound47, bound46, bound45, bound44, bound71, bound70, bound69, bound58, bound57, bound56, bound55, bound54, bound63, bound62, bound61, bound60, bound59, bound68, bound67, bound66, bound65, bound64, fun _ => trivial⟩

end RNA.Mod8.Concrete.Case162
