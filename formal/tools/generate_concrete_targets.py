"""Emit arc literals and Lean proof candidates for the three decoded inputs."""
from generate_negative_trees import MODULES, read_trees


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def generate(n, dbn, names):
    rows = []
    frames = [[None, False, []]]
    for pos, symbol in enumerate(dbn):
        if symbol == "(":
            frames.append([pos, False, []])
        elif symbol == ".":
            frames[-1][1] = True
        else:
            left, dots, children = frames.pop()
            signature = dots, tuple(rows[i][4] for i in children)
            frames[-1][2].append(len(rows))
            rows.append((left, pos, dots, children, names[signature]))
    roots = frames[0][2]
    namespace = f"RNA.Mod8.Concrete.Case{n}"
    header = ["import RNA.AtMostThree.Concrete", "import RNA.AtMostThree.NegativeTrees"]
    opts = ["set_option maxHeartbeats 0", "set_option maxRecDepth 100000"]
    lines = [*header, "", "-- Generated from the fixed dot-bracket input.", f"namespace {namespace}", *opts, ""]
    for i, (a, b, *_) in enumerate(rows):
        lines.append(f"def a{i} : Arc {n} := ⟨{a}, {b}, by decide⟩")
    lines += ["", f"def arcs : List (Arc {n}) := " + lean_list(f"a{i}" for i in range(len(rows))),
              f"theorem decoded : case{n}DBN.length = {n} ∧ decode case{n}DBN =",
              "    some (arcs.map fun a => (a.left.val, a.right.val)) := by decide +kernel",
              f"def target : SecondaryStructure {n} := targetOfList arcs (by decide +kernel)",
              f"theorem pair_count : pairCount target = {len(rows)} := by decide +kernel",
              "theorem short_count : shortHelixCount target = 3 := (countAt target 2).trans (by decide +kernel)",
              "theorem no_one : (headsAt target 1).card = 0 := by decide +kernel"]
    for i in range(len(rows)):
        lines.append(f"def p{i} : PairedNode target := ⟨a{i}, "
                     f"List.mem_toFinset.mpr (List.get_mem arcs ⟨{i}, by decide⟩)⟩")
    if n == 137:
        lines += ["theorem helix_count : (maximalHelices target).card = 20 :=",
                  "  (countAll target).trans (by decide +kernel)"]
    lines += ["", f"end {namespace}", ""]
    (MODULES / f"Concrete{n}.lean").write_bytes("\n".join(lines).encode())
    order = sorted(range(len(rows)), key=lambda i: rows[i][0])
    owners = []
    for pos in range(n):
        candidates = [i for i in order if rows[i][0] < pos < rows[i][1]]
        owners.append("some p" + str(candidates[-1]) if candidates else "none")
    lines = [f"import RNA.AtMostThree.Concrete{n}",
             "import RNA.AtMostThree.ConcreteRows", "import RNA.AtMostThree.ConcreteOrder",
             "", f"namespace {namespace}", *opts, "",
             "private def nodes : List (PairedNode target) := " + lean_list(f"p{i}" for i in order),
             "private theorem full : ∀ a, a ∈ nodes := coverNodes nodes (by decide +kernel)",
             "private theorem sorted : nodes.Pairwise (· < ·) := by",
             "  change nodes.Pairwise (fun a b => a.val.left < b.val.left)",
             "  decide +kernel",
             f"private def table (i : Fin {n}) : PairedOrRootNode target :=",
             "  (#" + lean_list(owners) + ")[i.val]?.join",
             "private theorem paired_table : ∀ a ∈ nodes, rowParent nodes (table a.val.left) (.inl a) := by decide +kernel",
             "private theorem pairs_ok (p : PairedNode target) : parent target (.inl p) = table p.val.left :=",
             "  parent_of_row full (paired_table p (full p))",
             f"private theorem dot_table : ∀ i : Fin {n}, if h : ¬ target.positionPaired i then",
             "    rowParent nodes (table i) (.inr ⟨i, h⟩) else True := by decide +kernel",
             "private theorem dots_ok (u : UnpairedPosition target) : parent target (.inr u) = table u.val := by",
             "  apply parent_of_row full", "  simpa only [dite_eq_left u.property] using dot_table u.val", ""]
    for i, (a, b, dots, kids, tree_id) in enumerate(rows):
        kids_expr = lean_list(f"p{j}" for j in kids)
        lines += [f"private theorem kids{i} : orderedPairedChildren target (some p{i}) = {kids_expr} :=",
                  f"  (ordered_row_of_list nodes full sorted table pairs_ok (some p{i})).trans (by decide +kernel)",
                  f"private theorem dot{i} : decide (HasUnpairedChild target (some p{i})) = {str(dots).lower()} :=",
                  f"  (dotRowEq table dots_ok (some p{i})).trans (by decide +kernel)",
                  f"private theorem bound{i} : allowedAt (some p{i}) := allowedOfRow _ kids{i} dot{i} (by decide)",
                  f"private theorem tree{i} : nodeTree target p{i} = negativeTree{tree_id} := by",
                  f"  rw [pairTreeRow, kids{i}, dot{i}]",
                  f"  simp only [negativeTree{tree_id}, List.map_nil" + (", List.map_cons, " + ", ".join(f"tree{j}" for j in kids) if kids else "") + "]", ""]
    lines += [f"theorem root_dots : decide (HasUnpairedChild target none) = case{n}Dots :=",
              "  (dotRowEq table dots_ok none).trans (by decide +kernel)",
              "private theorem roots_ok : orderedPairedChildren target none = " + lean_list(f"p{j}" for j in roots) + " :=",
              "  (ordered_row_of_list nodes full sorted table pairs_ok none).trans (by decide +kernel)",
              f"theorem forest : rootTrees target = case{n}Trees := by",
              "  rw [rootTrees, ordered_map, roots_ok]",
              f"  simp only [case{n}Trees, List.map_nil, List.map_cons, " + ", ".join(f"tree{j}" for j in roots) + "]",
              "theorem member : InTargetClassKLeThree target := by",
              "  apply classOfChecks target ((countAt target 2).symm.le.trans short_count.le) no_one",
              "  apply motifs_of_rows nodes full (allowedOfRow none roots_ok root_dots (by decide))",
              "  simp only [nodes, List.forall_mem_cons, List.not_mem_nil, false_implies]",
              "  exact ⟨" + ", ".join(f"bound{i}" for i in order) + ", fun _ => trivial⟩",
              "", f"end {namespace}", ""]
    (MODULES / f"ConcreteTree{n}.lean").write_bytes("\n".join(lines).encode())


if __name__ == "__main__":
    names, cases = read_trees()
    for length, (dbn, _, _) in cases.items():
        generate(length, dbn, names)
