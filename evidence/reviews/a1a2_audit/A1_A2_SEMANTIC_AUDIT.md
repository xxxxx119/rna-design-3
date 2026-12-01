# A1 / A2 の独立した意味論監査

監査日：2026-12-01。対象：`RNA_DESIGN_3_LEAN_VERIFIED.zip` から展開された `incoming/formal` のソース。担当：`finite_state_audit`。元の展開物は変更していない。

## 判定

**読んだ範囲では、A1 / A2 の定理の意味または数学的接続に、結論を阻む問題は見つからなかった。** 最終定理は、元の matching ベースの `SecondaryStructure` から出発して、元の `Coloring` / `ProperColoring` と、元の全競合に対する `UniqueDesigns` へ実際に接続している。別に定義した木言語内だけの結論や、有限サイズの例だけの結論に置き換わっていない。

これは **ソースの静的な意味論監査** である。本担当は Lean を実行しておらず、同梱された PASS / axiom ログを独立したカーネル検証として扱っていない。新しいビルドと `#print axioms` の再実行は別担当の検証事項である。

## 1. 実際に宣言されている命題

`RNA/AtMostThree/Designability.lean` の A1 は、任意の自然数 `n` と任意の `T : SecondaryStructure n` に対して、`InTargetClassKLeThree T` ならば

```lean
∃ χ : Coloring T, ProperColoring χ ∧ ModuloSeparated 8 χ
```

を結論する。A2 は同じ対象について

```lean
∃ w : Sequence n, UniqueDesigns w T
```

を結論する。定理引数に、有限証明書の正しさ、構造サイズの上限、追加の彩色可能性、長いヘリックスの個数制限などはない。`finiteClosure` と `finiteRoots` は定理内で供給される。

`tools/check_statements.lean` にも元の型を明示した量化式との照合がある。ただし、この監査でそのファイルを実行したわけではない。

## 2. 元の対象クラスが狭められていないか

### 二次構造と競合

`RNA/Structure.lean` の `SecondaryStructure n` は、全順序付き位置 `Fin n` 上の正規化された arc の有限集合に、partial matching と noncrossing の証明を付けた型である。構築文法による制限や最小ヘアピン長は定義にない。隣接位置の対も許される。

`RNA/Alphabet.lean` の `Compatible` は A–U、U–A、C–G、G–C の厳密な Watson–Crick 相補性である。G–U は含まれない。

`UniqueDesigns w T` は、対象との compatibility に加えて、**同じ全配列上の任意の** `S : SecondaryStructure n` について、`S` が compatible かつ `S ≠ T` なら `pairCount S < pairCount T` と要求する。競合に motif-free、長さ制限、短いヘリックス数の制限、同じ未対合位置などを課していない。

### ヘリックスと短いヘリックス数

`RNA/Helix.lean` の `Arc.StackOffset` は端点が `(i+k,j-k)` となる正確な連続スタックを表す。`IsMaximalHelixRun` は正の長さ、全 offset の存在、および外側・内側へ延長できないことを要求する。したがって、任意に分割した部分スタックを「ヘリックス」と数えてはいない。

`MaximalHelix` は `Fin (n+1)` の長さ descriptor を使うが、`exists_maximalHelix_iff_run` と `isMaximalHelixRun_length_le` が自然数長の元の最大 run との対応を与える。これは各有限構造に自明な長さ上限であり、定理全体の `n` に固定上限を課すものではない。

`RNA/AtMostTwoShort/TargetClass.lean` の `shortHelixCount` は、全 maximal helices のうち正確に長さ 2 のものの有限集合の cardinality である。A1 / A2 の `InTargetClassKLeThree` はこの global count を `≤ 3` とする。長さ 1 を除外し、長さ 2 でない全 maximal helices は長さ 3 以上とする。後者と positivity の下で no-length-one 節は冗長であり、意図しない追加条件ではない。

長いヘリックスの本数、深さ、長さ、配置には追加制約がない。

### Motif と root の次数

`RNA/IntervalTree.lean` の `pairedDegree` は、virtual root で `d`、**root 直下を含む全 paired node で `1+d`** である。ここで `d` は paired children の数である。

`HasM5` はこの次数が 4 を超える node の存在、`HasM3Dot` は直接の未対合 child を持ち次数が 2 を超える node の存在である。このため、dot を持つ nonroot loop の paired children は高々 1、dot を持つ root の paired children は高々 2 となる。root を nonroot と同じ規則で誤って狭める定義にはなっていない。

空構造、全位置未対合の構造、および `n = 0` は定理の量化から除かれていない。

## 3. 有限文法が全対象を覆う接続

`AtMostThree/Structure.lean` の `nodeTree` は各実際の paired node について、`orderedPairedChild` の全 slot を列挙する。元の順序付き paired children は finite set の sort と get で定義され、membership、完全な逆 index、injectivity の補題がある。構造の枝を一部だけ抽出する処理ではない。

Boolean の dot flag は `HasUnpairedChild` の存在判定である。未対合位置の個数や子間の配置を捨てることは、今回の彩色条件では安全である。元の `unpairedLevel` はその位置の親 loop の `interfaceLevel` であり、同じ loop に直接付く全未対合位置が同じレベルを持つためである。最終的な配列や競合から未対合位置を削除しているわけではない。

`nodeTree_head` は各最大ヘリックスを、`H.length-1` 個の dot-free unary stack と terminal node に分解する。元の `maximalHelix_consecutive_tree_shape` と、正確な stacked pair と unique paired child / no dot の同値が用いられる。

terminal の全 shape は次の通りである。

| paired children | direct dot |
|---:|---|
| 0 | なし、またはあり |
| 1 | あり |
| 2 | なし |
| 3 | なし |

1 子・dot なしは stack の内部であり maximal helix の terminal ではないことが、元の endpoint 補題により証明されている。root では dot なしで 0–4 子、dot ありで 0–2 子が覆われる。

`legal_nodeTree` は、`shortHelixSubtreeCount_decomposition` の正確な加法式により、子の全短数の和に「現在の helix の長さが 2 なら 1」を加える。root の資源数は `shortHelixCount_root_decomposition` によって元の global count と等しい。zero-short の子が親と同じ short count を持っても、再帰は **paired subtree の全 pair 数** が真に減少することを使って停止する。短数の減少を誤って帰納尺度にしてはいない。

## 4. 有限証明書から任意サイズ・任意長への接続

### Signature の向き

`Sig := Pal → Col → Prop`、`Pal := Fin 22`、`Col := Fin 3` である。`Below s t` は点ごとの含意 `s u c → t u c` であり、状態は実際の可能な彩色の **下界** として使われる。

`node_mono`、`root_mono`、`stacks_mono`、`helix_mono` の向きは正しい。子の下界 signature に存在する witness は、より多くの witness を持つ実際の子に移せる。`helix_lower_bound` / `grammar_coloring` はこれを構造帰納で適用する。

この成功証明には、15 個の証明書状態が実際の target の exact signature として実現可能であるという前提は不要である。また、22 palette で全可能彩色を完全分類したという前提も不要である。必要なのは、各実際の subtree に含まれる下界状態を帰納的に供給でき、根でそれらの下界から共通 witness を選べることである。

### 同じ palette を全枝で共有

`Node` は親 palette `u` と親色 `c` から、**全 sibling に同じ** `childPalette u c` を渡す。根の `Root` は一つの `u` と子色列を同時に存在量化する。

`StructurePorts.routedOfRootColoring` は各親で子列全体の witness を一度選んでから個々の child へ射影する。`routedState` が実際の一意な親に沿って定義されるため、同じ親の witness の不整合な選び直しで局所条件を接続しているわけではない。

`ColorTransfer.Routed.lookup` は、各 local palette が一つの根 palette を `interfaceLevel` だけ座標移動したものであることを証明する。これが、枝ごとの局所分離から全体の modulo 分離への必要な接続を担う。

### 任意の長いヘリックス

`helix_pad` は同じ色の head を 8 個加えることで `HelixSig h ≤ HelixSig (h+8)` を証明する。B / W は displacement が 8 の倍数、G は palette が変わらず同一 residue の gray 禁止条件を保つ。`same_capacity` が連続する同色 pair の properness を支える。

`representative_below` は任意の `h ≥ 3` を `3 + (h-3) % 8 ∈ [3,10]` に還元する。`closure_all_lengths` は長さ 2 だけ short cost を増やし、それ以外は長い helix として同じ資源数を保つ。有限長の実験結果を無根拠に全長へ拡張していない。

### 順序と coverage

`GrammarCoverage` は sorted な state ID 多重集合を検査するが、`aligned_perm` / `node_perm` / `helix_perm` / `root_perm` により元の任意の子順序へ戻す。duplicate IDs も `budgetTuples` で許される。

coverage checker は全 terminal shape、全 budget `≤ 3`、長さ 2–10 の必要な row を列挙する。root は全 root shape と budget を扱う。`TermEntry` 自体が exact cost と signature inclusion の証明を持ち、lookup の返す ID・dot・length と要求 row が等しいことを coverage checker が照合する。配列 lookup の default row によって不足 case を偽装できる構成ではない。

`Finite.finiteClosure` と `Finite.finiteRoots` は `closure_of_coverage` / `root_of_coverage` に `by decide +kernel` の証明を与える。生成された有限行の soundness 層 `FiniteCheck` は、bit の下界包含、同じ palette での子色 assignment、proper capacity を命題上の `Node` / `Root` に持ち上げる。

このソースには canonical terminal 265、helix row 2261、root 699 の count 定理もあるが、本担当はその計算を Lean で再実行していない。

## 5. 彩色と設計可能性の元モデルへの接続

`asColor` は 0/1/2 を元の black/white/grey に送る。`Routed.properColoring` は root と nonroot の全 exposed multiset の `(1,1,2)` capacity を元の `ProperColoring` に変換する。

レベルは整数のまま保持され、白による負のレベルは `Int` の Euclidean remainder で処理される。`Node` で gray の検査に入口 residue 0 を使い、元の `pairedLevel` が自分の delta を含むことは矛盾しない。gray の delta は 0 であり、`childPalette_gray` と `Routed.lookup` がこの対応を明示する。

`Routed.moduloSeparated` は任意の実際の gray paired node と任意の実際の未対合位置を取り、それらの residue が等しいと根 palette の同じ bit が false と true になるという矛盾を得る。未対合位置の全称量化が finite tree の dot flag に置き換えられたまま残ってはいない。

`ModuloSeparated.separated` は整数レベルの等しさなら同じ剰余になることだけを使う、正しい十分条件である。逆向きや必要条件とは主張しない。

A2 は元の `RNA/NoTie.lean` の `uniqueDesigns_sequenceOfProperSeparatedColoring` を直接適用する。同定理の proof body は、元の pair-count 上界と同点なら一致する定理を組み合わせている。`UniqueDesigns` の競合集合を途中で対象クラスに限定してはいない。

## 6. 仮定・信頼境界と未確認事項

`incoming/formal/RNA` 以下のソースを `axiom`、`sorry`、`admit`、`native_decide`、`implemented_by`、`unsafe` 等のキーワードで静的検索した。今回の検索結果に、当該手段による数学的仮定の導入はなかった（コメント中の axiom audit の説明だけが hit）。これは実行済みの推移的 `#print axioms` の代替ではない。

`Classical.choice` / `Classical.choose` は、既に存在が証明された有限 witness の選択に使われる。新しい RNA 命題を無証明で仮定する用途ではない。標準論理原理・Mathlib・Lean kernel まで含めた全体の再監査は本作業の範囲外である。

特に未確認なのは次の事項である。

- この環境での fresh Lean build、各 theorem の elaboration、および推移的 axiom 集合の再取得。
- 生成された数千の finite row と lookup 全体の手作業による逐一計算。soundness / coverage の一般層と生成 row の代表例は読んだが、全数値をここで再計算してはいない。
- upstream の全補題の proof body の逐語的再監査。元モデル、最大 helix、short count の分解、親・子順序、endpoint coverage、NoTie の接続は重点的に読んだ。
- 研究の先取権、文献上の新規性、最小普遍法 8 の否定側 A3/B、および最小反例サイズ。
- 生物学的エネルギーモデル、G–U pairing、正の minimum span、pseudoknot を許すモデルへの拡張。

## 7. 読解範囲

全文を読んだ中核：`AtMostThree/{TargetClass,Designability,Grammar,GrammarInduction,GrammarCoverage,Structure,StructurePorts,Ports,ColorTransfer,FiniteData,FiniteCheck,Finite}.lean`。

定義と該当 proof を重点的に読んだ upstream：`Alphabet.lean`、`Structure.lean`、`IntervalTree.lean`、`Coloring.lean`、`Motifs.lean`、`Helix.lean`、`Endpoint.lean`、`LocalAllocations.lean`、`HelixSubtree.lean`、`AtMostTwoShort/TargetClass.lean`、`AtMostTwoShort/ShortCount.lean`、`NoTie.lean`。

補足の代表箇所：`AtMostThree/FiniteTerm00.lean`、`FiniteRoot00.lean`、`FiniteLookup.lean`、`tools/check_statements.lean`。詳細な読解区分と source SHA-256 は同じディレクトリの `audited_source_manifest.json` に記録する。

**適切な報告表現：**「A1 / A2 の形式化の意味を独立に読み、元の対象クラス・全競合に対する設計可能性への接続を確認した。読んだ範囲で意味論上の欠落は見つからない。カーネルでの再検証の成否は別途明示する。」
