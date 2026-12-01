# 主張 B：最小普遍法 8 の静的独立監査

監査日：2026-12-01

## 判定と検証範囲

**静的監査では、主張 B の論理接続・量化・具体的負例の同一性に重大な欠落は見つからなかった。**
特に、負例を限定したパレットだけで検査する誤り、DP の包含方向の逆転、
元の RNA 構造から抽象木への接続漏れは確認されなかった。

本監査では Lean を実行していない。コンパイル成功、kernel による再検証成功、
依存公理の実出力については判定していない。ソースに書かれた証明の意味と、
具体的な文字列・端点・親表・木の定数を独立に照合した結果である。
正の普遍保証 P(8) の証明全体は別担当の主張 A 監査に委ね、ここでは
`Minimum.lean` がその定理を同じ対象クラスで引用していることを確認した。

原添付ファイルは編集していない。以下の行番号は
`incoming/formal/RNA/AtMostThree/` 内の原ファイルを基準とする。

## 1. 最終定理の量化

`Minimum.lean:11–13` の `UniversalModuloSeparated m` は、任意の自然数 n と
任意の **元の `SecondaryStructure n`** を量化し、
`InTargetClassKLeThree T` の下で `Coloring T`、`ProperColoring`、
`ModuloSeparated m` が存在するという命題である。

`TargetClass.lean:9–13` は、極大長さ 2 ヘリックスが 3 個以下、
極大長さ 1 ヘリックスなし、それ以外の極大ヘリックスは長さ 3 以上、
M5/M3Dot なしを要求している。長いヘリックスの個数・長さ・深さの上限を
追加していない。`shortHelixCount` は既存モジュールの
`maximalHelicesOfLength T 2` の個数であり、連続した対の任意の部分列を数えていない。

`Minimum.lean:28–41` の `minimumUniversalModulusEight` は、正確に

\[
P(8)\;\land\;\forall m\in\mathbb N,\quad 1\le m<8\Longrightarrow\neg P(m)
\]

を述べる。したがって「全 C3 標的に一律に使える最小の正整数の法が 8」という
主張に十分である。m=0 は最小性の対象外であり、各標的の最小法がすべて 8、
あるいは反例の塩基数が最小、という主張ではない。

## 2. 元の具体的標的との同一性と C3 への所属

### 形式的な接続

- `Concrete.lean:5–15` は通常のスタックによる dot-bracket デコードを定義する。
- `Concrete.lean:31–49` は実際の端点リストから元の `SecondaryStructure` を作り、
  部分マッチングと非交差性を証明する。
- `Concrete15.lean:17–22`、`Concrete137.lean:71–76`、対応する `Concrete162.lean` は、
  文字列・端点リストの一致、対数、short count、長さ 1 ヘリックスの不存在を述べる。
- `ConcreteRows.lean:7–34` は候補ノードリストの完全性と、実際の最小包含親との一致を接続する。
- 同 `43–54` は各 dot flag を実際の未対合子の存在と同値にし、
  同 `59–76` は子数に非仮想対ノードの incoming incidence 1 を加えた
  正しい paired degree から motif-free を導く。
- `ConcreteOrder.lean:7–20` は親表の行から **順序を保つ** 実際の子リストへの一致を証明する。
- `ConcreteTree15.lean:79–90`、`ConcreteTree162.lean:673–684`、
  `ConcreteTree137.lean:565–576` の `root_dots`、`forest`、`member` が、
  DP 用の具体的木と元標的の木、および C3 所属を結び付ける。

`Concrete.lean:84–96` の `classOfChecks` は長さ 1 の不存在と short count から
同じ `InTargetClassKLeThree` を導く。有限の別クラスに所属するだけの証明ではない。

### 独立した静的データ照合

新規の `check_static_target_identity.py` で、供給された Lean/Python を実行せず、
ソースの定数だけを読み取った。DBN は前回の
`RNA_DESIGN_3_RECONCILED_20261130/mod7/counterexamples_minimal_modulus_8.json`
の文字列と完全一致した。

| 元標的 | 塩基対 | 未対合 | 長さ 2 の極大ヘリックス | 長い極大ヘリックス | C3 |
| --- | ---: | ---: | ---: | ---: | --- |
| 15 nt | 6 | 3 | 3 | 0 | 成立 |
| 162 nt | 72 | 18 | 3 | 19 | 成立 |
| 137 nt | 60 | 17 | 3 | 17 | 成立 |

全 138 対について、端点リスト、対の親、dot の親、順序付き子リスト、
dot flag、各 `nodeTree` の定数、根の森を、独立スタック解析と照合した。
すべて一致した。極大ヘリックス長と degree 条件も端点から別途確認した。

これは Lean の証明チェックではなく、具体的定数の静的データ検算である。
詳細と原ファイルの SHA-256 は `static_target_identity.json` に記録した。

## 3. 実彩色から DP への必要条件の橋

`NegativeDPSemantics.lean:7–8` の `advance` は黒 +1、白 -1、灰 0 を法 m で扱う。
`PairOK` と `ForestOK` は、各子で **同じ global U** を保ちながら
絶対剰余レベルだけを更新する。`RootOK` は根の entry residue を 0 とする。

`NegativeBridge.lean:52–82` は、負の整数レベルも含む `Int` の剰余を Nat に変換し、
m>0 の下で範囲および advance との整合性を証明している。

同 `84–98` の `maskOf` と `mask_spec` は、彩色に現れる実際の未対合レベルの
剰余集合を m ビットで表し、その値が **`Fin (2^m)`** に入ることを示す。
既定のパレットを選ぶのではなく、どの実彩色に対してもその占有剰余集合を取る。

同 `109–140` の `pair_ok` は、元の `ProperColoring` と `ModuloSeparated` から
全ての実対ノードの `PairOK` を、木に関する再帰で導く。
同 `144–157` の `rootOK_of_coloring` は最終的に

\[
\text{実際の proper modulo-m 分離彩色}
\Longrightarrow \exists U<2^m,\ \mathrm{RootOK}(m,U,\ldots)
\]

を証明する。必要条件の向きは負例を得るために正しい。

## 4. 全 U と全局所色の被覆

`NegativeDP.lean:13–14` の `Upper` は **全 `U < 2^m`、全 `z < m`、全 3 色**を量化する。
法 1–7 で U はそれぞれ 2、4、8、16、32、64、128 通りとなる。
22 パレットや代表軌道への制限は一切ない。

`allMasks`（同 `21–24`）は下位 `2^m` ビットをすべて立てる。
ここでビット位置 U が剰余集合のマスク値 U を表すため、
「m 個だけのビット」ではなく「2^m 個の集合のためのビット」を扱っている。

`selectMasks` と `allowed`（同 `26–57`）は灰・dot の要求を同じ U のビットで評価する。
`joint`（同 `59–73`）は子の可能集合を同一 U の下で交差させる。
`all_choices`（同 `81–85`）は任意の局所子色リストが
`headChoices` に含まれることを証明し、`same_length` が子数との一致を保証する。
したがって生成された色リストだけを根拠なく完全と仮定していない。

## 5. DP 上界の向きと負例の結論

`Upper` の向きは

\[
\mathrm{PairOK}(m,U,z,t,c)\Longrightarrow
\text{table}[3z+c]\text{ のビット }U\text{ が true}
\]

である。表が本当の可能状態より大きくてもよい **上界** であり、
表に存在する状態だけを成功例として示す下界ではない。

`checkNode`（`NegativeDP.lean:87–94`）は各局所色配置の possible 集合が出力表に
包含されることを確認する。`checked_pair`（同 `96–110`）は子の上界から親の上界を導く。
表の過剰受理は否定証明を難しくするだけで、実際の彩色を誤って除外する方向には働かない。

`checkRoot`（同 `112–114`）は全 proper な根の色配置について、
dot 条件と子の上界の共通部分が空であることを確認する。
`checked_root`（同 `116–125`）はそれから
`∀ U, U < 2^m → ¬ RootOK ...` を導く。

従って、DP の完全な「受理⇔実彩色」の同値定理は必要ない。
**実彩色を全て含む方向**と、上界が空という証明で十分であり、
今回のソースはまさにその向きを実装している。

## 6. 法 1–7 の各否定と最終接続

| 法 | 根受理の否定定理 | 対象 |
| --- | --- | --- |
| 1 | `NegativeMod1.lean:22–24` `rejectMod1` | Case15 |
| 2 | `NegativeMod2.lean:102–104` `rejectMod2` | Case162 |
| 3 | `NegativeMod3.lean:117–119` `rejectMod3` | Case162 |
| 4 | `NegativeMod4.lean:132–134` `rejectMod4` | Case162 |
| 5 | `NegativeMod5.lean:147–149` `rejectMod5` | Case162 |
| 6 | `NegativeMod6.lean:162–164` `rejectMod6` | Case162 |
| 7 | `NegativeMod7.lean:276–278` `rejectMod7` | Case137 |

各ファイルは子の `Upper` から `checked_pair` を順に適用し、最後に
`checked_root` を適用する。計算部分はソース上 `by decide +kernel` であり、
外部 Python の結果を公理として取り込んだ形式にはなっていない。

`Minimum.lean:17–26` の `obstruct` は `member` を使って普遍命題を具体標的へ適用し、
得られる実彩色から `rootOK_of_coloring`、`root_dots`、`forest` を経由して
各 `rejectMod` と矛盾させる。m=1 も `0<m` の下で通常の定理として処理されている。

同 `31–41` は既存の正の法 8 定理と、1–7 の有限場合分けをまとめる。
この B 側接続に、「法が大きくなれば必ず成功する」といった誤った単調性仮定はない。

## 残る確認事項

今回の対象および `AtMostThree` 内で、`sorry`、`admit`、追加 `axiom`、
`native_decide`、`unsafe`、`implemented_by`、`skipKernel` 等はソース検索で見つからなかった。
ただしこれは実際の `#print axioms` の代用ではない。

最終的に必要なのは、指定 toolchain と依存関係でのクリーンな Lean ビルド、
最終定理の依存公理確認、および正の P(8) 側の監査である。
それらの実施結果と、本メモの静的監査結果は区別して報告する必要がある。

**B 側で修正を要求する具体的な論理上の問題は見つからなかった。**
