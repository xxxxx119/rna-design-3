# RNA-DESIGN-3 — 長さ2のヘリックスが3本以下の場合の設計可能性

[English](README.md) · [英語論文PDF](paper/paper.pdf) · [証明の説明](paper/paper.md) · [再現手順](REPRODUCING.md) · [AI利用の開示](AI_DISCLOSURE.md)

**公開著者名：** xxxxx119（所属表記なし）  
**版：** public-v1 · **公開日：** 2026-12-01  
**DOI：** [10.5281/zenodo.24705571](https://doi.org/10.5281/zenodo.24705571)  
**GitHub：** <https://github.com/xxxxx119/rna-design-3>

指定した組合せモデルにおいて、**長さ2の極大ヘリックスが3本以下の対象クラスの一般一意設計可能性**を証明しました。さらに、対象クラス全体に一律に通用する proper 分離彩色の法の最小値が **8** であることを証明しました。3つの主定理は Lean による形式検証を完了しています。

## AIが関わった範囲

この成果は、xxxxx119 が研究方針と作業を指揮し、**AIによって数学的証明・計算証明書・Lean形式化を構築した研究**です。ChatGPT/GPT が数学的構成と計算証明書、Codex が Lean 形式化、別の ChatGPT/GPT と Claude のセッションがそれぞれに記載した監査を担当しました。AIは著者欄には載せず、利用したツールと役割を開示しています。詳細は [AI_DISCLOSURE.md](AI_DISCLOSURE.md) を参照してください。

## 証明した3つの定理

| 主張 | 内容 | Lean の公開宣言 |
| --- | --- | --- |
| A1 | 対象クラスの任意の構造に proper modulo-8 分離彩色が存在する。 | `RNA.atMostThreeShortHelices_modEightSeparated` |
| A2 | 対象クラスの任意の構造が一意に設計できる。 | `RNA.atMostThreeShortHelixDesignability` |
| B | 対象クラス全体に普遍的に通用する正の法の最小値は8である。 | `RNA.minimumUniversalModulusEight` |

3定理の推移的な依存公理は、いずれも `propext`、`Classical.choice`、`Quot.sound` です。未証明の補題、独自の公理、`sorry`、`native_decide` に依存していません。

## 対象モデルと条件

A・C・G・U の4文字を使い、許す塩基対は A–U と G–C およびそれらの逆向きです。構造は全配列上の非交差部分マッチングで、隣接した位置も対にできます。エネルギーは塩基対数の負とします。

対象クラス `RNA.InTargetClassKLeThree` の条件は次のとおりです。

1. 長さが正確に2の**極大ヘリックス**が3本以下。
2. 長さ1の極大ヘリックスがない。
3. 長さ2以外の極大ヘリックスは長さ3以上。
4. 禁止モチーフ m5 を含まない。
5. 禁止モチーフ m3• を含まない。

**長いヘリックスの数・長さ・深さ・配置には上限がありません。** 一意設計の競合相手は、同じ全配列に適合するすべての非交差構造です。競合側には、標的のヘリックス条件を課しません。

これは組合せモデルについての定理です。熱力学的なエネルギー、偽結び目、現実の三次元構造を扱う定理ではありません。

## 有限検査が任意の構造を覆う理由

正方向の証明書は、短ヘリックス数0・1・2・3に対応する **3・4・4・4、計15個の下界状態**と、平行移動について閉じた **22個のパレット**を使います。終端の多重集合265件、閉包包含2,261件、根の受理699件を検査します。699件には空の根と全非対合の根を含みます。

Leanでは、この有限検査とともに、元のRNA構造の文法による被覆、同じパレットを共有した子の合成、構造に関する帰納、元の色とレベルへの復帰を証明しています。同色の対を8個追加する延長により、長さ3～10の検査から任意の長さ3以上を扱います。彩色から一意設計への最後の接続には、固定した上流の定理を使います。

法の最小性は、法1に15塩基、法2～6の各法に162塩基、法7に137塩基の反例を使って証明しています。法7では全128パレットを検査しています。否定判定の動的計画法には、実際の彩色があれば必ず受理されるという向きの保証があります。これらは各法の分離彩色に対する反例で、設計可能性に対する反例ではありません。

## 検証と再現

Windowsでの元のビルドと、別に行ったLinuxでのビルドが成功しました。Linuxの検査では、プロジェクトのコンパイル済みファイルがない状態から、新規66モジュールを明示してビルドし、終了コード0を確認しています。Lean本体とMathlibは固定版の公式バイナリ・依存キャッシュを使用しています。

`formal/` に移動して、次を実行します。

```sh
lake exe cache get
lake build RNA +RNA.AtMostThree.Designability +RNA.AtMostThree.Minimum
lake env lean tools/check_statements.lean
python3 tools/audit_declarations.py RNA.AtMostThree.Minimum RNA.atMostThreeShortHelices_modEightSeparated RNA.atMostThreeShortHelixDesignability RNA.minimumUniversalModulusEight
lake env lean ../tools/IndependentModelAudit.lean
```

上流の既定ターゲットを保存しているため、**`lake build` だけでは新しい3定理を検査したことになりません。** 詳細は [REPRODUCING.md](REPRODUCING.md) にあります。

## 先行研究への帰属

基盤は Ashutosh S. Jogalekar の [*Designability of RNA Targets with Up to Two Length-2 Helices*](https://arxiv.org/abs/2608.25194) と、その [公開リポジトリ](https://github.com/ajogalekar/rna-at-most-two-short-helices) です。固定コミットは `bf7541f36d03d935f44745d4fc0a2ffc5f5e20be`。上流173ファイルを変更せず `formal/` 以下に保存しています。

`formal/README.md`、`formal/CITATION.cff`、`formal/.zenodo.json`、`formal/paper/` は、元の「2本以下」の成果を記述しています。今回の「3本以下」の公開物は、リポジトリ直下の説明・引用情報と `paper/` です。既存の分離彩色法・十分条件の出典は論文と [UPSTREAM.md](UPSTREAM.md) に記載しています。

## 公開時点の状態と権利

指定したモデルと対象条件の下で、未証明の補題や追加仮説を残さず形式証明を完了しています。人間の専門家による独立査読は未了です。網羅的な優先権調査を完了したとは主張していません。

上流のライセンスと著作権表示を保持しています。新規成果について追加の利用許諾は付与していません。[RIGHTS.md](RIGHTS.md) を参照してください。公開ログでは個人環境の作業ディレクトリ名を中立的な表記に置換し、変更箇所と前後のハッシュを記録しています。Leanソースは変更していません。
