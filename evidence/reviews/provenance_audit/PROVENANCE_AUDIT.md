# RNA-DESIGN-3 Lean 配布物：出所・再生成の独立監査

監査日：2026-12-01。対象は新添付 `RNA_DESIGN_3_LEAN_VERIFIED.zip`。
この担当範囲では Lean の再ビルドを実施していない。Lean kernel の実行と
公開定理の依存公理の再取得は別担当であり、本報告の PASS と区別する。

## 結論

配布物の出所、元の証明書との一致、生成 Lean ソースの再現性は確認できた。
上流の既存ソースが差し替えられている形跡も、新規 Lean ソースに未証明の
公理や kernel 検査の迂回を導入するトークンも見つからなかった。

| 検査 | 結果 |
|---|---|
| 添付 ZIP と展開後のファイル | 311 ファイル、全 bytes 一致 |
| 外側 `SHA256SUMS.txt` | 310 エントリ、全件一致 |
| 固定上流 commit と配布内ソース | 173 regular files の Git blob SHA-1 と size が全件一致 |
| 既存 RECONCILED ZIP、埋込 MOD8 ZIP、3 JSON | 以前の作業成果と全 bytes 一致 |
| 5 生成スクリプトによる Lean ソース再生成 | 48 ファイル、全 bytes 一致 |
| 配布された source-integrity の新規ソース hash | 66 Lean modules、全件一致 |
| build pin の hash | `lean-toolchain`、`lakefile.toml`、`lake-manifest.json` の 3 件一致 |
| コメント等を除いた Lean トークンスキャン | 新規 66 modules に危険語なし。上流の `run_cmd` 1 件を別途読んで問題なしと判断 |

元の `incoming` は変更していない。生成確認には別の
`provenance_audit/workcopy/formal` を使用し、その中でも生成器は独立した
temporary project に出力する。確認後、workcopy の 251 ファイルすべてが
incoming の対応ファイルと同じであることを再確認した。

## 1. 添付ファイルと SHA-256 manifest

今回の添付 ZIP の SHA-256 は次の値である。

```text
a820e270fcc2c7fd217b589e5c7cbb31da86da579c070a711ec05fccc6c50b7a
```

ZIP の 311 ファイルを読み出し、展開後の各ファイルと直接比較した。
重複した entry 名、絶対パス、`..` を含むパス、symlink はなかった。
この監査では ZIP の entry を再展開せず、メモリ上で比較した。

`SHA256SUMS.txt` の 310 エントリは別の Python 実装で全件照合した。
manifest の未記載ファイルは manifest 自身だけである。
各ファイルの証拠は `input_and_manifest_audit.json` に記録した。

## 2. 元の研究成果との入力の鎖

以下をファイル名の一致だけでなく、実データの bytes と SHA-256 で照合した。

| 入力 | SHA-256 |
|---|---|
| `RNA_DESIGN_3_RECONCILED_20261130.zip` | `ce0445cbe1d2192cd0f4300d0fd035e47c7d0b15b617226f625fca153d10cbe4` |
| `m8_22_palette_certificate.json` | `3c0972173a19a99969de4fcd9afcb29f307298cc36a98eff95dae97de0dc172a` |
| `m8_22_palette_transition_certificate.json` | `7702df75b55c42c242d74d6c8b8e032a30f32f28ece417d97ca46b23c0af3731` |
| `counterexamples_minimal_modulus_8.json` | `e172066fbbe2b928f03cd35f4eac961e64071c60563874e2f20377f089ac07ba` |

配布 `formal/input/` の RECONCILED ZIP は、2026-11-30 に作成した以前の
workspace の ZIP と同一だった。その ZIP 内の MOD8 source bundle も、
以前の MOD8 ZIP と同一だった。MOD8 ZIP 内の 2 個の有限証明書 JSON は、
配布 input、および `rna_design3_stage2/constructive/` の旧ファイルと同一。
否定例の JSON も、RECONCILED ZIP 内の entry、配布 input、および
`rna_design3_stage3/mod7/` の旧ファイルと同一だった。

したがって、今回 Lean に渡された有限表と否定例は、以前に検算した入力を
別のデータへ置き換えたものではない。この確認は、その入力を Lean 上の
意味論へ正しく接続していることの証明とは別である。

## 3. 173 上流ファイルの独立照合

GitHub connector から、次の固定 commit の recursive Git tree を直接取得した。

```text
repository: ajogalekar/rna-at-most-two-short-helices
commit: bf7541f36d03d935f44745d4fc0a2ffc5f5e20be
```

取得 URL：
https://api.github.com/repos/ajogalekar/rna-at-most-two-short-helices/git/trees/bf7541f36d03d935f44745d4fc0a2ffc5f5e20be?recursive=1

応答の `truncated` は false、regular blob は 173 個だった。
GitHub が返した各 blob SHA に対して、配布内の対応ファイルの bytes から

```text
SHA1("blob " + decimal_byte_length + NUL + file_bytes)
```

を独立に計算した。173 個すべてで Git blob SHA-1 と size が一致した。
配布の source-integrity 報告を単に信頼した照合ではなく、公開 GitHub metadata
を基準にした再計算である。取得記録は `upstream_tree_metadata.json`、
全比較結果は `upstream_blob_audit.json` に保存した。

配布 `formal` は合計 251 ファイルで、上流に対する追加は 78 paths。
そのうち 66 が `RNA/AtMostThree/` の新規 Lean modules である。
上流側のソース、README、ビルド pin、論文資料等を変更したファイルはなかった。

**再ビルドでは新規モジュールを明示する必要がある。** `RNA.lean` と
`lakefile.toml` も上流のままなので、default target の `lake build` 単独は
新しい定理を検査した証拠にならない。添付の再現手順は、この点を正しく
扱っている。

```sh
lake build RNA +RNA.AtMostThree.Designability +RNA.AtMostThree.Minimum
```

## 4. 生成器を読み、別コピーで 48 ファイルを再生成

実行前に以下の 6 スクリプトを全て読んだ。

- `tools/verify_generation.py`
- `tools/generate_finite_data.py`
- `tools/generate_finite_rows.py`
- `tools/generate_negative_trees.py`
- `tools/generate_negative_cases.py`
- `tools/generate_concrete_targets.py`

生成器の操作は、固定 JSON の読み出し、通常の整数演算・配列操作、指定した
ローカル Lean ファイルの出力である。ネットワークアクセス、shell 経由の
任意コマンド実行、外部の追加プログラムの取得はなかった。
検証スクリプトは ZIP を展開せずに特定 entry の bytes を取り出し、
既知 SHA と配布 input を照合し、生成器を `sys.executable` に引数リストで
渡している。作業場所は新規 temporary directory に限定される。

別コピーの `formal` で実行した命令は次のとおり。

```sh
python -B tools/verify_generation.py \
  --archive input/RNA_DESIGN_3_RECONCILED_20261130.zip \
  --report ../../regeneration_result.json --scratch ..
```

結果は 48 ファイルすべて byte-for-byte 一致、終了コード 0 だった。
今回は Python 3.12.14、添付ログは Python 3.14.2 だが、生成結果は変わらなかった。
再生成した各ファイルの hash とサイズは、添付 `evidence/generation.json`
の記録とも全件一致した。

48 ファイルは、有限表関連 33、否定例関連 9、具体的 target/tree 関連 6。
この再生成結果は「同じ入力から同じ Lean proof candidates を作れる」ことを
確認する。生成 Python を証明 oracle と見なしてよい、という主張ではない。
生成された inclusion、lookup、具体的構造の各命題は、別途 Lean が検査する
必要がある。

証拠は `regeneration_result.json` と `regeneration_independent_summary.json`。

## 5. コメントと実コードを区別した Lean スキャン

全 134 Lean ファイルについて、入れ子の `/- ... -/` コメント、`--` コメント、
文字列・文字リテラルを空白化し、元の行番号を保ってからスキャンした。
これは Lean の完全な構文解析ではなく、危険な構文を見逃していないかを調べる
ソースレベルの補助検査である。

`sorry`、`sorryAx`、`admit`、独自 `axiom` 宣言、`unsafe`、`partial`、
`native_decide`、`ofReduceBool`、`ofReduceNat`、`skipKernelTC`、
`implemented_by`、`extern`、公理追加や宣言追加、独自 macro/elab 等を調べた。
コメントを含む生テキストでは `partial` 25、`axiom` 1、`constant` 1 が出たが、
これらは実コードではなかった。

実コードの要確認箇所は、上流 `RNA/AtMostTwoShort/Examples.lean` の
`run_cmd` 1 件だけだった。内容を読むと、当該モジュールの宣言名を
`Lean.LibrarySuggestions.nameDenyListExt` に登録する処理であり、
定数、公理、証明を追加せず、kernel 検査も無効化しない。このファイルも
上流の Git blob と同一だった。新規 AtMostThree 66 modules の該当箇所はゼロ。

全ソースに現れる `set_option` は `autoImplicit false`、`maxHeartbeats`、
`maxRecDepth` だけだった。後二者は計算資源の上限設定であり、
`maxHeartbeats 0` は無制限の計算を許すが、kernel 検査を省略する指定ではない。
新規 modules には通常の `decide` が 9,227 箇所、そのうち明示的な
`decide +kernel` が 1,617 箇所あった。件数だけで健全性を主張しているわけではない。

生のスキャン結果 `lean_source_scan.json` は、実コードの `run_cmd` を隠さず
`REVIEW_REQUIRED` と記録している。その 1 件を読んで解決した結論は
`lean_source_scan_review.json` の `PASS_AFTER_MANUAL_REVIEW` に分けて保存した。

## 6. この監査で閉じた点と、別担当に残る点

今回閉じたのは、配布物と既存成果の入力の同一性、公開上流とのソースの同一性、
Lean ソース生成の再現性、ソース上の危険な proof mechanism のスクリーニング。
これらの検査だけでは、公開定理の型が意図した主張そのものであることや、
その証明が実際に kernel を通ることまでは証明しない。

Lean のソースからの再ビルド、公開定理の全引数を含む型、推移的な公理集合、
形式定義と研究対象との対応を、別担当の結果と合わせて判断する必要がある。
添付ログの PASS と、今回の環境での Lean 再実行の PASS は区別する。
