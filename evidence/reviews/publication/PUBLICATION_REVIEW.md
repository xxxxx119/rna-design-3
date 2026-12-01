# RNA-DESIGN-3 公開準備の独立レビュー

日付：2026-12-01  
対象：供給された Lean パッケージ、独立 Linux 監査パッケージ、その内部アーカイブ、公開用の構成案。  
操作範囲：読取りと `review/` 内への記録のみ。外部公開・書込み、原ソースの変更、再ビルドは行っていない。

## 判定

公開を妨げる認証情報の既知パターンは検出されなかった。
以下の構成・表示上の調整を行えば、研究成果と再現資料を、上流の権利表示と
検証範囲を保って公開する形にできる。

優先する調整は次の三つ。

1. **新成果の著者・題名・DOI・ライセンス範囲を、上流成果のメタデータと分ける。**
2. **上流 173 ファイルは `formal/` 内でバイト保持し、新成果の入口は repository root に置く。**
3. **新規 Windows ログの個人ホームパスを公開用コピーで置換する。
   それを内包する未加工の外側 ZIP は、そのまま公開添付しない。**

このレビューは、全ての文字列・バイナリに秘密情報が存在しないという保証でも、
包括的な法務判断でもない。具体的な同梱物のライセンス本文、実ファイル、
既存の来歴監査を根拠とする公開準備点検である。

## 1. 確認したライセンスと上流の権利表示

上流固定 commit は `bf7541f36d03d935f44745d4fc0a2ffc5f5e20be`。
`provenance_audit/upstream_blob_audit.json` は、この commit の通常ファイル
**173 blobs** が供給 `formal/` と一致すると記録している。
「173」はファイル数であり、LICENSE のバイト数ではない。

| 上流ファイル | 実内容・扱い |
| --- | --- |
| `formal/LICENSE` | Apache License 2.0 全文、11,358 bytes。原文を保持する。 |
| `formal/LICENSES.md` | Lean・ソフトウェア Apache-2.0、論文・文書 CC BY 4.0、STIX フォント固有ライセンスのパス別分割。 |
| `formal/LICENSES/CC-BY-4.0.txt` | 上流文書に適用される CC BY 4.0 の本文。 |
| `formal/paper/fonts/LICENSE.txt`、`formal/LICENSES/OFL-1.1.txt` | 同梱フォントのライセンス。フォントを同梱するなら一緒に保持する。 |
| `formal/NOTICE` | 該当ファイルなし。原 NOTICE を見落とした状態ではない。 |
| `formal/CITATION.cff`、`formal/.zenodo.json` | **元の at-most-two 論文**の著者、版 1.0.3、DOI `10.5281/zenodo.22101755`。新成果のメタデータとして流用しない。 |
| `formal/README.md` | 元の二短ヘリックス定理と上流の AI 開示・未人間査読状態を説明する文書。原文として保持する。 |

上流が指定する attribution は Ashutosh S. Jogalekar、
“Designability of RNA Targets with Up to Two Length-2 Helices”、
元の repository または使用版の DOI である。
公開版ではこの表示と固定 commit を残し、元の汎用 no-tie 定理および
区間木・極大ヘリックス基盤を再利用したことを明記する。

Apache-2.0 の同梱本文 §4 は、ライセンス本文の提供、変更ファイルへの変更表示、
関係する既存の権利・帰属表示の保持を規定している。
本案では上流 173 ファイルを変更しないため、これらの原表示をそのまま保存できる。
新たな `NOTICE` は新成果と上流の関係を説明するためのものとし、
上流著者による本成果の承認や共同著者性を示唆しない。

### 確定した公開方針：既存 rights を維持し、追加許諾はしない

ユーザーの既存方針を確認した親担当から、新規独自原稿・コードには
**additional license grant を行わない**との指示を受けた。
本レビューの初期の Apache/CC-BY 新規適用案は撤回する。

- Root `RIGHTS`：`Rights notice — no additional license grant` として、
  既に上流から付与されている権利を損なわず、新規寄与に新たな許諾を加えない旨を記す。
- 上流 `formal/LICENSE`、`formal/LICENSES.md`、ライセンス本文とフォント条件はそのまま保持する。
- Root `NOTICE` または `UPSTREAM.md`：上流著者・題名・固定 commit・DOI、
  原 173 ファイルの一覧と新規寄与のパスを区別する。
- Zenodo metadata は、この公開方針を表す custom rights notice とし、
  deposit 全体を Apache-2.0/CC-BY 等へ新規に一括許諾した表示にしない。

保存する `formal/LICENSES.md` の “every file under RNA/” と
“any other project software” は元の上流 snapshot の説明である。
root RIGHTS では、当該歴史的文書が新著者による追加ファイルへの許諾を意味するものでは
ないことを明記する。`RNA/AtMostThree/`、追加 `tools/`、新原稿等を provenance の
原 173 パスと明確に区別する必要がある。

root の notice は第三者が既に与えた許諾を取り消せないため、
上流由来コード・文書・フォントに対する権利は保持されると明記する。
未知の第三者資料まで一括して再許諾したり、すべての権利を新著者に帰属させたりしない。

## 2. 上流 173 ファイルを保持しながら新成果を正しく見せる構成

次の役割分担を推奨する。

| 場所 | 役割 |
| --- | --- |
| repository root の `README.md` | 三短ヘリックスの A1/A2/B、モデル、再現手順、著者・AI 開示への入口。 |
| root `CITATION.cff`、`.zenodo.json` | 新成果の題名、実際の著者、版、公開日、新 DOI。上流成果は関連文献として表示。 |
| `formal/` | 173 上流ファイルと追加 66 Lean モジュール・生成ツール・入力を保存。上流 blob の一致を維持。 |
| `paper/` または `manuscript/` | 新しい三短ヘリックス論文。`formal/paper/` の既存二短ヘリックス論文とは区別する。 |
| `evidence/` | 今回の新規検査の公開用記録。必要なパス置換とその来歴を明示する。 |
| `upstream/` または `provenance/` | 173 blob の一覧、固定 commit、ライセンスと引用範囲、公開用ファイルの hash manifest。 |

`formal/README.md` とその citation metadata を新しい内容へ書き換えると、
「上流 173 files byte-identical」の記録と食い違う。
新成果の入口を root に別作成すれば、これを避けられる。

Lean ソース自体にも公開用の copyright ヘッダーを一括挿入しない方がよい。
チェック済みソースの SHA-256 を維持し、ライセンス・寄与表示をパス別文書で添える。
コード変更が必要なら、元の検証版と公開変更版を明示的に区別する。

### 再現コマンドに関する必須表示

上流 `RNA.lean` と lake 設定を保持するため、裸の `lake build` だけで新規定理を
全て再検証できると案内しない。公開 root の手順は `cd formal` を含め、例えば

```sh
lake exe cache get
lake build RNA +RNA.AtMostThree.Designability +RNA.AtMostThree.Minimum
lake env lean tools/check_statements.lean
python -X utf8 tools/audit_declarations.py RNA.AtMostThree.Minimum RNA.atMostThreeShortHelices_modEightSeparated RNA.atMostThreeShortHelixDesignability RNA.minimumUniversalModulusEight
```

を明示する。独立監査ファイルの位置も公開レイアウトに合わせて相対指定する。
新しい CI を設ける場合は root の `.github/workflows/` に置き、
上流の `formal/.github/` の保存と実際に作動する公開 CI を混同しない。

## 3. ZIP 内部の同梱物と個人環境情報

`scan_publication_inputs.py` で、二つの外側 ZIP とその内部 ZIP を再帰的に読み取った。
UTF-8 テキストについて、既知の API token、秘密鍵、資格情報付き URL、
署名付き URL の典型パターンを検索した。
**該当候補は 0 件**。認証情報の値を記録・表示していない。

| 入力 | 外側のファイル数 | 内包 ZIP の数 | Windows 個人パスの出現 |
| --- | ---: | ---: | ---: |
| `RNA_DESIGN_3_LEAN_VERIFIED.zip` | 311 | 3 | 102 |
| `RNA_DESIGN_3_LEAN_INDEPENDENT_AUDIT_20261201.zip` | 32 | 4 | 102（上記を内包） |

Windows パスは新規 `evidence/finite/*.log` 33 本の cwd・コマンド行と
`evidence/pins.log` にある。数学的な結果・Lean 診断・終了コードを変えずに
ホームディレクトリ部分を公開用プレースホルダーへ置換できる。
ここでは実際のユーザー名を記録していない。

### 推奨する公開用処理

1. 原入力・原ログは監査用原本としてそのまま保持する。
2. 公開用ログのコピーだけ、個人用ディレクトリを `<WORKDIR>`、`<TOOLCHAIN>` 等へ置換する。
3. `PUBLIC_LOG_TRANSFORM.json` 等に、対象ファイル、置換種別、原本 SHA-256、
   公開版 SHA-256 を記録する。原本の private path 対応表は公開しない。
4. 公開版の README は「証明ソースは同一、ログの個人パスは置換」と正確に書く。
5. 元の外側 ZIP をそのまま GitHub Release/Zenodo に追加すると、置換前の情報が
   nested archive から戻ってしまう。未加工外側 ZIP は公開 asset に入れず、
   来歴として原本の hash を記載し、公開用の整理済みパッケージを作る。

これは研究者名や通常の公開メタデータを一律に匿名化する提案ではない。
上流 173 公開 blobs 内の Unix home path 18 出現と著者連絡先 1 件は、既存公開資料由来。
上流のバイト同一性を壊してまで除去する必要はない。
通常の commit hash、論文著者、既存 DOI、研究用の標的・配列・証明書はそのまま残す。

独立監査側にある `/workspace/scratch/...` はセッション固有の作業場所であり、
認証情報ではない。公開再現スクリプトの実行に使う箇所は相対パスへ直すか、
その補助スクリプトは履歴的な監査資料であると明示する。
単に過去ログに現れることだけで研究成果の公開を止める必要はない。

### nested input ZIP は削除しない

`formal/input/RNA_DESIGN_3_RECONCILED_20261130.zip` には、さらに元の mod-8 証明 ZIP と
外部監査 ZIP が入っている。`formal/tools/verify_generation.py` が実際にこの
内包 ZIP から元入力を取り出して比較するため、不要な添付とみなして削除してはいけない。

この nested input 系列では、新しい Windows 個人パスや上記の認証情報候補は検出されなかった。
元の生成入力として保持する構成が可能である。
歴史的な OPEN/未 Lean 形式化の報告は、その作成日時の記録として扱い、
現在の成果状態は新 README と論文で示す。

## 4. AI 開示・著者・レビュー状態

上流 README には広範な生成 AI 利用と人間著者の責任が既に明記されている。
これは上流二短ヘリックス成果についての開示であり、新成果の開示の代わりにはならない。

新しい root README、原稿、Zenodo description/notes では以下を揃える。

- 生成 AI が問題分析、計算探索、証明書設計、Lean 形式化、監査・再ビルド補助、
  原稿作成に関与したこと。役割は今回の実記録に合わせ、確認できないモデル名や
  バージョンを創作しない。
- ChatGPT/Codex による作業と、供給された Claude 監査を使った照合を、
  人間の独立専門家による査読と区別する。
- “independent audit” は別実装・別 Linux 再ビルド・元資料との照合という意味であること。
  同じ Lean kernel と理論基盤を用いる検証であり、独立した人間査読を意味しない。
- 公開著者は実際に責任を引き受ける人間の確認済み表示名を使う。
  AI を人間著者として列記せず、上流著者を新成果の共同著者として追加しない。
- 人間専門家による独立査読、数学的優先権・新規性の網羅的確定が未了なら、その状態を明示する。

AI 利用の来歴に会話全文や内部プロンプトを添付する必要はない。
実際に使ったツールと担当範囲、検査の入口、再現可能なソースと hash が有用な公開記録となる。

## 5. 数学的表現の最終レビュー項目

以下を新原稿・abstract・README・Zenodo description で統一する。
その後に完成した原稿と root 文書の照合結果を第7節に追記した。

| 主張 | 許される正確な表現 | 避ける表現 |
| --- | --- | --- |
| A1 | 指定 C3 全体に proper modulo-8 分離彩色が存在する。 | すべての RNA 構造がこの方法で設計できる。 |
| A2 | 厳密 WC・非交差・最大対数・隣接対を許す模型で一意設計可能。競合側に標的の helix 条件を課さない。 | 実際の RNA 熱力学・立体構造で一意に折り畳む保証。 |
| B | C3 全体に一律に使える分離彩色の最小の正整数の法は 8。 | 各標的に必要な最小法が 8、137 nt が最小反例、法 7 の失敗が設計不可能。 |
| 15 状態 | 構造帰納を閉じる有限の下界 interface 証明書状態。 | 可能な全部分木の正確な状態が 15 個しかない、状態数 15 が最小。 |
| 22 パレット | 正の証明に十分な平行移動閉な部分集合。 | 負例も同じ 22 集合のみで否定した。 |
| 独立ビルド | 固定 Linux Lean バイナリと固定 Mathlib キャッシュを用い、プロジェクト oleans がない状態から新規モジュールを構築。 | Lean compiler・Mathlib もすべてソースから独立再構築した。 |
| 形式検証 | 指定定理の型と依存公理を Lean で検査。 | Lean が物理模型の妥当性、科学的重要性、文献優先権を保証する。 |

法 1–7 の負例は全 `2^m` 集合を扱う上界 DP と実彩色からの橋で否定している。
正の P(8) の有限成功例だけから普遍性を推測した、と誤読される説明を避け、
閉包・単調性・極大ヘリックス文法・padding・構造帰納の役割を述べる。

## 6. DOI・公開 metadata の区別

新成果には新 DOI と新 version を使用する。
上流の `10.5281/zenodo.22101755` を新成果の DOI フィールドに残さない。
上流 DOI は `isDerivedFrom`/参照文献として位置付ける。
著者の affiliation、ORCID、連絡先を未確認の値で補完しない。

Zenodo で software record と paper record を別に作る場合、
同じ DOI を双方の独立物の識別子として使い回さず、それぞれを関連付ける。
単一 software deposit に論文 PDF を同梱する場合は、description と file labels で
新論文と上流 `formal/paper/` の論文を識別できるようにする。

新規公開 package の manifest は最終編集後に生成する。
原 archive SHA、上流 Git blob SHA、新公開 package SHA は別の意味を持つため、
正規化ログを含む新 package が原 archive と byte-identical であるとは書かない。

## 監査記録

- `publication_input_scan.json`：全 nested ZIP の構成と、値を含まない位置・件数の検査記録。
- `scan_publication_inputs.py`：読取り専用の再現用走査器。
- 上流ライセンス・metadata は `rna_lean_audit_20261201/incoming/formal/` の原ファイルを読んだ。
- 上流同一性は `rna_lean_audit_20261201/provenance_audit/upstream_blob_audit.json` を参照した。
- 独立監査の公開範囲は `RNA_DESIGN_3_LEAN_INDEPENDENT_AUDIT_20261201/README.txt` と報告本文を参照した。

## 7. 原稿・root 文書の横断レビュー追記

2026-12-01 に次の新規 root 文書を読取り専用で照合した：
`README.md`、`README.ja.md`、`AI_DISCLOSURE.md`、`RIGHTS.md`、`UPSTREAM.md`、
`REPRODUCING.md`、`CITATION.cff`、`.zenodo.json`、`UPSTREAM_FILES.json`。
新 DOI `10.5281/zenodo.24705571` と上流 DOI `10.5281/zenodo.22101755` は
それぞれの成果に正しく対応付けられていた。

数値 15 状態、22 パレット、265 terminal、2261 closure、699 root、
新規66モジュール、独立再生成48ファイル、上流173ファイル、および
Linux ビルドの514.46秒・終了コード0は、証拠記録と整合している。
AI の役割は Codex が形式化・Windows 検査、GPT/ChatGPT が数学的開発・Linux 検査、
Claude が別 Python checker と static review（Lean 再ビルドではない）として区別されている。
rights notice は既存上流条件を維持し、新規追加許諾なしという確定方針に一致する。

公開候補 `formal/` の **全251ファイル**を元 `incoming/formal/` と照合し、
同一パス集合・同一 SHA-256 を確認した。
`UPSTREAM_FILES.json` の173ファイルについても、公開候補に対して
サイズ・SHA-256・Git blob SHA-1 を再計算し、すべて一致した。

原稿 `drafts/paper.md` の A1/A2/B、degree と helix の定義、正方向の下界帰納、
負方向の全 U 上界 DP、no-tie の説明を確認した。
次の3点を執筆担当へ指摘し、Markdown 原稿への修正を確認した。

1. 公開作者表示を確認済み handle `xxxxx119` に統一し、別の個人名を追加しない。
2. global modulo-m パレットの存在と同値なのは **modulo-m separated** 彩色であると限定する。
   通常の整数分離だけから固定した m のパレット存在を導く表現を修正する。
3. 根に dot がない場合は U に0を含めてもよいことを明記し、dot 条件を iff と誤読させない。

修正後の表2の **45個の列整数と15個の exact costs** は `FiniteData.lean` と完全一致した。
Appendix の折返し行を連結した **15・162・137 nt の全 DBN** は `NegativeTrees.lean` と完全一致した。
結果は `manuscript_static_comparison.json` に原稿の SHA-256 とともに記録した。
no-tie の要約は、同点なら全 C/U/G が対合すること、AU 弧内の G-C balance、
未対合 A の隔離、削除後の飽和唯一性という正しい接続になっている。

この照合時点の Markdown リンク未解決は、まだ配置前の
`paper/rna_design_3.pdf` と `paper/paper.md` のみだった。
最終公開前に原稿担当の修正を TeX/PDF に同期し、root の案内どおりの場所へ
配置する必要がある。PDF 組版の最終検査と文献の一次資料照合は別担当の範囲である。

root 文書は本担当では変更していない。この追記でも、Lean 再ビルドを新たに行ったとは
主張していない。横断レビューで、上記修正点以外に数学的結論・役割・DOI・rights の
重大な不整合は見つからなかった。
