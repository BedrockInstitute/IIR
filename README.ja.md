# 一般の添字付き帰納再帰的定義の証明論的強さ ― 宇宙の階層による精密な分類

[![typecheck](https://github.com/BedrockInstitute/IIR/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/BedrockInstitute/IIR/actions/workflows/verify.yml?query=branch%3Amain)

[English](README.md) · [中文](README.zh.md) · [日本語](README.ja.md)

可算個の宇宙をもつ一般の添字付き帰納再帰的定義の理論（General IIR）は、再帰的 Mahlo 集合の有限な鎖の存在を仮定した Kripke–Platek 集合論と同じ証明論的順序数をもつ。集合論の側では、無限公理を含む KP に、外部から指定した有限の長さごとに、その長さの所属関係の鎖が存在するという公理を加える。本研究では、同じ導出に二つの制約を課して有限断片の強さを分類し、二変数の原始再帰的プログラムごとに、両理論で証明できる整礎性を比較する。この比較は、プログラムの値がゼロになることで定まる関係が整列順序でない場合にも成り立つ。

| 言語 | 論文 | 技術補遺 |
| --- | --- | --- |
| English | [PDF](paper/pdf/iir.en.pdf) · [TeX](paper/iir.en.tex) | [PDF](paper/pdf/supplement.en.pdf) · [TeX](paper/supplement.en.tex) |
| 中文 | [PDF](paper/pdf/iir.zh.pdf) · [TeX](paper/iir.zh.tex) | [PDF](paper/pdf/supplement.zh.pdf) · [TeX](paper/supplement.zh.tex) |

四つの PDF にある Lean へのリンクは、いずれも[証明を収録したコミット `c1c04203b6fd`](https://github.com/BedrockInstitute/IIR/tree/c1c04203b6fdb1c0660a764b961506e78523cff7)を指す。[定理の参照先一覧](tools/locations.tsv)と[公理への依存関係](tools/expected.tsv)も参照されたい。

## 強さの分類

一つの有限な導出を考える。高さが $h$ 以下であるとは、宇宙の導入規則と宇宙に対する代入規則に現れる添字がすべて $h$ 未満であることをいう。第 $d$ 層のデータに関する規則を使う際、再帰的な引数の族の添字型を第 $d$ 層に取ることができ、出力型がそれより高い宇宙に属するとき、この規則の適用においてその層は**有効**であるという。前提や等式の導出も含め、同じ層は一度だけ数える。有効な層の数の上限を $b$ とする。

*A*、*I*、*M* はそれぞれ許容集合、再帰的到達不能集合、再帰的 Mahlo 集合を表す。いずれも推移的集合である。記号列を左から右に読み、隣り合う二つの集合のうち左のものが右のものの要素となる鎖を考える。外部から与えた有限の数 *n* ごとに、指定された鎖の存在を主張する公理を KP に加える。

| 上限 *b* | *h* = 2 | *h* = 3 | *h* = 4 |
|:---------:|:-------:|:-------:|:-------:|
| 0 | Aⁿ | I²Aⁿ | I³Aⁿ |
| 1 | MAⁿ | MIAⁿ | MI²Aⁿ |
| 2 | MAⁿ | M²Aⁿ | M²IAⁿ |
| 制限なし | MAⁿ | M²Aⁿ | M³Aⁿ |

例えば、高さが 4 以下で有効な層が高々 2 個のとき、**M²IAⁿ** は二つの再帰的 Mahlo 集合、一つの再帰的到達不能集合、続いて *n* 個の許容集合からなる鎖を表す。

一般に、$h \geq 2$ のとき $a = \min(b,h-1)$ とおく。$(h,b)=(2,0)$ の場合を除き、鎖は次の形をとる。

$$
M^a I^{h-1-a} A^n.
$$

$(2,0)$ の場合は **Aⁿ** だけである。$b \geq h-1$ ならば最下行が適用される。高さが 2 未満のとき、閉項による判定条件を満たすプログラムは存在しない。[判定条件の定義](paper/calculus.en.tex)には、閉項が属する型の形成判断も含まれる。

高さが 2 以上の範囲では、証明論的順序数は $(a,h)$ の辞書式順序に従って狭義単調に増大する。両方の制約を外すと、対応する理論は、**外部**から指定した有限の数 $m$ ごとに、再帰的 Mahlo 集合を $m$ 個連ねた鎖の存在を KP に加えたものとなる。モデル内の自然数全体を添字とする一つの列の存在は公理として要求しない。

## 読み方

- [有限段の宇宙](IIR/Spectrum/Calibration.lean)では、二つのパラメータによるプログラムごとの比較と証明論的順序数の一致を示す。[強さの厳密な比較](IIR/Spectrum/UnrestrictedHeight.lean)では、各判定条件の間の含意関係を決定する。
- [制約のない General IIR](IIR/Results/Theorems.lean)では `GeneralIIR.sameCode`、`exactOrdinal`、`finiteSupremum`、`equiconsistency` を証明する。プログラム $q$ に対し、同じ関係 $q(y,x)=0$ について、一方では各入力での整礎性の証拠（accessibility）を与える閉項の存在を、他方ではその関係に沿った帰納法の成立を調べる。順序数の比較では、実際に狭義の整列順序であるものに限って上限を取る。
- [比較対象の集合論](IIR/External.lean)と[有限個の条件による判定](IIR/Calibration/FixedTables.lean)は、型理論に言及せずに各種の集合を定義する。[技術補遺](paper/tests.en.tex)では、これらの条件が十分であることを示す。
- [形式化の範囲](paper/verification.en.tex)では、対象理論の導出、Lean での古典論理による推論、異なる定式化の数学的な比較を区別する。[下界の直接証明](paper/direct.en.tex)は `Classical.choice` を使わない。有限断片の分類には完全性定理を用いる。

[型理論の仕様](paper/calculus.en.tex)は [Kovács の論文](https://doi.org/10.1145/3776685)に従う。[規則の対照](paper/concordance.en.tex)では、明示的代入、判断的等しさ、通常の原始記号と添字付きの原始記号をどう扱うかを述べる。結果の対象はここで定めた計算体系に限られる。Dybjer と Setzer が 2006 年に提示した論理的枠組みのモデルの高さの問題、Agda 全体の強さの分類、原始再帰算術の内部での還元は本研究の範囲外である。

## Palomar に提出する定理

[定理を記述したファイル](Challenge.lean)は `Std` だけをインポートし、[解答ファイル](Solution.lean)は形式化した証明をインポートする。両者は同じプログラムを使い、第 1 引数に先行要素を取る。[設定ファイル](comparator.json)で選んだ `LevelTests` の五つの定理は、いずれもプロジェクトに公理を追加せずに証明されている。

- `classification` — 両方の制約を満たす閉項の導出が存在することと、対応する集合論のすべての外延的モデルで帰納法が成立することは同値である。高さが 2 未満では、どちらの条件も成立しない。
- `unbounded` — 制約を課さずに閉項が導出できることと、任意の外的に指定された有限長の再帰的 Mahlo 集合の鎖の存在を KP に加えた理論のすべての外延的モデルで帰納法が成立することは同値である。
- `inclusion` — 高さが 2 以上のとき、条件を満たすプログラムの集合の包含関係は、有効な層の数の上限を上の式のとおりに切り詰めた値を第 1 成分、高さを第 2 成分とする辞書式順序で決まる。
- `shape` — 条件を満たすプログラムについて、有効な層の数の上限の最小値を $b$、その上限での最小の高さを $s$ とする。（層の数，高さ）の順に書くと、許される組は $(b,s)$ または $(b+1,b+2)$ 以上の組にちょうど一致する。
- `separation` — モデルによる判定では、最小値の組として可能なものはすべて、標準自然数上の原始再帰的な狭義の整列順序によって実現できる。定理の文は下記の二つの構文上の指定に言及しないが、証明には指定した定式化に対する分類定理を用いる。

ここで「以上」は各成分ごとの比較で、等しい場合を含む。集合論側の判定では非標準モデルも対象とし、自然数の領域の部分集合のうちモデル内の集合で表されるものを使う。プログラムと有限の鎖の長さに関する量化は外部で行う。健全性定理と完全性定理により、モデルでの判定と対応する文の証明可能性が結び付く。[順序数の一致](IIR/Results/Theorems.lean)では、共通の証明可能性述語を実際の狭義の整列順序に制限する。五つの定理はプログラムごとの比較とその最適性を与える。順序数や無矛盾性などに関する定理には、それぞれ別の Lean の定理文がある。

同じ設定ファイルに含まれる二つの定義が、計算体系と判定対象を指定する。[Solution.lean での指定](Solution.lean#L101)も数学的主張の一部として確認する必要がある。

- `LevelTests.tables` は注釈付き構文における原始記号の型と等式を与える。値は `GeneralIIR.Builder.finished.display` である。
- `LevelTests.target` の値は `Annotated.AccAll` であり、すべての入力での整礎性（accessibility）を表す閉じた型である。

これらの値は二つのフィールドの型だけから一意には決まらない。定理文では、導出規則、二通りの数え方、モデルによる判定、強さを分離する例を固定している。例えば $(0,4)$ では、高さ 4 で有効な層がない場合と高さ 2 で 1 層を使う場合には条件を満たし、高さ 3 で有効な層がない場合には満たさない。[定義の照合](tools/Statements.lean)ではさらに、二つの定義等式、表の対応と適格性、すべての判定対象の型形成、およびライブラリの有限断片での判定との一致を検証する。[論文](paper/verification.en.tex)では、数学的な定式化との照合に残る作業を説明する。

`Challenge.lean` の七つの未記入箇所は意図的に残してある。既定のビルドはライブラリと `Solution` を検査し、いずれも `Challenge` をインポートしない。`permitted_axioms` の三項目は許容範囲の上限を定める。五つの定理は実際に三つの標準公理をすべて使い、二つの定義は `propext` と `Quot.sound` だけを使う。以下の検査で各項目の依存関係を Lean から取得できる。[プロジェクトのメタデータ](formalization.yaml)には対象範囲、先行研究、貢献の内訳、AI の利用を記載している。

## 再現方法

`lean-toolchain` に指定された Lean と Python 3.10 以降を使う。形式化は Lean に同梱されるライブラリのみに依存する。新たにチェックアウトしたリポジトリで次のコマンドを実行する。

```sh
lake build
lake env lean -DwarningAsError=true tools/Declarations.lean
python3 tools/paper.py
python3 tools/registry.py
```

ローカルで `online/index.html` を開く。各モジュールのページにはプロジェクトの全宣言が一覧表示され、Lean がソース範囲を記録していれば、該当行へのリンクも付く。監査はプロジェクト内の安全な宣言を一つずつ起点に型と値の依存関係をたどり、プロジェクト独自の公理、依存先にある安全でないコードや部分関数、`propext`、`Quot.sound`、`Classical.choice` 以外の公理を検出すると失敗する。再帰的定義や構成子の番号については、コンパイラが実行用の定義を生成する場合がある。監査はその由来を確認して証明の依存グラフから除く。

[選択した宣言](tools/roots.txt)については、推移的に依存する公理と論文が参照する宣言のソース位置を、確認済みの表と照合する。HTML、証明索引、ソースへのリンクは外部のサービスに接続せず再生成できる。

別途 `python3 tools/replay.py` を実行すると、選択した宣言とその証明の依存先がエクスポートされ、固定したツールチェーンに同梱の六つの検査器で再検査される。独立した検証用に出力を保存するには、新しいディレクトリを指定して `python3 tools/replay.py --output .lake/review` を実行する。通常の検証と再検査はいずれもローカルのビルド環境を信頼できることが前提である。エクスポートが裏付けるのはそこに含まれる宣言であり、論文との対応を確認するには定義自体の検討も必要となる。

CI では `python3 tools/registry.py --exports .lake/comparison` も実行する。定理文のファイルを単独でビルドし、新たなエクスポートを使って Lean の `Lake.Check` で定理文と公理を検査する。定理文の七つの未記入箇所について警告が出るのは想定どおりである。二つのエクスポートには新しいディレクトリを使う。

bubblewrap とユーザー名前空間が利用できる Linux では、`python3 tools/registry.py --compare` でサンドボックス内の Comparator を実行し、Lean に加えて NanoDa と con-ron でも検査できる。検査器の設定は一時的に生成され、提出用ファイルに検査器のコマンドは含まれない。ローカルでの検査の範囲と限界は[検証記録](VERIFICATION.md)を参照されたい。

両言語の論文と技術補遺の PDF を生成するには、Lean の監査後に `python3 tools/paper.py --pdf xelatex` を実行する。中国語用パッケージを含む XeLaTeX、Fandol、fontspec、amsmath、amsthm、geometry、enumitem、fancyvrb、xcolor、hyperref が必要となる。同じファイルを含む Tectonic のオフラインキャッシュがあれば `--pdf tectonic` も使える。ローカルで生成した PDF はローカルの HTML にリンクするため、共有時には `paper/` と `online/` の相対位置を保つ。公開済みの版を参照するには、組版前にローカルの `paper/gitref.tex` に `\newcommand{\gitref}{COMMIT_SHA}` を記し、確認済みの完全なコミットハッシュを指定する。

## 著者とライセンス

Peter Zhang が問題を設定し、研究を指揮した。Codex エージェントが証明の構築、Lean コードと論文草稿の執筆、および個別の監査を担当した。人間による独立した査読報告があるとは主張していない。リポジトリには [Apache License 2.0](LICENSE) を適用する。[Hexagon](https://hexagonmath.org/2612.13271) と [aiXiv](https://aixiv.online/abs/2612.13782) で公開した論文には [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) を適用する。
