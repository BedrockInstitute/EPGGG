# 拡張可述的巨大数論（EPGGG）

[English](README.md) · [中文](README.zh.md) · **日本語**

[![typecheck](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml/badge.svg)](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml)

EPGGG（Extended Predicative Googology）は Agda を用いて二つの問いに取り組む。巨大数を定める計算はなぜ停止するのか。その定義に使った順序数はどれほど大きいのか。

## 拡張可述的巨大数論とは

巨大数論（googology）は巨大数の定義と比較を研究する。本プロジェクトではまず順序数を構成し、木の上の急増加階層を使って自然数を定義する。順序数は構成が到達した段階を測る。得られる自然数は極限で選ぶ基本列にも依存する。

可述性は、定義する対象自身を含む全体に訴えることなく、対象を下から構成することを求める。Feferman と Schütte による可述性の分析では $`\Gamma_0`$ が上界となる。ここでは Martin-Löf の意味での**拡張可述性**を採用する。整礎木、宇宙、帰納再帰的定義などを認めるので、$`\Gamma_0`$ を超えることができる。この立場と Mahlo 宇宙への応用については [Dybjer・Setzer（2024）](https://doi.org/10.1093/logcom/exad022) を参照。

## 綱領

1. 拡張可述的な型理論で、Brouwer 木の構成子、再帰、畳み込みを用いて、大きな順序数を表す Brouwer 木を明示的に構成する。その定義は閉項でなければならない。次に、木の上の急増加階層を用いて巨大数を計算する。構成全体を通じて追加の公理に頼らず、構成そのものによって停止性を保証する。
2. 同じ枠組みで、構成した木が表す順序数と、指定した順序数表記またはある理論の証明論的順序数との正確な対応を証明する。この証明にも追加の公理を用いない。
3. より強い理論に対して前の二段階を繰り返し、拡張可述的還元が知られていない理論に対してもそのような還元を与える。

第一項で問うのは、この木をどのように構成するかである。型理論の内部で、順序数の値を保ちながら Brouwer 木の構成子に従って各段階で分解し、枝に沿って再帰できるなら、中間表現に付加情報を持たせてもよい。理論や順序数表記は、構成の着想を得るためにも、その強さを測るためにも使える。証明の列挙や順序数表記から得た関係を木に展開するだけでは、第一項を満たさない。Agda は型と停止性を検査するが、この方法上の要件を満たすかどうかは定義自体を調べて判断する。

木の構成と対応の証明に使った型理論の断片を $`S`$ とする。理論 $`T`$ から $`S`$ への拡張可述的還元には、$`S`$ が $`T`$ の無矛盾性を証明し、かつ $`T`$ のすべての $`\Pi^0_2`$ 定理が $`S`$ で成り立つことを要求する。$`T`$ 自身は非可述的な原理を含んでもよい。

## 現状

**拡張 Buchholz 順序数（EBO）** $`\psi_0(\Lambda)`$ について、最初の二段階を終えた。ここで $`\Lambda`$ は $`\alpha\mapsto\Omega_\alpha`$ の最小不動点である。どちらの段階にも公理を追加していない。

第一段階として、[Tree.lagda.md](src/EBO/Tree.lagda.md) は順序数表記を使わずに Brouwer 木 `ψ₀ Λ` を明示的に構成し、そこから定めた巨大数 `FGH (ψ₀ Λ) 99` の計算が停止することを Agda が検査する。第二段階として、[Statement.lagda.md](src/EBO/Statement.lagda.md) はこの木の表す順序数が拡張 Buchholz 表記による EBO に等しいことを述べ、[Proof.agda](src/EBO/Proof.agda) がそれを証明する。

有限木、添字、各段階の順序数木は同じ構成から得られる。可算極限の分岐を指定する有限木の型 `ℕ` は、巨大数 `BigNumber.big` の型でもある。[有限木と自然数](src/EBO/Tree/Naturals.lagda.md) では標準の自然数 `Nat.ℕ` との同型を与え、加法と狭義の順序が保たれること、および標準の自然数に移した急増加階層が零・後続・極限の三つの計算規則を満たすことを証明する。

構成では添字を比較しない。その理由は [Barrier.lagda.md](src/EBO/Barrier.lagda.md) にある。添字の型が可算な添字をそのすべてより上まで拡張し、しかも共通の上界より下の任意の二つの添字を比較できるならば、LPO が成り立ってしまう。

第三段階は長期目標である。$`\Pi^1_1`$ 超限再帰の証明論的背景については [Rathjen（2010、第 12 節・第 16 節）](https://eprints.whiterose.ac.uk/id/eprint/76751/) を参照。

## 証明の検査

順序数の値に関する定理を確認するには、[Tree](src/EBO/Tree.lagda.md) での木の構成、[Notation](src/EBO/Notation.lagda.md) の比較対象となる表記、[Statement](src/EBO/Statement.lagda.md) の解釈、順序関係、定理の主張を読む。最初のコマンドは有限木と自然数の同型を含む主定理の証明を検査する。二つ目は障壁定理を独立に検査する。

- [Agda](https://github.com/agda/agda/releases/tag/v2.8.0.2) 2.8.0.2
- [Agda 標準ライブラリ](https://github.com/agda/agda-stdlib/releases/tag/v2.4) 2.4

上記の版の標準ライブラリを Agda に登録し、プロジェクトのルートで次のコマンドを実行する。プロジェクトの設定で `--safe` と `--without-K` が有効になる。

```sh
agda src/EBO/Proof.agda +RTS -M6G -RTS
agda src/EBO/Barrier.lagda.md +RTS -M6G -RTS
```

## 引用

[`CITATION.bib`](CITATION.bib) を参照。

## ライセンス

[CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/deed.ja)。全文は [`LICENSE`](LICENSE) を参照。© 2026 Bedrock Institute.
