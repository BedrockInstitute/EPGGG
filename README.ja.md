# EPGGG：拡張可述的巨大数論

[English](README.md) · [中文](README.zh.md) · **日本語**

[![typecheck](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml/badge.svg)](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml)

EPGGG（Extended Predicative Googology）は Agda を用いて二つの問いに取り組む。巨大数を定める計算はなぜ停止するのか。その定義に使った順序数はどれほど大きいのか。

**拡張 Buchholz 順序数（EBO）** は $\psi_0(\Lambda)$ であり、$\Lambda$ は $\alpha\mapsto\Omega_\alpha$ の最小不動点である。Brouwer 木の閉項 `ψ₀ Λ` を構成し、これを使って定めた巨大数 `FGH (ψ₀ Λ) 99` の計算が停止することと、この木の表す順序数が拡張 Buchholz 表記による EBO に等しいことを Agda で検証した。いずれにも公理を追加していない。

[中国語の解説記事](pub/EBO/ebo-zhihu.md)では、拡張可述性の立場から、添字の大小を比較せずにこの閉項を構成する方法を説明し、閉項の表す順序数の下界と上界に関する定理を述べる。

## コードの読み方

巨大数の定義は [Tree.lagda.md](src/EBO/Tree.lagda.md) だけで完結する。木、崩壊関数、急増加階層の定義は順序数表記に依存しない。[閉項の基本列](src/EBO/Tree/FundamentalSequence.agda)を展開すると、計算の最初の一歩がわかる。

順序数の値を確かめるには、[順序数表記](src/EBO/Notation.lagda.md)と[定理の主張](src/EBO/Statement.lagda.md)を参照されたい。[証明](src/EBO/Proof.agda)の三つのフィールドが次の問いにそれぞれ答える。

| 問い | 証明 |
|---|---|
| 塔の各項を崩壊させた後、整礎木に展開できるか。 | [順序数表記の整礎性](src/EBO/WellFoundedness.agda) |
| 閉項の表す順序数は、崩壊後の塔のどの有限段階にも達するか。 | [下界](src/EBO/LowerBound.agda) |
| 閉項の各枝に対し、それを真に上回る有限段階が塔にあるか。 | [上界](src/EBO/UpperBound.agda) |

二つの証明は[表記上の演算](src/EBO/Notation/)、[木の構成](src/EBO/Tree/)、[展開と比較](src/EBO/Comparison.agda)を共有する。下界の証明では木がどの項を支えるかを調べ、上界の証明では枝をたどるごとに減少する階数を与える。

## 拡張可述的巨大数論とは

巨大数論（googology）は巨大数の定義と比較を研究する。本プロジェクトではまず順序数を構成し、木の上の急増加階層を使って自然数を定義する。順序数は構成が到達した段階を測る。得られる自然数は極限で選ぶ基本列にも依存する。

可述性は、定義する対象自身を含む全体に訴えることなく、対象を下から構成することを求める。Feferman と Schütte による可述性の分析では $\Gamma_0$ が上界となる。ここでは Martin-Löf の意味での**拡張可述性**を採用する。整礎木、宇宙、帰納再帰的定義などを認めるので、$\Gamma_0$ を超えることができる。この立場と Mahlo 宇宙への応用については [Dybjer・Setzer（2024）](https://doi.org/10.1093/logcom/exad022) を参照。

## 綱領

1. 拡張可述的な型理論で大きな順序数を表す閉項を構成し、そこから巨大数を計算する。構成そのものが停止性を保証するようにする。
2. 同じ枠組みで、閉項が表す順序数と、指定した順序数表記またはある理論の証明論的順序数との正確な対応を証明する。
3. より強い理論に対して前の二段階を繰り返し、拡張可述的還元が知られていない理論に対してもそのような還元を与える。

閉項の構成と対応の証明に使った型理論の断片を $S$ とする。理論 $T$ から $S$ への拡張可述的還元には、$S$ が $T$ の無矛盾性を証明し、かつ $T$ のすべての $\Pi^0_2$ 定理が $S$ で成り立つことを要求する。$T$ 自身は非可述的な原理を含んでもよい。

EBO については閉項の構成と指定した表記との比較を終えた。第三段階は長期目標である。$\Pi^1_1$ 超限再帰の証明論的背景については [Rathjen（2010、第 12 節・第 16 節）](https://eprints.whiterose.ac.uk/id/eprint/76751/) を参照。

## 木から数へ

零、後続、可算極限だけをもつ Brouwer 木を例に、急増加階層を定義する。

```agda
data Ord : Set where
  zero : Ord
  suc  : Ord → Ord
  lim  : (ℕ → Ord) → Ord

iterate : (ℕ → ℕ) → ℕ → ℕ → ℕ
iterate g zero    n = n
iterate g (suc k) n = g (iterate g k n)

f : Ord → ℕ → ℕ
f zero    n = suc n
f (suc α) n = iterate (f α) n n
f (lim α) n = f (α n) n
```

後続では一つ前の関数を反復する。極限では入力 `n` で第 `n` 枝を選び、その枝の関数に同じ `n` を渡す。木は構成により整礎なので、Agda が `f` の停止性を直接検査できる。

## 証明の検査

- [Agda](https://github.com/agda/agda/releases/tag/v2.8.0.2) 2.8.0.2
- [Agda 標準ライブラリ](https://github.com/agda/agda-stdlib/releases/tag/v2.4) 2.4

上記の版の標準ライブラリを Agda に登録し、プロジェクトのルートで次のコマンドを実行する。プロジェクトの設定で `--safe` と `--without-K` が有効になる。

```sh
agda src/EBO/Proof.agda +RTS -M6G -RTS
```

## 引用

[`CITATION.bib`](CITATION.bib) を参照。

## ライセンス

[CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/deed.ja)。全文は [`LICENSE`](LICENSE) を参照。© 2026 Bedrock Institute.
