# EPGGG：扩展直谓大数数学

[English](README.md) · **中文** · [日本語](README.ja.md)

[![typecheck](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml/badge.svg)](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml)

EPGGG（Extended Predicative Googology）用 Agda 研究两个问题。我们凭什么相信一个大数的计算会停？用来定义它的序数究竟有多大？

**目前的结果是扩展 Buchholz 序数（EBO）** $\psi_0(\Lambda)$，其中 $\Lambda$ 是 $\alpha\mapsto\Omega_\alpha$ 的最小不动点。我们构造了一棵闭的布劳威尔树 `ψ₀ Λ`。Agda 检查了由它定义的大数 `FGH (ψ₀ Λ) 99` 的终止性，也验证了这棵树与扩展 Buchholz 记号给出的 EBO 具有相同的序数值。两者都没有引入公理。

[知乎文章《形式化大数数学 3.1》](pub/EBO/ebo-zhihu.md)阐述了扩展直谓的立场，说明如何在不比较下标的情况下构造这个闭项，并陈述了序数值的上下界定理。

## 源码导读

单看大数的定义，读 [Tree.lagda.md](src/EBO/Tree.lagda.md) 就够了。树、折叠和快速增长层级都在这里，不依赖序数记号。[闭项的基本列](src/EBO/Tree/FundamentalSequence.agda)展开了计算的第一步。

要核对序数值，再读[记号系统](src/EBO/Notation.lagda.md)和[定理陈述](src/EBO/Statement.lagda.md)。[总证明](src/EBO/Proof.agda)的三个字段分别回答以下问题。

| 问题 | 证明入口 |
|---|---|
| 记号塔的每一项折叠后都能良基地展开吗？ | [记号的良基性](src/EBO/WellFoundedness.agda) |
| 闭项能达到记号塔的每一个有限阶段吗？ | [下界证明](src/EBO/LowerBound.agda) |
| 闭项的每一枝能被记号塔的某个有限阶段严格界住吗？ | [上界证明](src/EBO/UpperBound.agda) |

两条界共用[记号运算](src/EBO/Notation/)、[树上的构造](src/EBO/Tree/)和[展开与比较](src/EBO/Comparison.agda)。下界考察树能支持哪些记号，上界给树的各枝赋予递降的秩。

## 什么是扩展直谓大数数学

大数数学（googology）研究大数的定义与比较。本项目先构造序数，再用树上的快速增长层级定义自然数。序数值衡量构造达到的层级。实际算出的自然数还取决于极限处的基本列。

直谓性要求自下而上地构造对象，定义不能诉诸包含该对象的总体。Feferman 与 Schütte 对直谓性的分析以 $\Gamma_0$ 为界。我们采用 Martin-Löf 意义下的**扩展直谓性**，接受良基树、宇宙和归纳-递归定义等构造，因而可以超出 $\Gamma_0$。关于这种立场及其在 Mahlo 宇宙中的应用，见 [Dybjer 与 Setzer（2024）](https://doi.org/10.1093/logcom/exad022)。

## 纲领

1. 在扩展直谓的类型论中写出表示大序数的闭项，由此计算大数。构造本身须保证停机。
2. 在同一框架内证明闭项的序数值与指定记号或某个理论的证明论序数精确对应。
3. 对更强的理论重复前两步，直至尚无已知扩展直谓归约的理论，给出这样的归约。

设 $S$ 是构造闭项和证明对应所用的类型论片段。理论 $T$ 到 $S$ 的扩展直谓归约要求 $S$ 证明 $T$ 的一致性，且 $T$ 的 $\Pi^0_2$ 定理都在 $S$ 中成立。$T$ 本身可以含有非直谓原理。

目前对 EBO 完成了闭项构造和与指定记号的比较。第三步仍是长期目标。关于 $\Pi^1_1$ 超限递归的证明论分析，参见 [Rathjen（2010，第 12、16 节）](https://eprints.whiterose.ac.uk/id/eprint/76751/)。

## 从树到数

下面用只有零、后继和可数极限的布劳威尔树演示快速增长层级。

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

树依构造即为良基。后继处迭代前一级函数，极限处用输入 `n` 同时选择第 `n` 枝并作为这一枝的函数参数。Agda 可以直接检查 `f` 的终止性。

## 本地检查

- [Agda](https://github.com/agda/agda/releases/tag/v2.8.0.2) 2.8.0.2
- [Agda 标准库](https://github.com/agda/agda-stdlib/releases/tag/v2.4) 2.4

在 Agda 中注册上述版本的标准库后，从项目根目录运行以下命令即可检查整个证明。项目选项包括 `--safe` 和 `--without-K`。

```sh
agda src/EBO/Proof.agda +RTS -M6G -RTS
```

## 引用

见 [`CITATION.bib`](CITATION.bib)。

## 许可证

[CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/deed.zh-hans)，全文见 [`LICENSE`](LICENSE)。© 2026 Bedrock Institute.
