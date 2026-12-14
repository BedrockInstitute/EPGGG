# 扩展直谓大数数学（EPGGG）

[English](README.md) · **中文** · [日本語](README.ja.md)

[![typecheck](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml/badge.svg)](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml)

EPGGG（Extended Predicative Googology）用 Agda 研究两个问题。我们凭什么相信一个大数的计算会停？用来定义它的序数究竟有多大？

## 什么是扩展直谓大数数学

大数数学（googology）研究大数的定义与比较。本项目先构造序数，再用树上的快速增长层级定义自然数。序数值衡量构造达到的层级。实际算出的自然数还取决于极限处的基本列。

直谓性要求自下而上地构造对象，定义不能诉诸包含该对象的总体。Feferman 与 Schütte 对直谓性的分析以 $`\Gamma_0`$ 为界。我们采用 Martin-Löf 意义下的**扩展直谓性**，接受良基树、宇宙和归纳-递归定义等构造，因而可以超出 $`\Gamma_0`$。关于这种立场及其在 Mahlo 宇宙中的应用，见 [Dybjer 与 Setzer（2024）](https://doi.org/10.1093/logcom/exad022)。

## 纲领

1. 在扩展直谓的类型论中，依照布劳威尔树的生成规则，运用递归与折叠，显式构造一棵表示大序数的布劳威尔树。树的定义须为闭项。再由树上的快速增长层级计算大数。整个构造不得依赖额外公理，停机性须由构造本身保证。
2. 在同一框架内，证明这棵树所表示的序数与指定的序数记号或某一理论的证明论序数精确对应。证明同样不得依赖额外公理。
3. 对更强的理论重复前两步，直至尚无已知扩展直谓归约的理论，给出这样的归约。

第一条要求考察这棵树如何生成。中间表示可以携带额外信息，只要能在类型论内部将它按布劳威尔树的构造逐层分解，沿分枝递归，并保持序数值。理论和序数记号可以启发构造，也可以用来校准强度。仅将枚举证明或读取序数记号所得的关系展开为树，仍不足以满足第一条。Agda 能检查类型和停机性，这一方法上的要求还须考察定义本身。

设 $`S`$ 是构造这棵树和证明对应所用的类型论片段。理论 $`T`$ 到 $`S`$ 的扩展直谓归约要求 $`S`$ 证明 $`T`$ 的一致性，且 $`T`$ 的 $`\Pi^0_2`$ 定理都在 $`S`$ 中成立。$`T`$ 本身可以含有非直谓原理。

## 现状

对**扩展 Buchholz 序数（EBO）** $`\psi_0(\Lambda)`$，我们已完成前两步，其中 $`\Lambda`$ 是 $`\alpha\mapsto\Omega_\alpha`$ 的最小不动点。两步都没有引入公理。

第一步，[Tree.lagda.md](src/EBO/Tree.lagda.md) 不借助任何序数记号，显式构造了布劳威尔树 `ψ₀ Λ`，Agda 检查了由它定义的大数 `FGH (ψ₀ Λ) 99` 的终止性。第二步，[Statement.lagda.md](src/EBO/Statement.lagda.md) 陈述这棵树与扩展 Buchholz 记号给出的 EBO 序数值相同，[Proof.agda](src/EBO/Proof.agda) 给出证明。

[有限树与自然数](src/EBO/Tree/Naturals.lagda.md) 给出树上自然数 `ℕ` 与标准自然数 `Nat.ℕ` 的同构。有限树、下标和各层序数树共用同一构造。可数极限的基本列以有限树为指标，大数 `BigNumber.big` 也属于这一类型。同构保持加法与严格序，读回标准自然数后，快速增长层级满足零、后继和极限三条计算律。

构造中从不比较下标。[Barrier.lagda.md](src/EBO/Barrier.lagda.md) 给出了原因：若下标类型把可数下标扩张到它们全体之上，又能比较共同上界之下的任意两个下标，就会推出 LPO。

第三步仍是长期目标。关于 $`\Pi^1_1`$ 超限递归的证明论分析，参见 [Rathjen（2010，第 12、16 节）](https://eprints.whiterose.ac.uk/id/eprint/76751/)。

## 本地检查

核对序数值定理时，需审读 [Tree](src/EBO/Tree.lagda.md) 中的树构造、[Notation](src/EBO/Notation.lagda.md) 中的参照记号，以及 [Statement](src/EBO/Statement.lagda.md) 中的解释、比较关系和定理陈述。第一条命令检查主证明，涵盖有限树与自然数的同构。第二条命令单独检查壁垒定理。

- [Agda](https://github.com/agda/agda/releases/tag/v2.8.0.2) 2.8.0.2
- [Agda 标准库](https://github.com/agda/agda-stdlib/releases/tag/v2.4) 2.4

在 Agda 中注册上述版本的标准库后，从项目根目录运行以下命令。项目选项包括 `--safe` 和 `--without-K`。

```sh
agda src/EBO/Proof.agda +RTS -M6G -RTS
agda src/EBO/Barrier.lagda.md +RTS -M6G -RTS
```

## 引用

见 [`CITATION.bib`](CITATION.bib)。

## 许可证

[CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/deed.zh-hans)，全文见 [`LICENSE`](LICENSE)。© 2026 Bedrock Institute.
