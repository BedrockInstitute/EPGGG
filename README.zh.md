# 扩展直谓大数数学（EPGGG）

[English](README.md) · **中文** · [日本語](README.ja.md)

[![typecheck](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml/badge.svg)](https://github.com/BedrockInstitute/EPGGG/actions/workflows/typecheck.yml)

EPGGG（Extended Predicative Googology）用 Agda 研究两个问题。我们凭什么相信一个大数的计算会停？用来定义它的序数究竟有多大？

## 什么是扩展直谓大数数学

大数数学（googology）研究大数的定义与比较。本项目先构造序数，再用树上的快速增长层级定义自然数。序数值衡量构造达到的层级。实际算出的自然数还取决于极限处的基本列。

直谓性要求自下而上地构造对象，定义不能诉诸包含该对象的总体。Feferman 与 Schütte 对直谓性的分析以 $`\Gamma_0`$ 为界。我们采用 Martin-Löf 意义下的**扩展直谓性**，接受良基树、宇宙和归纳-递归定义等构造，因而可以超出 $`\Gamma_0`$。关于这种立场及其在 Mahlo 宇宙中的应用，见 [Dybjer 与 Setzer（2024）](https://doi.org/10.1093/logcom/exad022)。

## 纲领

记 $`A`$ 为构造出的树，$`T`$ 为目标理论，$`S`$ 为构造与证明实际使用的类型论片段。上下界都指 $`A`$ 的序数的上下界。

| 步骤 | 做什么 | 保证什么 |
|---|---|---|
| **1. 构造** | 依照布劳威尔树的生成规则，运用递归与折叠，显式写出表示大序数的闭项 $`A`$，再由树上的快速增长层级计算大数 | 大数存在，计算必定停机 |
| **2. 对应** | **2a 或 2b，任选其一**，上下界都要证 | $`A`$ 的大小得到精确刻画 |
| **2a. 对应序数记号** | **下界**：记号的序数值不超过 $`A`$<br>**上界**：$`A`$ 不超过记号的序数值 | $`A`$ 与记号的序数值相等 |
| **2b. 对应理论** | **下界**：$`T`$ 能证明良基的原始递归线序都确实良基，且序型不超过 $`A`$<br>**上界**：给出一族 $`T`$ 能证明良基的原始递归线序，$`A`$ 不超过其序型的上确界 | $`A`$ 等于 $`T`$ 的证明论序数，并由下界得到 $`T`$ 到 $`S`$ 的扩展直谓归约 |
| **3. 推进** | 对更强的理论重复前两步，直至尚无已知扩展直谓归约的理论，此时须选 2b | 为这样的理论给出扩展直谓归约 |
| **外部核验**（可选） | 在更强的元理论中，用经典推理证明通常定义下 $`T`$ 的证明论序数等于 $`A`$ | 独立核验 $`A`$ 的大小，不能代替以上各步 |

前三步都在扩展直谓的类型论内部完成，不依赖额外公理。

第一步要求考察这棵树如何生成。中间表示可以携带额外信息，只要能在类型论内部将它按布劳威尔树的构造逐层分解，沿分枝递归，并保持序数值。理论和序数记号可以启发构造，也可以用来校准强度。仅将枚举证明或读取序数记号所得的关系展开为树，仍不足以满足第一步。Agda 能检查类型和停机性，这一方法上的要求还须考察定义本身。

**扩展直谓归约**要求 $`S`$ 证明 $`T`$ 的一致性，且 $`T`$ 的 $`\Pi^0_2`$ 定理都在 $`S`$ 中成立。当 $`T`$ 含有初等算术，并能证明有限线序良基时，2b 的下界便给出这样的归约。$`S`$ 的规则须逐条列出，均有扩展直谓的辩护，并核对构造与证明都在其中。$`T`$ 本身可以含有非直谓原理。

## 根本问题

**扩展直谓的构造原理最多能到哪里？**

对一组写明的规则，这是一个数学问题：它们能构造多大的序数？纲领中的构造从下方逼近答案，上界则须在这组规则之外证明。

扩展直谓性本身并不是一个固定的形式系统。现有规则不足以到达更强的理论时，需要提出新的构造原理，并从意义上说明它为何仍是自下而上的。Mahlo 宇宙就是这样的例子。这类原理是否有最终的界限，仍是开放的问题。

纲领的每一步都不以回答这个问题为前提，但每次推进都会为它提供新的证据。

## 现状

对**扩展 Buchholz 序数（EBO）** $`\psi_0(\Lambda)`$，我们已完成前两步，其中 $`\Lambda`$ 是 $`\alpha\mapsto\Omega_\alpha`$ 的最小不动点。两步都没有引入公理。

第一步，[Tree.lagda.md](src/EBO/Tree.lagda.md) 不借助任何序数记号，显式构造了布劳威尔树 `ψ₀ Λ`，Agda 检查了由它定义的大数 `FGH (ψ₀ Λ) 99` 的终止性。第二步，[Statement.lagda.md](src/EBO/Statement.lagda.md) 陈述这棵树与扩展 Buchholz 记号给出的 EBO 序数值相同，[Proof.agda](src/EBO/Proof.agda) 给出证明。记号的值由基本列展开而得，[OrderType.agda](src/EBO/OrderType.agda) 证明它等于可数标准形的序型。

有限树、下标树和各层序数树共用同一构造。零与后继生成有限树 `ℕ`。再允许以有限树为自变量、相邻两项满足结构步进的可数基本列，就得到可数层 $`\mathcal{T}_0`$。塌缩的后继规则需要可数和，所以可数层是塌缩的最低目标。最后，快速增长层级将可数树折叠成有限树上的自映射，在 $`99`$ 处取值便得到有限树 `BigNumber.big`。

[有限树与自然数](src/EBO/Tree/Naturals.lagda.md) 给出 `ℕ` 与标准自然数 `Nat.ℕ` 的同构，证明它保持加法与严格序，并验证快速增长层级在标准自然数上的零、后继和极限三条计算律。

下标树中的路径决定了基本列可用的定义域，折叠本身给出重新索引所需的映射，因而无须比较下标。[壁垒定理](src/EBO/Barrier.lagda.md) 说明，若保留原有的可数下标为精确初始段，并给它们添加一个共同严格上界，则有界三歧性蕴含 LPO。

第三步仍是长期目标。关于 $`\Pi^1_1`$ 超限递归的证明论分析，参见 [Rathjen（2010，第 12、16 节）](https://eprints.whiterose.ac.uk/id/eprint/76751/)。

## 本地检查

核对 EBO 的序数值定理时，需审读 [Tree](src/EBO/Tree.lagda.md) 中的树构造、[Notation](src/EBO/Notation.lagda.md) 中的参照记号，以及 [Statement](src/EBO/Statement.lagda.md) 中的解释、比较关系和定理陈述。第一条命令检查主证明，涵盖有限树与自然数的同构。第二条命令检查记号的值等于序型，第三条命令单独检查壁垒定理。

- [Agda](https://github.com/agda/agda/releases/tag/v2.8.0.2) 2.8.0.2
- [Agda 标准库](https://github.com/agda/agda-stdlib/releases/tag/v2.4) 2.4

在 Agda 中注册上述版本的标准库后，从项目根目录运行以下命令。项目选项包括 `--safe` 和 `--without-K`。

```sh
agda src/EBO/Proof.agda +RTS -M6G -RTS
agda src/EBO/OrderType.agda +RTS -M6G -RTS
agda src/EBO/Barrier.lagda.md +RTS -M6G -RTS
```

## 引用

见 [`CITATION.bib`](CITATION.bib)。

## 许可证

[CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/deed.zh-hans)，全文见 [`LICENSE`](LICENSE)。© 2026 Bedrock Institute.
