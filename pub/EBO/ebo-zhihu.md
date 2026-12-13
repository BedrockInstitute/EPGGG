# 形式化大数数学 (3.1 - 扩展 Buchholz 序数)

> 交流 QQ 群 893531731  
> 项目仓库 [BedrockInstitute/EPGGG](https://github.com/BedrockInstitute/EPGGG)  
> 闭项的定义 [布劳威尔树、折叠与大数](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Tree.lagda.md)  
> 序数值的确定 [序数记号](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Notation.lagda.md)、[定理陈述](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Statement.lagda.md)、[证明](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Proof.agda)

**摘要**　[前文](https://zhuanlan.zhihu.com/p/1918753452965761875)将所构造的布劳威尔树的序数值估计为 $\psi(\Omega_\Omega)$，并称这一序数为布劳威尔树壁垒序数（BTBO）。本文突破了这一壁垒。我们在扩展直谓的类型论中构造了一个布劳威尔树闭项，并以扩展 Buchholz 记号为参照，证明其序数值恰为**扩展 Buchholz 序数**（EBO）

$$
\mathrm{EBO}=\psi_0(\Lambda),\qquad
\Lambda=\min\{\alpha\mid\Omega_\alpha=\alpha\}.
$$

构造的关键在于让树本身指定高阶极限的分枝域，再用折叠本身选枝，从而无须比较下标。从树的定义到大数只用 160 行 Agda 代码，完全独立于序数记号。闭项的构造和序数值的双向比较均已无公理地完成。

## 1　扩展直谓性与修改版纲领

前文的纲领有三条，即序数先行、理想计算机可运行、保证停机。我们接受潜无穷。对一个具体的大数，断言它存在，意味着定义它的计算在理想计算机上经过有限步便会终止。

停机检查核实定义是否遵循给定的递归规则。这些规则本身又何以成立？依照 Martin-Löf 的**意义解释**，归纳类型的生成规则给出了在其上递归的根据。要构造布劳威尔树 $\lim_n x_n$，须能对任意自然数 $n$ 给出一棵树 $x_n$。因此定义 $F(\lim_n x_n)$ 时，可以使用各枝上的递归结果 $F(x_n)$。

例如，取 $x_n$ 为零的第 $n+1$ 次后继。只用自然数递归就能给出每一枝，无须预设包含待构造的极限在内的全体树。这体现了**直谓性**的要求。与 Feferman 和 Schütte 以 $\Gamma_0$ 为界的直谓性分析相比，Martin-Löf 意义下的**扩展直谓性**还接受良基树、宇宙和归纳-递归定义等构造。关于 Mahlo 宇宙的例子，参见 [Dybjer 与 Setzer（2024）](https://doi.org/10.1093/logcom/exad022)。

树一经构造，沿树递归的根据便已具备。要确定这棵树表示多大的序数，还须另作论证。 前文折叠函数的一次[订正](https://github.com/choukh/agda-googology/blob/main/src/OCF/BTBO.lagda.md)只改了四行代码。两版都通过了停机检查，序数值却分别估计为 $\psi(\Omega_\omega)$ 和 $\psi(\Omega_\Omega)$，两者都未经形式化证明。

要考察扩展直谓的构造原则本身有多强，我们还须在同一框架内证明所达到的序数。为此，将纲领修订如下。

1. **构造闭项**　在扩展直谓的类型论中，以布劳威尔树为基本对象，通过树自身的构造、递归与折叠定义表示大序数的闭项，再由树上的快速增长层级计算大数。构造本身须保证停机。
2. **建立精确对应**　在同一框架内，证明闭项的序数值与指定的序数记号或某一理论的证明论序数精确对应。
3. **推广到更强的理论**　逐级重复前两步，长远目标是为尚无已知扩展直谓归约的理论给出这样的归约。

闭项是没有自由变量的项。第一条还要求考察它如何生成。理论与记号可以启发构造、校准强度，但仅将枚举证明或读取序数记号所得的关系展开成树，仍不足以满足第一条。本文中，下标由树生成，取枝由树上的折叠给出。

第一步包含原纲领的三项要求。大数的存在性不依赖于第二步的证明。**本文对 EBO 完成了前两步。**

为表示同一个序数，记号一侧须证明沿前驱和基本列展开的过程良基，树一侧的良基性则由构造保证。下表不计标准库、空行、注释和独立的壁垒定理（195 行）。

| 内容 | 代码行数 |
|:---|---:|
| **布劳威尔树闭项的定义（含大数）** | **160** |
| **序数记号的定义与良基性证明** | **1,663** |
| 定理陈述（含陈述所用的记号定义） | 119 |
| 有限树与自然数的同构及计算律 | 73 |
| 上下界证明（含两种记号表示的对应） | 2,651 |
| 合计 | 4,666 |

## 2　下标扩张的壁垒

约定 $\Omega_0=1$，对 $\alpha>0$ 令 $\Omega_\alpha=\aleph_\alpha$，简记 $\Omega_1=\Omega$。前文将塌缩所得的可数序数反复用作下标。要达到 EBO，须进一步让 $\Omega$ 本身作下标，依次形成 $\Omega_\Omega$、$\Omega_{\Omega_\Omega}$ 等。这个**下标塔**的极限正是 $\alpha\mapsto\Omega_\alpha$ 的最小不动点

$$
a_0=1,\qquad a_{n+1}=\Omega_{a_n},\qquad
\Lambda=\sup_{n<\omega}a_n.
$$

困难出在高阶极限。以 $\mathcal{T}_i$ 表示第 $i$ 层布劳威尔树的类型。在前文的构造中，$k<i$ 时允许用整层 $\mathcal{T}_k$ 作分枝域，形成极限 $\lim_{z\in\mathcal{T}_k}g(z)$。将它折叠到较低的第 $j$ 层时，能否保留原分枝域取决于 $k<j$ 是否成立。

由于 $k$ 和 $j$ 都小于 $i$，前文只需要**有界三歧性**，即能比较有共同严格上界的任意两个下标。然而，一旦加入一个高于所有旧下标的元素，比较就适用于任意两个旧下标。

**[壁垒定理](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Barrier.lagda.md)**　若扩张保留旧下标为精确初始段，并给它们添加一个共同严格上界，则有界三歧性蕴含有限全知原理（LPO）。

突破口在于改变取枝的方式。设原分枝族为 $g:A\to X$，逐枝折叠的映射为 $v:X\to Y$。即使目标层不允许以 $A$ 取极限，只要它允许以 $B$ 取极限，且能给出映射 $u:B\to A$，就可以**重新索引**

$$
B\xrightarrow{\ u\ }A\xrightarrow{\ g\ }X\xrightarrow{\ v\ }Y,
\qquad g\longmapsto v\circ g\circ u.
$$

这是 $\operatorname{Hom}$ 在各层布劳威尔树类型上的双函子性。由此，比较下标的问题化为两个构造问题。目标层允许哪些分枝域 $B$？怎样给出反向的映射 $u$？

## 3　树如何指定分枝域

只用零和后继生成的树都是有限链 $S^n(0)$，组成[自然数](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Tree/Naturals.lagda.md) $\mathbb{N}$。以这些树作分枝域，得到可数布劳威尔树 $\mathcal{T}_0$。再以整个 $\mathcal{T}_0$ 作分枝域，便能在 $\mathcal{T}_1$ 中构造表示 $\Omega$ 的树。

要反复使用这一原则，我们让**树本身充当下标**。下标树的类型记为 $\mathcal{T}_\infty$，其构造为

$$
0,\qquad i+1,\qquad \sup_{n<\omega}i_n,\qquad
\sup_{z\in\mathcal{T}_k}i_z.
$$

这里 $\sup$ 表示形式极限。每生成一个下标 $k$，便按它的构造定义一层 $\mathcal{T}_k$，随即可以用这一层作分枝域生成新的下标。这是一个**归纳-递归定义**。

### 下标的出现

在 $i=k+1$ 中，$k$ 是唯一的分枝。在 $i=\sup_{z\in\mathcal{T}_k}i_z$ 中，即使每个 $i_z$ 都是零，$k$ 也已经出现在分枝域中。这两种出现都应允许我们在 $\mathcal{T}_i$ 中使用 $\mathcal{T}_k$。

因此，从 $i$ 向每条直接分枝 $i_c$ 引一条边。若分枝域为 $\mathcal{T}_k$，再向 $k$ 引一条边。称非空有限路径 $p:i\to k$ 为 $k$ 在 $i$ 中的一次**出现**。每次出现都给出一种高阶极限

$$
g:\mathcal{T}_k\longrightarrow\mathcal{T}_i
\quad\Longmapsto\quad \lim_p g\in\mathcal{T}_i.
$$

这就回答了第 2 节的第一个问题。目标层允许哪些高阶极限，可以直接从下标树上读出。即使终点相同，不同路径仍给出不同的出现。

### 从一层到下一层

若 $i_c$ 是 $i$ 的直接分枝，还可以把 $\mathcal{T}_{i_c}$ 中的非零树 $y$ **提升**到 $\mathcal{T}_i$ 中，记为 $\iota_c(y)$。下面两个极限都遍历前一层的树，把每棵树的后继放到新的一层中

$$
\omega=\lim_{n<\omega}(n+1),\qquad
\Omega(1)=\lim_{z\in\mathcal{T}_0}\iota(z+1).
$$

在同一层，左加 $x$ 就是把右项中本层的零叶换成 $x$。跨层时，我们把提升来的 $y$ 接在本层的 $x$ 之后，称为**拼接**，记作 $x+\iota_c(y)$。

下标树允许任意可数序列，而在 $\mathcal{T}_i$ 中取可数极限，要求相邻两项满足结构步进关系。由于加上任一非零树总能前进一步，任意一列非零树的部分和都可以取极限。这个极限就是它们的**可数和**。

## 4　下标塔与不动点

要表示 $\Omega_\Omega$，我们先要构造一个表示 $\Omega$ 的下标 $i$，再在第 $i$ 层选出一棵树 $\Omega(i)$。

### 用一层树生成下一个下标

每棵树 $x\in\mathcal{T}_i$ 都给出一个**下标平移** $a\mapsto a+_i x$。只须把树中的零解释为下标 $a$，后继与极限照原样在下标上进行。遇到拼接，就依次施行两个平移

$$
a+_i\bigl(x+\iota_c(y)\bigr)=(a+_i x)+_{i_c}y.
$$

普通后继 $i+1$ 只有一枝 $i$。把分枝域从单点扩到整层 $\mathcal{T}_i$，令第 $z$ 枝为 $i+_i z$，则零枝仍为 $i$。由此得到塔的递推算子 $T$。从零开始反复取后继，再取极限得到 $\omega$。同样地，从零迭代 $T$，便得到下标塔及其形式极限

$$
T(i)=\sup_{z\in\mathcal{T}_i}(i+_i z),\qquad
\tau_n=T^n(0),\qquad
\widehat{\Lambda}=\sup_{n<\omega}\tau_n.
$$

这个构造的动机可以用通常的序数算术来说明。若第 $\alpha$ 层的树在 $\Omega_{\alpha+1}$ 中共尾，左加 $\alpha$ 后仍然共尾。相应地，考虑 $t_0=0$、$t_{n+1}=\Omega_{t_n+1}$。当 $n\ge1$ 时，$a_n\le t_n<a_{n+1}$，故两座序数塔有同一极限 $\Lambda$。第 7 节的定理不依赖这一共尾性假设。

### 在每一层选出一棵树

以下用 $\Omega_\alpha$ 表示序数，用 $\Omega(i)$ 表示第 $i$ 层选出的树。令 $\Omega(0)=1$，并将第 3 节构造 $\Omega(1)$ 的方法推广到任意后继下标

$$
\Omega(i+1)=\lim_{z\in\mathcal{T}_i}\iota(z+1).
$$

在极限下标处，先把各枝对应的树提升到本层，再按原分枝域合成。高阶极限仍取高阶极限，可数极限则取可数和。对塔的第一步和整个塔分别应用这一原则，得到

$$
\begin{aligned}
\Omega(\tau_1)&=\lim_{z\in\mathcal{T}_0}\iota_z\bigl(\Omega(0+_0 z)\bigr),\\
\Omega(\widehat{\Lambda})&=\sum_{n<\omega}\iota_n\bigl(\Omega(\tau_n)\bigr).
\end{aligned}
$$

第一式给出本文表示 $\Omega_\Omega$ 的树。由不动点等式 $\Omega_\Lambda=\Lambda$，我们选取第二式作为塌缩的自变量。

## 5　从平移到塌缩

上节的平移是一次**折叠**。为零、后继、极限等构造各指定一种解释，便可沿树递归求出整棵树的像。现在要将 $\Omega(\widehat{\Lambda})$ 折叠成可数树。我们称这一过程为**塌缩**。

在通常的序数算术中，平移的原型是 $x\mapsto a+x$，塌缩的原型则是 $x\mapsto\beta\cdot\omega^x$，其中 $\beta>0$。后者把零送到 $\beta$，把后继变为右乘 $\omega$，把严格递增序列的极限变为相应各项的可数和。两种运算处理拼接的方式完全平行

$$
\begin{aligned}
a+(x+y)&=(a+x)+y,\\
\beta\cdot\omega^{x+y}&=(\beta\cdot\omega^x)\cdot\omega^y.
\end{aligned}
$$

也就是说，先折叠前缀，再以所得结果为初值继续折叠。

高阶极限带来一个新的要求。若原来的分枝域为 $\mathcal{T}_k$，要在折叠过程中选出一枝，就需要得到第 $k$ 层的树。因此，即使最终只想得到一棵可数树，也要同时定义**到每一层的塌缩**。各层的初值随前缀同时更新。以每层选出的树 $\Omega(j)$ 为该层的标准初值，记由此得到的第 $j$ 层塌缩为 $\Phi_j$。特别地，$\Omega(0)=1$，故 $\Phi_0$ 在可数树上给出 $x\mapsto\omega^x$ 的树表示。

## 6　用折叠本身选枝

设 $x=\lim_p g$，其中 $p:i\to k$，$g:\mathcal{T}_k\to\mathcal{T}_i$。以下只看从标准初值出发的情形。

### 从一枝得到下一枝

将任意一枝 $g(z)$ 塌缩到第 $k$ 层，所得的树恰好又能作为 $g$ 的参数。因此从零枝开始，就能逐次选出可数多枝

$$
z_0=0,\qquad z_{n+1}=\Phi_k(g(z_n)).
$$

第零层只容许可数极限。将选出的各枝塌缩到这一层并取可数和，便得到

$$
\Phi_0(x)=\sum_{n<\omega}\Phi_0(g(z_n)).
$$

**例。** 取第 3 节的 $x=\Omega(1)$，则 $k=0$，$g(z)=\iota(z+1)$。于是 $z_{n+1}=\Phi_0(z_n+1)$。记 $z_n$ 的序数值为 $\xi_n$，便有

$$
\xi_0=0,\qquad \xi_{n+1}=\omega^{\xi_n+1},\qquad
\sup_{n<\omega}\xi_n=\varepsilon_0.
$$

这些严格递增的 $\omega$ 幂之和也等于其上确界，故 $\Phi_0(\Omega(1))$ 的序数值恰为 $\varepsilon_0$。

### 以整层树为分枝域

若将目标改为第一层，除了上述可数列，还可以用整个 $\mathcal{T}_0$ 取极限。一般地，每条非空路径 $q:j\to m$ 都提供一个可用的分枝域 $\mathcal{T}_m$。现在回到第 2 节的第二个问题。怎样由 $u\in\mathcal{T}_m$ 选出原来的一枝？

**只须把 $u$ 塌缩到第 $k$ 层。** 于是第 2 节的复合具体化为

$$
\mathcal{T}_m\xrightarrow{\ \Phi_k\ }\mathcal{T}_k
\xrightarrow{\ g\ }\mathcal{T}_i
\xrightarrow{\ \Phi_j\ }\mathcal{T}_j.
$$

对所得的分枝族取极限，每次出现 $q$ 就给出一项。沿目标下标的路径树自下而上合成这些项，最后加上可数部分 $\sum_{n<\omega}\Phi_j(g(z_n))$，便得到第 $j$ 层的塌缩。

同一对路径还给出了递归的根据。原来的塌缩从第 $i$ 层到第 $j$ 层，反向选枝的塌缩从第 $m$ 层到第 $k$ 层。将后一对下标交换次序，就得到两条沿下标树下降的非空路径 $p:i\to k$ 和 $q:j\to m$。整个过程无须比较下标。

## 7　闭项与上下界定理

将第 4 节得到的树塌缩到第零层，便得到本文的**闭项**

$$
\boxed{\Phi_0\bigl(\Omega(\widehat{\Lambda})\bigr)\in\mathcal{T}_0}.
$$

下界说明，重新索引后所取的分枝仍足以达到 EBO。上界说明，即使计入所有出现的贡献，也不会超过 EBO。

取第 2 节的下标塔 $(a_n)$。设 $h=(h_n)_{n<\omega}$，其中 $h_n$ 是记号 $\psi_0(a_n)$ 的良基性证明。记

$$
R(h)=\lim_{n<\omega}\llbracket\psi_0(a_n)\rrbracket_{h_n},
$$

其中每一枝是依照 $h_n$ 沿前驱和基本列展开的布劳威尔树。以 $\lvert x\rvert$ 表示从可数树 $x$ 中略去步进证明所得的布劳威尔树，以 $\preceq$ 表示序数值的比较。

**上下界定理**　存在这样的证明族，且对任意这样的 $h$ 都有

$$
R(h)\preceq
\left\lvert\Phi_0\bigl(\Omega(\widehat{\Lambda})\bigr)\right\rvert
\preceq R(h).
$$

因此，闭项 $\Phi_0\bigl(\Omega(\widehat{\Lambda})\bigr)$ 的序数值恰为 $\psi_0(\Lambda)$。与闭项的构造一样，[记号的良基性](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/WellFoundedness.agda)、[下界](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/LowerBound.agda)和[上界](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/UpperBound.agda)均在扩展直谓的框架内证出。

## 8　大数

最后，在可数树上再作一次折叠。将零解释为后继函数，后继解释为迭代，可数极限解释为对角取值，便得到快速增长层级 $\mathbf{f}$。依照本系列的惯例，取

$$
\mathbf{f}_{\Phi_0(\Omega(\widehat{\Lambda}))}(99).
$$

## 参考文献

- Wilfried Buchholz. [A new system of proof-theoretic ordinal functions](https://epub.ub.uni-muenchen.de/3841/1/3841.pdf).
- Denis Maksudov. [The extended Wilfried Buchholz’s functions](https://sites.google.com/site/travelingtotheinfinity/the-extension-of-buchholz-s-function).
- Peter Dybjer, Anton Setzer. [The extended predicative Mahlo universe in Martin-Löf type theory](https://doi.org/10.1093/logcom/exad022).
- Nicolai Kraus, Fredrik Nordvall Forsberg, Chuangjie Xu. [Type-Theoretic Approaches to Ordinals](https://arxiv.org/abs/2208.03844). 定理 53 讨论商化的布劳威尔树上的三歧性与 LPO 的关系。
