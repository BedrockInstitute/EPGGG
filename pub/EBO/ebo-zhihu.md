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

树一经构造，沿树递归的根据便已具备。要确定这棵树表示多大的序数，还须另作论证。前文折叠函数的一次[订正](https://github.com/choukh/agda-googology/blob/main/src/OCF/BTBO.lagda.md)只改了四行代码。两版都通过了停机检查，序数值却分别估计为 $\psi(\Omega_\omega)$ 和 $\psi(\Omega_\Omega)$，两者都未经形式化证明。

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

在不诉诸 LPO 的前提下，绕过这一壁垒有三种取舍。

| 放宽的要求 | 做法 | 代价 |
|:---|:---|:---|
| 保留旧下标为精确初始段 | 用有限的记号表示下标 | 须另证记号的良基性 |
| 为所有旧下标添加共同严格上界 | 只用可数下标（前文） | 无法用 $\Omega$ 本身作下标 |
| **有界三歧性** | **折叠时不比较下标（本文）** | 须重新设计高阶极限的折叠 |

本文选择第三条。若能直接从目标层选取分枝域，再对原分枝族**重新索引**，便可省去下标比较。

设原分枝族为 $g:A\to X$，逐枝折叠的映射为 $v:X\to Y$。若目标层允许以 $B$ 取极限，只须再给出一个反向的映射 $u:B\to A$，就能构造新的分枝族

$$
B\xrightarrow{\ u\ }A\xrightarrow{\ g\ }X\xrightarrow{\ v\ }Y.
$$

这正是 $\operatorname{Hom}$ 在各层布劳威尔树类型上的双函子性

$$
\operatorname{Hom}(A,X)\longrightarrow\operatorname{Hom}(B,Y),
\qquad g\longmapsto v\circ g\circ u.
$$

问题由此分成两步。目标层允许哪些分枝域 $B$？怎样构造映射 $u$？

## 3　树如何指定分枝域

只用零和后继生成的有限树构成[自然数](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Tree/Naturals.lagda.md) $\mathbb{N}$，即 $X\mapsto 1+X$ 的初始代数。加入以自然数为分枝域的极限，便得到通常的布劳威尔树 $\mathcal{B}$，即下列函子的初始代数

$$
F(X)=1+X+X^{\mathbb{N}}.
$$

这里 $X^{\mathbb{N}}$ 允许任意可数序列。现在可以把刚得到的 $\mathcal{B}$ 也用作分枝域，在 $F(X)$ 中再添一项 $X^{\mathcal{B}}$。

要将这一原则推广到任意层，我们让**树本身充当下标**。下标树 $\mathcal{T}_\infty$ 有四种形式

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

沿目标下标树的路径就能读出第 2 节所需的分枝域 $B$。不同路径即使终点相同，也分别计作一次出现。

下标树允许任意可数序列。各层 $\mathcal{T}_i$ 则要求可数极限的相邻项满足结构步进关系。加上任一非零树便能前进一步，故任意一列非零树都可以取部分和的极限，即**可数和**。

## 4　下标塔与不动点

要表示 $\Omega_\Omega$，须先构造一个表示 $\Omega$ 的下标 $i$，再在第 $i$ 层选出一棵树 $\Omega(i)$。

### 平移的复合与拼接

在同一层，计算 $x+y$ 只须把 $y$ 中本层的零叶换成 $x$。若两棵树来自不同的层，又怎样把它们接起来？

把 $x\in\mathcal{T}_i$ 中的零解释为下标 $a$，后继和极限照原样在下标上进行，便得到**下标平移**

$$
\rho_x:\mathcal{T}_\infty\longrightarrow\mathcal{T}_\infty,
\qquad \rho_x(a)=a+_i x.
$$

来自不同层的树都作用在同一个 $\mathcal{T}_\infty$ 上，因而它们的平移可以直接复合。我们希望用一棵树表示这个复合。

设 $i_c$ 是 $i$ 的直接分枝，$y\in\mathcal{T}_{i_c}$ 非零。在第 $i$ 层引入**拼接** $x+\iota_c(y)$，以 $x$ 为唯一分枝，以 $(c,y)$ 为标记。它对下标的作用由下式给出

$$
\rho_{x+\iota_c(y)}=\rho_y\circ\rho_x.
$$

取 $x=0$ 就得到**提升** $\iota_c(y)$。由于 $\rho_0$ 是恒等映射，提升保持 $y$ 对下标的作用。

### 用一层树生成下一个下标

后继 $i+1$ 只有一枝 $i$。把分枝域从单点扩到整层 $\mathcal{T}_i$，令第 $z$ 枝为 $\rho_z(i)$，则零枝仍为 $i$。由此得到塔的递推算子 $T$。从零迭代后继再取极限得到 $\omega$。将后继换成 $T$，便得到下标塔及其形式极限

$$
T(i)=\sup_{z\in\mathcal{T}_i}\rho_z(i),\qquad
\tau_n=T^n(0),\qquad
\widehat{\Lambda}=\sup_{n<\omega}\tau_n.
$$

按树的结构步进关系，$\widehat{\Lambda}$ 的全部严格前驱恰好构成含零且对 $T$ 封闭的最小类。

再从序数算术看，若第 $\alpha$ 层的树在 $\Omega_{\alpha+1}$ 中共尾，左加 $\alpha$ 后仍然共尾。于是考虑 $t_0=0$、$t_{n+1}=\Omega_{t_n+1}$。当 $n\ge1$ 时，$a_n\le t_n<a_{n+1}$，两座序数塔的极限同为 $\Lambda$。这解释了 $T$ 的选取。第 7 节的定理不依赖这一共尾性假设。

### 在每一层选出一棵树

用 $\Omega_\alpha$ 表示序数，$\Omega(i)$ 表示第 $i$ 层选出的树。比较头两层的极限

$$
\omega=\lim_{n<\omega}(n+1),\qquad
\Omega(1)=\lim_{z\in\mathcal{T}_0}\iota(z+1).
$$

两式都遍历前一层的树，把每棵树的后继放到新的一层。一般地，令 $\Omega(0)=1$，$\Omega(i+1)=\lim_{z\in\mathcal{T}_i}\iota(z+1)$。

在极限下标处，先把各枝对应的树提升到本层，再按原分枝域合成。高阶极限仍取高阶极限，可数极限则取可数和。对塔的第一步和整个塔分别应用这一原则，得到

$$
\begin{aligned}
\Omega(\tau_1)&=\lim_{z\in\mathcal{T}_0}\iota_z\bigl(\Omega(0+_0 z)\bigr),\\
\Omega(\widehat{\Lambda})&=\sum_{n<\omega}\iota_n\bigl(\Omega(\tau_n)\bigr).
\end{aligned}
$$

第一式给出本文表示 $\Omega_\Omega$ 的树。由不动点等式 $\Omega_\Lambda=\Lambda$，我们选取第二式作为塌缩的自变量。

## 5　同一折叠的三种解释

第 3 节中，树的生成规则决定了函子 $F$。对通常的布劳威尔树，给出一个 $F$-代数

$$
1+A+A^{\mathbb{N}}\longrightarrow A,
$$

就是在 $A$ 中指定零、后继和可数极限的解释。由初始性，从 $\mathcal{B}$ 到 $A$ 有唯一的代数同态，称为**折叠**。

本文用同一个折叠定义下标平移、塌缩和快速增长层级。先比较三者对基本构造的解释。

| 树的构造 | 下标平移 | 塌缩 | 快速增长层级 |
|:---|:---|:---|:---|
| 零 | 初始下标 | 非零初值 | 后继函数 |
| 后继 | 后继 | 右乘 $\omega$ | 迭代 $n\mapsto f^n(n)$ |
| 可数极限 | 取极限 | 取可数和 | 对角取值 $n\mapsto f_n(n)$ |

快速增长层级把可数树解释为自然数上的函数。塌缩则把树送到指定的一层，其算术原型是 $x\mapsto\beta\cdot\omega^x$，其中 $\beta>0$。右乘 $\omega$ 即取常值序列的可数和。对于拼接，相应的算术恒等式是

$$
\beta\cdot\omega^{x+y}=(\beta\cdot\omega^x)\cdot\omega^y.
$$

与平移一样，先折叠前缀，再以所得结果为初值继续折叠。

最终要把 $\Omega(\widehat{\Lambda})$ 塌缩成可数树。但要从以 $\mathcal{T}_k$ 为分枝域的高阶极限中选枝，又须得到第 $k$ 层的树。因此我们同时定义**到每一层的塌缩**，各层初值随前缀同时更新。取 $\Omega(j)$ 为第 $j$ 层的标准初值，相应的塌缩记为 $\Phi_j$。特别地，$\Omega(0)=1$，故 $\Phi_0$ 在可数树上给出 $x\mapsto\omega^x$ 的树表示。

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

**例。** 取第 4 节的 $x=\Omega(1)$，则 $k=0$，$g(z)=\iota(z+1)$。于是 $z_{n+1}=\Phi_0(z_n+1)$。记 $z_n$ 的序数值为 $\xi_n$，便有

$$
\xi_0=0,\qquad \xi_{n+1}=\omega^{\xi_n+1},\qquad
\sup_{n<\omega}\xi_n=\varepsilon_0.
$$

这些严格递增的 $\omega$ 幂之和也等于其上确界，故 $\Phi_0(\Omega(1))$ 的序数值恰为 $\varepsilon_0$。

### 以整层树为分枝域

一般地，每条非空路径 $q:j\to m$ 都允许在目标层以 $\mathcal{T}_m$ 取极限。第 2 节的第二个问题是，如何由第 $m$ 层的树选出原来的一枝？

**把它塌缩到第 $k$ 层即可。** 在第 2 节的复合中取 $u=\Phi_k$、$v=\Phi_j$，便得到

$$
\mathcal{T}_m\xrightarrow{\ \Phi_k\ }\mathcal{T}_k
\xrightarrow{\ g\ }\mathcal{T}_i
\xrightarrow{\ \Phi_j\ }\mathcal{T}_j.
$$

每次出现 $q$ 因而贡献一个极限 $\lim_q(\Phi_j\circ g\circ\Phi_k)$。沿目标下标的路径树自下而上合成这些项，最后加上可数部分 $\sum_{n<\omega}\Phi_j(g(z_n))$，便得到 $\Phi_j(x)$。

同一对路径还给出了递归的根据。反向选枝把源层与目标层从 $(i,j)$ 换成 $(m,k)$。交换后一对的次序，两者便分别沿非空路径 $p:i\to k$ 和 $q:j\to m$ 下降。整个过程无须比较下标。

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

最后，依照本系列的惯例，将第 5 节的快速增长层级应用于上述闭项，得到大数

$$
\mathbf{f}_{\Phi_0(\Omega(\widehat{\Lambda}))}(99).
$$

## 参考文献

- Wilfried Buchholz. [A new system of proof-theoretic ordinal functions](https://epub.ub.uni-muenchen.de/3841/1/3841.pdf).
- Denis Maksudov. [The extended Wilfried Buchholz’s functions](https://sites.google.com/site/travelingtotheinfinity/the-extension-of-buchholz-s-function).
- Peter Dybjer, Anton Setzer. [The extended predicative Mahlo universe in Martin-Löf type theory](https://doi.org/10.1093/logcom/exad022).
- Nicolai Kraus, Fredrik Nordvall Forsberg, Chuangjie Xu. [Type-Theoretic Approaches to Ordinals](https://arxiv.org/abs/2208.03844). 定理 53 讨论商化的布劳威尔树上的三歧性与 LPO 的关系。
