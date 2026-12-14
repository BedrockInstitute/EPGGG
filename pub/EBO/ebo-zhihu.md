# 形式化大数数学 (3.1 - 扩展 Buchholz 序数)

> 交流 QQ 群 893531731  
> 项目仓库 [BedrockInstitute/EPGGG](https://github.com/BedrockInstitute/EPGGG)  
> 显式构造 [布劳威尔树、折叠与大数](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Tree.lagda.md)  
> 序数值的确定 [序数记号](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Notation.lagda.md)、[定理陈述](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Statement.lagda.md)、[证明](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Proof.agda)

**摘要**　[前文](https://zhuanlan.zhihu.com/p/1918753452965761875)将所构造的布劳威尔树的序数值估计为 $\psi(\Omega_\Omega)$，并称这一序数为布劳威尔树壁垒序数（BTBO）。本文突破了这一壁垒。我们在扩展直谓的类型论中显式构造了一棵布劳威尔树，并以扩展 Buchholz 记号为参照，证明其序数值恰为**扩展 Buchholz 序数**（EBO）

$$
\mathrm{EBO}=\psi_0(\Lambda),\qquad
\Lambda=\min\{\alpha\mid\Omega_\alpha=\alpha\}.
$$

树的结构决定了基本列可用的指标集。利用折叠对基本列重新索引，整个构造便无须比较下标。从树的定义到大数只用 160 行 Agda 代码，完全独立于序数记号。树的构造和上下界的证明均未引入额外公理。

## 1　扩展直谓性与修改版纲领

前文的纲领有三条，即序数先行、理想计算机可运行、保证停机。我们接受潜无穷。对一个具体的大数，断言它存在，意味着定义它的计算在理想计算机上经过有限步便会终止。

用无穷树定义大数，计算何以能在有限步内结束？以表示 $\omega$ 的树为例。第 $n$ 枝从零出发，取 $n+1$ 次后继。各枝的长度没有共同的有限上界，但无论选哪一枝，沿它向下走都只需有限步。

只凭自然数和后继运算就能给出任意一枝，无须预设包含这棵树在内的全体树。这体现了**直谓性**的要求。依照 Martin-Löf 的**意义解释**，树的生成规则也给出了沿树递归的根据。

**扩展直谓性**保留这一要求，扩展的是可接受的构造原则。例如，起初我们用自然数指定一枝。布劳威尔树的生成规则一经给出，就可以用一棵布劳威尔树指定更高一层树的一枝。

接受良基树、宇宙和归纳-递归定义等构造原则，就可以超出 Feferman 和 Schütte 所分析的直谓性界限 $\Gamma_0$。沿着这条思路，[Dybjer 与 Setzer（2024）](https://doi.org/10.1093/logcom/exad022) 已在 Martin-Löf 类型论的扩展中给出了 Mahlo 宇宙的扩展直谓构造。

然而，构造出 Mahlo 宇宙，并不意味着我们已经知道如何写出与这一强度相应的大数。**扩展直谓大数数学**所关心的正是这个问题。给定一个理论，能否在扩展直谓的框架内显式构造一棵表示其证明论序数的布劳威尔树，再由这棵树算出大数？

计算能够终止，树的序数值却未必如预期。前文折叠函数的一次[订正](https://github.com/choukh/agda-googology/blob/main/src/OCF/BTBO.lagda.md)只改了四行代码。两版都通过了停机检查，序数值却分别估计为 $\psi(\Omega_\omega)$ 和 $\psi(\Omega_\Omega)$，两者都未经形式化证明。

为使构造与证明遵循同一套扩展直谓原则，我们将纲领修订如下。

1. **显式构造序数**　在扩展直谓的类型论中，依照布劳威尔树的生成规则，运用递归与折叠，显式构造一棵表示大序数的布劳威尔树。树的定义须为闭项。再由树上的快速增长层级计算大数。整个构造不得依赖额外公理，停机性须由构造本身保证。
2. **建立精确对应**　在同一框架内，证明这棵树所表示的序数与指定的序数记号或某一理论的证明论序数精确对应。证明同样不得依赖额外公理。
3. **推广到更强的理论**　逐级重复前两步，长远目标是为尚无已知扩展直谓归约的理论给出这样的归约。

第一条关乎树的生成方式。理论与记号可以启发构造、校准强度，但仅将枚举证明或读取序数记号所得的关系展开成树，仍不足以满足第一条。本文用树作下标，也用树上的折叠选取基本列中的项。

第一步包含原纲领的三项要求。大数的存在性不依赖于第二步的证明。**本文对 EBO 完成了前两步。**

上下界定理表明，两种表示的序数值相同。定义扩展 Buchholz 记号并证明沿前驱和基本列展开的过程良基，共用了 1,663 行 Agda 代码。布劳威尔树的良基性由构造本身保证。**从树的定义到 EBO 的树表示，连同最后的大数定义，只用 160 行，不及前者的十分之一。**

证明两种构造的序数值相同所用的代码另计。下表不计标准库、空行、注释和独立的壁垒定理（195 行）。

| 内容 | 代码行数 |
|:---|---:|
| **EBO 的树表示（含大数定义）** | **160** |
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

通常的基本列以自然数为指标。前文从共尾度出发，将这一概念推广到不可数极限序数。

记第 $i$ 层布劳威尔树的类型为 $\mathcal{T}_i$。在前文的构造中，若 $k<i$，第 $i$ 层便允许以第 $k$ 层的全体树为指标，形成高阶极限

$$
\lim_{z\in\mathcal{T}_k}g(z),\qquad g:\mathcal{T}_k\longrightarrow\mathcal{T}_i.
$$

我们称 $g$ 为该形式极限的**广义基本列**（下文简称基本列），称 $\mathcal{T}_k$ 为其**指标集**。这里不要求各项按序数值严格递增，因而指标集的大小未必反映所得序数的共尾度。

困难出在折叠。按前文的规则，将这个极限折叠到较低的第 $j$ 层时，能否沿用原指标集取决于 $k<j$ 是否成立。

由于 $k$ 和 $j$ 都小于 $i$，前文只需要**有界三歧性**，即能比较有共同严格上界的任意两个下标。然而，一旦加入一个高于所有旧下标的元素，比较就适用于任意两个旧下标。

**[壁垒定理](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Barrier.lagda.md)**　若扩张保留旧下标为精确初始段，并给它们添加一个共同严格上界，则有界三歧性蕴含有限全知原理（LPO）。

针对定理的三个前提，可以考虑以下三种取舍。

| 放宽的要求 | 做法 | 代价 |
|:---|:---|:---|
| 保留旧下标为精确初始段 | 用有限的记号表示下标 | 须另证记号的良基性 |
| 为所有旧下标添加共同严格上界 | 只用可数下标（前文） | 无法用 $\Omega$ 本身作下标 |
| **有界三歧性** | **折叠时不比较下标（本文）** | 须重新设计高阶极限的折叠 |

本文选择第三条。既然困难在于判定原指标集能否沿用，我们就从目标层允许的指标集出发，对原基本列**重新索引**。

设原基本列为 $g:A\to X$，折叠为 $v:X\to Y$。若目标层允许以 $B$ 为指标集，只须给出映射 $u:B\to A$，就能选取原基本列中的项并逐项折叠，得到以 $B$ 为指标的族

$$
B\xrightarrow{\ u\ }A\xrightarrow{\ g\ }X\xrightarrow{\ v\ }Y.
$$

这正是 $\operatorname{Hom}$ 在各层布劳威尔树类型上的双函子性

$$
\operatorname{Hom}(A,X)\longrightarrow\operatorname{Hom}(B,Y),
\qquad g\longmapsto v\circ g\circ u.
$$

由此引出两个问题。目标层允许哪些指标集 $B$？怎样构造映射 $u$，为每个新指标选取原基本列中的一项？

## 3　基本列的指标集

只用零和后继生成的有限树构成[自然数](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Tree/Naturals.lagda.md) $\mathbb{N}$，即 $X\mapsto 1+X$ 的初始代数。加入以自然数为指标的极限，便得到通常的布劳威尔树 $\mathcal{B}$，即下列函子的初始代数

$$
F(X)=1+X+X^{\mathbb{N}}.
$$

这里 $X^{\mathbb{N}}$ 表示 $X$ 中的全体可数序列。若进一步允许以刚构造出的布劳威尔树为指标取极限，就在 $F(X)$ 中再添一项 $X^{\mathcal{B}}$。

要将这一原则推广到任意层，我们让**树本身充当下标**。下标树 $\mathcal{T}_\infty$ 有四种形式

$$
0,\qquad i+1,\qquad \sup_{n<\omega}i_n,\qquad
\sup_{z\in\mathcal{T}_k}i_z.
$$

这里 $\sup$ 表示形式极限。每生成一个下标 $k$，便按它的构造定义一层 $\mathcal{T}_k$，随即可以用这一层的树为指标取极限，生成新的下标。这是一个**归纳-递归定义**。

### 下标的出现

给定下标 $i$，怎样从它的构造中读出可用的指标集？若 $i=k+1$，则 $k$ 是 $i$ 的直接子树。若 $i=\sup_{z\in\mathcal{T}_k}i_z$，即使每个 $i_z$ 都是零，指定指标集 $\mathcal{T}_k$ 时也已经用到了 $k$。两种情形下，我们都允许在第 $i$ 层以 $\mathcal{T}_k$ 为指标集取极限。

因此，从 $i$ 向每棵直接子树 $i_c$ 引一条边。若基本列的指标集为 $\mathcal{T}_k$，再向 $k$ 引一条边。称非空有限路径 $p:i\to k$ 为 $k$ 在 $i$ 中的一次**出现**。每次出现都给出一种高阶极限

$$
g:\mathcal{T}_k\longrightarrow\mathcal{T}_i
\quad\Longmapsto\quad \lim_p g\in\mathcal{T}_i.
$$

这就回答了第 2 节的第一个问题。目标下标 $j$ 的每条非空路径 $q:j\to m$ 都给出一个可用的指标集 $B=\mathcal{T}_m$。不同路径即使终点相同，也分别计作一次出现。

下标树允许任意可数序列。各层 $\mathcal{T}_i$ 则要求可数基本列的相邻项满足由树的构造规则定义的步进关系。右加任一非零树便可前进一步，故任意一列非零树都可以取部分和的极限，即**可数和**。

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

设 $i_c$ 是 $i$ 的直接子树，$y\in\mathcal{T}_{i_c}$ 非零。在第 $i$ 层引入**拼接** $x+\iota_c(y)$，以 $x$ 为唯一的直接子树，以 $(c,y)$ 为标记。它对下标的作用由下式给出

$$
\rho_{x+\iota_c(y)}=\rho_y\circ\rho_x.
$$

取 $x=0$ 就得到**提升** $\iota_c(y)$。由于 $\rho_0$ 是恒等映射，提升保持 $y$ 对下标的作用。

### 用一层树生成下一个下标

后继 $i+1$ 只有一棵直接子树 $i$。现在让 $z$ 遍历 $\mathcal{T}_i$，以 $\rho_z(i)$ 为基本列的第 $z$ 项。第零项恰为 $\rho_0(i)=i$。由此得到塔的递推算子 $T$。从零迭代后继再取极限得到 $\omega$。将后继换成 $T$，便得到下标塔及其形式极限

$$
T(i)=\sup_{z\in\mathcal{T}_i}\rho_z(i),\qquad
\tau_n=T^n(0),\qquad
\widehat{\Lambda}=\sup_{n<\omega}\tau_n.
$$

按第 3 节所说的步进关系，$\widehat{\Lambda}$ 的全部严格前驱恰好构成含零且对 $T$ 封闭的最小类。

再从序数算术看，若第 $\alpha$ 层的树在 $\Omega_{\alpha+1}$ 中共尾，左加 $\alpha$ 后仍然共尾。于是考虑 $t_0=0$、$t_{n+1}=\Omega_{t_n+1}$。当 $n\ge1$ 时，$a_n\le t_n<a_{n+1}$，两座序数塔的极限同为 $\Lambda$。这解释了 $T$ 的选取。第 7 节的定理不依赖这一共尾性假设。

### 在每一层选出一棵树

用 $\Omega_\alpha$ 表示序数，$\Omega(i)$ 表示第 $i$ 层选出的树。比较头两层的极限

$$
\omega=\lim_{n<\omega}(n+1),\qquad
\Omega(1)=\lim_{z\in\mathcal{T}_0}\iota(z+1).
$$

两式都遍历前一层的树，把每棵树的后继放到新的一层。一般地，令 $\Omega(0)=1$，$\Omega(i+1)=\lim_{z\in\mathcal{T}_i}\iota(z+1)$。

在极限下标处，先把基本列各项对应的树提升到本层。高阶极限沿用原指标集取极限，可数极限则取可数和。对塔的第一步和整个塔分别应用这一原则，得到

$$
\begin{aligned}
\Omega(\tau_1)&=\lim_{z\in\mathcal{T}_0}\iota_z\bigl(\Omega(0+_0 z)\bigr),\\
\Omega(\widehat{\Lambda})&=\sum_{n<\omega}\iota_n\bigl(\Omega(\tau_n)\bigr).
\end{aligned}
$$

第一式给出本文表示 $\Omega_\Omega$ 的树。由不动点等式 $\Omega_\Lambda=\Lambda$，我们选取第二式作为塌缩的自变量。

## 5　同一折叠的三种解释

回顾第 3 节中通常的布劳威尔树。给出一个 $F$-代数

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

最终要把 $\Omega(\widehat{\Lambda})$ 塌缩成可数树。若遇到基本列 $g:\mathcal{T}_k\to\mathcal{T}_i$，要选取其中一项，就须先给出第 $k$ 层的一棵树。因此我们同时定义**到每一层的塌缩**，各层初值随前缀同时更新。取 $\Omega(j)$ 为第 $j$ 层的标准初值，相应的塌缩记为 $\Phi_j$。特别地，$\Omega(0)=1$，故 $\Phi_0$ 在可数树上给出 $x\mapsto\omega^x$ 的树表示。

## 6　用折叠本身选枝

设 $x=\lim_p g$，其中 $p:i\to k$，$g:\mathcal{T}_k\to\mathcal{T}_i$。以下只看从标准初值出发的情形。

### 以自然数为指标

将 $g(z)$ 塌缩到第 $k$ 层，所得的树恰好又能充当下一项的指标。从零开始迭代，便得到第 2 节所需的映射 $u:\mathbb{N}\to\mathcal{T}_k$，其中 $u(n)=z_n$

$$
z_0=0,\qquad z_{n+1}=\Phi_k(g(z_n)).
$$

第零层只允许取可数极限。将选出的各项塌缩到这一层，以部分和为基本列，便得到可数和

$$
\Phi_0(x)=\sum_{n<\omega}\Phi_0(g(z_n)).
$$

**例。** 取第 4 节的 $x=\Omega(1)$，则 $k=0$，$g(z)=\iota(z+1)$。于是 $z_{n+1}=\Phi_0(z_n+1)$。记 $z_n$ 的序数值为 $\xi_n$，便有

$$
\xi_0=0,\qquad \xi_{n+1}=\omega^{\xi_n+1},\qquad
\sup_{n<\omega}\xi_n=\varepsilon_0.
$$

这些严格递增的 $\omega$ 幂之和也等于其上确界，故 $\Phi_0(\Omega(1))$ 的序数值恰为 $\varepsilon_0$。

### 以整层树为指标

若目标下标有非空路径 $q:j\to m$，还可以取 $B=\mathcal{T}_m$。此时需要一个映射 $u:\mathcal{T}_m\to\mathcal{T}_k$。

**塌缩本身就给出了这个映射。** 在第 2 节的复合中取 $u=\Phi_k$、$v=\Phi_j$，便得到

$$
\mathcal{T}_m\xrightarrow{\ \Phi_k\ }\mathcal{T}_k
\xrightarrow{\ g\ }\mathcal{T}_i
\xrightarrow{\ \Phi_j\ }\mathcal{T}_j.
$$

每条非空路径 $q$ 因而给出一个极限 $\lim_q(\Phi_j\circ g\circ\Phi_k)$。沿目标下标的路径树自下而上合成这些项，最后加上可数部分 $\sum_{n<\omega}\Phi_j(g(z_n))$，便得到 $\Phi_j(x)$。

这个复合也说明了递归何以成立。选取原基本列中的一项时，须将第 $m$ 层的树塌缩到第 $k$ 层。与原来的两层相比，$k$ 和 $m$ 分别沿非空路径 $p:i\to k$ 和 $q:j\to m$ 下降，整个过程无须比较下标。

## 7　EBO 的树表示与上下界定理

将第 4 节构造的树塌缩到第零层，得到一棵可数的布劳威尔树

$$
\boxed{\Phi_0\bigl(\Omega(\widehat{\Lambda})\bigr)\in\mathcal{T}_0}.
$$

下界说明，重新索引后选出的各项仍足以达到 EBO。上界说明，即使计入每条非空路径给出的极限，这棵树的序数值也不会超过 EBO。

取第 2 节的下标塔 $(a_n)$。设 $h=(h_n)_{n<\omega}$，其中 $h_n$ 是记号 $\psi_0(a_n)$ 的良基性证明。记

$$
R(h)=\lim_{n<\omega}\llbracket\psi_0(a_n)\rrbracket_{h_n},
$$

其中第 $n$ 枝由记号 $\psi_0(a_n)$ 依照 $h_n$ 沿前驱和基本列展开而成。为比较两种表示，记 $\lvert x\rvert$ 为略去可数树 $x$ 中的步进证明后所得的布劳威尔树，记 $s\preceq t$ 表示 $s$ 的序数值不超过 $t$ 的序数值。

**上下界定理**　存在这样的证明族，且对任意这样的 $h$ 都有

$$
R(h)\preceq
\left\lvert\Phi_0\bigl(\Omega(\widehat{\Lambda})\bigr)\right\rvert
\preceq R(h).
$$

因此，树 $\Phi_0\bigl(\Omega(\widehat{\Lambda})\bigr)$ 的序数值恰为 $\psi_0(\Lambda)$。[记号的良基性](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/WellFoundedness.agda)、[下界](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/LowerBound.agda)和[上界](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/UpperBound.agda)均在扩展直谓的框架内证出。

## 8　大数

依照本系列的惯例，最后将第 5 节的快速增长层级应用于这棵树，得到

$$
\mathbf{f}_{\Phi_0(\Omega(\widehat{\Lambda}))}(99).
$$

## 参考文献

- Wilfried Buchholz. [A new system of proof-theoretic ordinal functions](https://epub.ub.uni-muenchen.de/3841/1/3841.pdf).
- Denis Maksudov. [The extended Wilfried Buchholz’s functions](https://sites.google.com/site/travelingtotheinfinity/the-extension-of-buchholz-s-function).
- Peter Dybjer, Anton Setzer. [The extended predicative Mahlo universe in Martin-Löf type theory](https://doi.org/10.1093/logcom/exad022).
- Nicolai Kraus, Fredrik Nordvall Forsberg, Chuangjie Xu. [Type-Theoretic Approaches to Ordinals](https://arxiv.org/abs/2208.03844). 定理 53 讨论商化的布劳威尔树上的三歧性与 LPO 的关系。
