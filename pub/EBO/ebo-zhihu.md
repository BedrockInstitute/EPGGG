# 形式化大数数学 (3.1 - 扩展 Buchholz 序数)

> 交流 QQ 群 893531731  
> 项目仓库 [BedrockInstitute/EPGGG](https://github.com/BedrockInstitute/EPGGG)  
> 闭项的定义 [布劳威尔树、折叠与大数](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Tree.lagda.md)  
> 序数值的确定 [序数记号](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Notation.lagda.md)、[定理陈述](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Statement.lagda.md)、[证明](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Proof.agda)

**摘要**　[前文](https://zhuanlan.zhihu.com/p/1918753452965761875)将所构造的布劳威尔树的序数值估计为 $\psi(\Omega_\Omega)$，并称这一序数为布劳威尔树壁垒序数（BTBO）。本文突破了这一壁垒。在扩展直谓的类型论中，我们构造了一个布劳威尔树闭项，并以扩展 Buchholz 记号为参照，证明其序数值恰为**扩展 Buchholz 序数**（extended Buchholz ordinal，EBO）

$$
\mathrm{EBO}=\psi_0(\Lambda),\qquad
\Lambda=\min\{\alpha\mid\Omega_\alpha=\alpha\}.
$$

困难在于，若保留原下标为精确初始段并在其上增添一个严格上界，前文折叠所需的有界三歧性就蕴含有限全知原理（LPO）。本文利用 $\operatorname{Hom}$ 的双函子性，使得整个折叠过程无须比较下标。闭项的构造和序数值的双向比较均已在 Agda 中无公理地完成。

## 1　扩展直谓性与修改版纲领

前文提出的纲领有三条，即序数先行、理想计算机可运行、保证停机。后两条表达了我们对大数存在性的理解。我们接受潜无穷。一个大数的存在性，是指定义它的计算在理想计算机上经过有限步便会终止。

要在实际计算之前断定其终止，须说明所用的递归原理何以成立。即使一个定义已经通过了证明助理的停机检查，这个问题仍然有意义。检查器核实定义是否遵循给定的规则，规则本身的正当性则需要数学上的解释。

我们采纳 Martin-Löf 的**意义解释**（meaning explanation）。一个归纳类型的意义首先由它的典范元如何生成来说明。以布劳威尔树为例，引入可数极限 $\lim_n x_n$ 时，须给出一个方法，对任意 $n\in\mathbb{N}$ 构造第 $n$ 枝 $x_n$。相应地，在树上递归定义 $F$ 时，可以用各枝上的递归结果 $F(x_n)$ 定义 $F(\lim_n x_n)$。树的生成规则由此给出了在树上作递归的根据。

例如，取 $x_n$ 为零的第 $n+1$ 次后继。仅凭自然数递归便能给出任意一枝，无须先假定包含待构造的极限在内的全体树已经给定。定义一个对象时不诉诸包含该对象的既成总体，这正是**直谓性**（predicativity）的要求。

自下而上的构造能达到何种强度，取决于所接受的生成原则。Feferman 与 Schütte 对直谓性的分析以 $\Gamma_0$ 为界。Martin-Löf 意义下的**扩展直谓性**（extended predicativity）还接受良基树、宇宙及下文要用的归纳-递归定义等构造，因而可以超出 $\Gamma_0$。关于 Mahlo 宇宙的例子，参见 [Dybjer 与 Setzer（2024）](https://doi.org/10.1093/logcom/exad022)。

在这一立场下，树一经构造，沿树递归的依据便已具备。确定树的序数值却是另一项数学工作。前文的折叠函数曾作过一次[订正](https://github.com/choukh/agda-googology/blob/main/src/OCF/BTBO.lagda.md)。订正前后只差四行代码，两版定义都通过了停机检查，而相应的序数值分别估计为 $\psi(\Omega_\omega)$ 和 $\psi(\Omega_\Omega)$。这两个估计都未经形式化证明。

我们希望考察扩展直谓的构造原则本身所能达到的序数强度。为此，既要在这些原则下构造表示大序数的树，也要在同一范围内证明它所表示的序数究竟有多大。这是我们修订纲领的主要动机。

1. **构造闭项**　在扩展直谓的类型论中构造表示大序数的闭项，即不含自由变量的项，并由此计算大数。
2. **建立精确对应**　在同一框架内，证明闭项的序数值与指定的序数记号或某一理论的证明论序数精确对应。
3. **推广到更强的理论**　逐级重复前两步，长远目标是为尚无已知扩展直谓归约的理论给出这样的归约。

在这份**扩展直谓大数数学**的纲领中，第一步包含了原纲领的三项要求。大数的存在性不依赖于第二步的证明。**本文对 EBO 完成了前两步。**

下表按数学内容统计本次形式化的 Agda 代码行数。每个模块只计一次，不计标准库、空行和注释。

| 内容 | 代码行数 |
|:---|---:|
| **布劳威尔树闭项的定义（含大数）** | **154** |
| **序数记号的定义与良基性证明** | **1,663** |
| 定理陈述（含陈述所用的记号定义） | 117 |
| 上下界证明（含两种记号表示的对应） | 2,552 |
| 合计 | 4,486 |

表中前两行对应于同一序数的两种构造。记号一侧须定义项、前驱和基本列，再证明沿这些规则的展开良基，共用 1,663 行。布劳威尔树的良基性由其归纳构造保证，从序数闭项到大数的全部定义只用 154 行，且不依赖序数记号。下文主要阐述这 154 行所包含的数学内容，关于序数值只陈述上下界定理。

## 2　下标扩张与高阶极限

沿用通常的记法，令 $\Omega_0=1$，对 $\alpha>0$ 令 $\Omega_\alpha=\aleph_\alpha$，并简记 $\Omega_1=\Omega$。前文从可数序数 $x$ 出发，将折叠所得的 $\psi(\Omega_x)$ 再用作下标，如此迭代并取极限，估计其值为 $\psi(\Omega_\Omega)$。这时每次实际使用的下标仍然可数。要构造 EBO，则须允许 $\Omega$ 本身作下标，进而形成序列

$$
a_0=1,\qquad a_{n+1}=\Omega_{a_n},\qquad
\Lambda=\sup_{n<\omega}a_n.
$$

这里 $\Lambda$ 是 $\alpha\mapsto\Omega_\alpha$ 的最小不动点。由可数下标过渡到这一序列，主要的困难出现在高阶极限的折叠上。

以 $\mathcal{T}_i$ 表示第 $i$ 层布劳威尔树的类型。前文的构造中，每个 $k<i$ 都给出一种**高阶极限**

$$
\lim_{z\in\mathcal{T}_k}g(z)\in\mathcal{T}_i,\qquad
g:\mathcal{T}_k\longrightarrow\mathcal{T}_i.
$$

下标 $k$ 决定分枝族 $g$ 的定义域 $\mathcal{T}_k$，索引 $z\in\mathcal{T}_k$ 则指定其中的一枝 $g(z)$。

将此极限折叠到第 $j$ 层（$j<i$）时，若 $k<j$，第 $j$ 层仍容许以 $\mathcal{T}_k$ 为索引集的极限，故可逐枝折叠后取同类极限。否则须另取可数多枝。计算依赖于下标的**有界三歧性**（bounded trichotomy），即由 $k<i$ 及 $j<i$ 可判定 $k<j$、$k=j$、$j<k$ 三者中何者成立。

**[壁垒定理](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Barrier.lagda.md)**　设带严格序的下标类型 $I$ 以前文的可数下标为精确初始段，并含有一个严格大于所有旧下标的元素。则 $I$ 的有界三歧性蕴含**有限全知原理**（limited principle of omniscience，LPO）

$$
\forall s:\mathbb{N}\to\{0,1\},\qquad
(\exists n\,s(n)=1)\lor(\forall n\,s(n)=0).
$$

这里的析取按构造意义理解，第一支须给出见证 $n$。初始段的精确性是指，省略保序嵌入后，对旧下标的任一基本列 $f$ 及任意 $z\in I$，由 $z<\lim_n f(n)$ 能得到某个 $n$ 使 $z<f(n)$。

事实上，共同的严格上界使任意两个旧下标都可比较。给定 $s$，在旧下标中取 $\omega=\lim_n n$ 及 $v=\lim_n v_n$，其中

$$
v_n=\begin{cases}
n & \forall k\le n,\ s(k)=0,\\
\omega+n+1 & \exists k\le n,\ s(k)=1.
\end{cases}
$$

这条严格递增的基本列由有限搜索给出。若 $\omega<v$，精确性给出 $\omega<v_n$ 的见证 $n$，从而可在前 $n+1$ 位中找到一个 $1$。若 $v<\omega$，同理得 $v<n$，与所有有限数都小于 $v$ 矛盾。若 $v=\omega$，则 $s$ 恒为零，因为任一非零项都将导致 $\omega<v$。

前文之所以要比较下标，是为了判定目标层是否容许以原来的索引集取极限。若允许对分枝族**重新索引**，便可免去这一判定。

设原来的分枝族为 $g:A\to X$，逐枝折叠的映射为 $v:X\to Y$。若目标层容许以 $B$ 为索引集取极限，只须给出一个映射 $u:B\to A$，即可构造所需的分枝族

$$
B\xrightarrow{\ u\ }A\xrightarrow{\ g\ }X\xrightarrow{\ v\ }Y,
\qquad g\longmapsto v\circ g\circ u.
$$

与 $u$ 预复合得到以 $B$ 为索引集的分枝族 $b\mapsto g(u(b))$，再与 $v$ 后复合便得到 $b\mapsto v(g(u(b)))$。这正是 $\operatorname{Hom}(A,X)$ 对 $A$ 的逆变性和对 $X$ 的协变性。

前文保留原索引集的规则对应于 $B=A$、$u=\mathrm{id}_A$。下文将从目标层的下标读出所有容许的索引集 $B$，并用折叠本身构造相应的映射 $u$。

## 3　下标与树的归纳-递归定义

第零层的树由零、后继及可数极限生成。以 $n$ 兼记零的第 $n$ 次后继，则

$$
\omega=\lim_{n\in\mathbb{N}}(n+1)\in\mathcal{T}_0.
$$

将基本列的索引集由 $\mathbb{N}$ 换为 $\mathcal{T}_0$，并以 $\iota$ 表示从第零层到第一层的提升，得到

$$
\Omega(1)=\lim_{z\in\mathcal{T}_0}\iota(z+1)\in\mathcal{T}_1.
$$

下文用 $\Omega_\alpha$ 表示序数，用 $\Omega(i)$ 表示在下标 $i$ 处构造的树。例如，$\Omega(1)$ 是表示 $\Omega_1$ 的树。要进一步表示 $\Omega_\Omega$，还须构造一个表示 $\Omega$ 的下标。这就需要把以树为索引的极限引入下标的构造。

**下标与出现。**　生成下标的运算为零、后继、可数极限及以树为索引的极限，分别记为

$$
0,\qquad i+1,\qquad \sup_{n<\omega}i_n,\qquad
\sup_{z\in\mathcal{T}_k}i_z.
$$

此处 $\sup$ 表示形式构造，无须在下标上预设线序。每生成一个下标 $k$，就按其构造递归地给出相应的树类型 $\mathcal{T}_k$，从而又可用 $\mathcal{T}_k$ 生成新的下标。这是一个**归纳-递归定义**（inductive-recursive definition）。

把下标看作有向图的顶点。从 $i$ 向它的每个直接分枝 $i_c$ 引一条边，其中后继的唯一分枝是它的前驱。若 $i=\sup_{z\in\mathcal{T}_k}i_z$，还须从 $i$ 向决定索引集 $\mathcal{T}_k$ 的下标 $k$ 引一条边。

从 $i$ 到 $m$ 的一条非空路径 $p:i\to m$ 称为 $m$ 在 $i$ 中的一次**出现**。两个下标之间可以有多条路径。例如在 $\sup_{z\in\mathcal{T}_0}0$ 中，$0$ 既是索引集 $\mathcal{T}_0$ 的下标，又是每一枝的值。

**出现与高阶极限。**　每条非空路径 $p:i\to m$ 都允许在 $\mathcal{T}_i$ 中取以 $\mathcal{T}_m$ 为索引集的极限。记 $\mathcal{P}_i$ 为从 $i$ 出发的非空路径的集合，$\partial p$ 为路径 $p$ 的终点。第 $i$ 层容许的高阶极限由以下多项式函子描述

$$
\mathcal{H}_i(X)=\coprod_{p\in\mathcal{P}_i}
\operatorname{Hom}(\mathcal{T}_{\partial p},X).
$$

在容器（container）的语言中，$p$ 是形状，$\mathcal{T}_{\partial p}$ 是该形状的位置类型。每个 $(p,g)\in\mathcal{H}_i(\mathcal{T}_i)$ 给出一棵树 $\lim_p g$。路径明确时，也写作 $\lim_{z\in\mathcal{T}_m}g(z)$。

**提升与拼接。**　记 $\mathcal{T}_i^+=\mathcal{T}_i\setminus\{0\}$。每个直接分枝 $i_c$ 给出一个提升映射

$$
\iota_c:\mathcal{T}_{i_c}^+\longrightarrow\mathcal{T}_i^+.
$$

为了说明提升的定义，先考虑它与加法的关系。同层加法 $x+y$ 由对 $y$ 的递归给出，即将 $y$ 中本层的零替换为 $x$。要定义 $x+\iota_c(y)$，则遇到一个类型上的困难。树 $y$ 的零属于第 $i_c$ 层，不能直接替换为第 $i$ 层的 $x$。

因此把形式和 $x+\iota_c(y)$ 本身作为第 $i$ 层的一棵树，称为**拼接**。其中 $x\in\mathcal{T}_i$，$y\in\mathcal{T}_{i_c}^+$。取 $x=0$ 即得提升 $\iota_c(y)$。左加一棵树时只需改变同层的前缀，故

$$
w+\bigl(x+\iota_c(y)\bigr)=(w+x)+\iota_c(y).
$$

至此，每层树有零、后继、可数极限、由非空路径确定的高阶极限，以及由直接分枝确定的拼接。下标 $0$ 没有非空路径，故第零层恰有前三种构造。

**可数极限与可数和。**　树的可数极限 $\lim_n x_n$ 要求相邻两项满足步进关系 $x_n\leadsto x_{n+1}$。这一关系与树同时归纳生成。它是满足下列条件的最小传递关系。

- 零可步进到任一非零树。
- 可数极限的每一枝都可步进到该极限。对高阶极限 $\lim_p g$，只规定 $g(0)\leadsto\lim_p g$。
- 同时左加一棵树保持步进关系。对非零树，沿同一直接分枝作提升也保持步进关系。

下标的可数极限没有相应的限制，因而由一族下标逐项构造的树未必能直接取极限。所需的统一构造是**取部分和的极限**。设 $x_n$ 均非零，令 $s_0=x_0$，$s_{n+1}=s_n+x_{n+1}$。由 $0\leadsto x_{n+1}$ 及左加保持步进，得 $s_n\leadsto s_{n+1}$。因此总能定义

$$
\sum_{n<\omega}x_n:=\lim_n s_n.
$$

这一约定将同时用于下标塔的实现和折叠的定义。

## 4　下标塔及其对应的树

构造 $\Omega_\Omega$ 所需的两个 $\Omega$ 分属不同的类型。内层的 $\Omega$ 是下标，外层的 $\Omega$ 则是从下标到树的运算。以下分别定义这两个方向的构造。

**树对下标的作用。**　任给一棵树 $x$，以任意下标 $j$ 为起点，将 $x$ 的零解释为 $j$，后继解释为下标的后继，两种极限解释为具有相同索引集的下标极限。所得的下标记为 $j\oplus x$。例如

$$
j\oplus\omega=\sup_{n<\omega}(j+n+1).
$$

对于拼接，先由 $x$ 作用于 $j$，再以所得的下标为起点解释 $y$，即

$$
j\oplus\bigl(x+\iota_c(y)\bigr)=(j\oplus x)\oplus y.
$$

因此，拼接在下标上的作用就是两个变换的复合。特别地，右端的两次作用可以来自不同层的树。

现在令 $z$ 取遍第 $i$ 层的树。将所有 $i\oplus z$ 作为分枝，便得到一个新下标。以 $0$ 为起点迭代这一构造，定义

$$
\tau_0=0,\qquad
\tau_{n+1}=\sup_{z\in\mathcal{T}_{\tau_n}}(\tau_n\oplus z),
\qquad
\widehat{\Lambda}=\sup_{n<\omega}\tau_n.
$$

这里特意区分形式下标 $\widehat{\Lambda}$ 和序数 $\Lambda$。为说明这一定义的动机，暂按通常的序数算术估算。若第 $\alpha$ 层的树的序数值在 $\Omega_{\alpha+1}$ 中共尾，则从 $\alpha$ 出发作上述加法，再取上确界，所得仍为 $\Omega_{\alpha+1}$。据此考虑序列

$$
t_0=0,\qquad t_{n+1}=\Omega_{t_n+1}.
$$

与第 2 节的 $a_{n+1}=\Omega_{a_n}$ 相比，下标多了一个后继。但对 $n\ge 1$，归纳可得 $a_n\le t_n<a_{n+1}$，故两列有相同的极限 $\Lambda$。闭项的定义及最终的上下界定理均不以这一共尾性假设为前提。

**由下标构造树。**　记第 $i$ 层中表示 $\Omega$ 数的树为 $\Omega(i)$。从 $\Omega(0)=1$ 开始，第 3 节中由 $\omega$ 到 $\Omega(1)$ 的构造直接推广为

$$
\Omega(i+1)=\lim_{z\in\mathcal{T}_i}\iota(z+1).
$$

对于极限下标，先将各枝对应的树提升到本层。以树为索引时，可直接取高阶极限。以自然数为索引时，则取可数和。因此

$$
\begin{aligned}
\Omega\left(\sup_{z\in\mathcal{T}_k}i_z\right)
  &=\lim_{z\in\mathcal{T}_k}\iota_z\bigl(\Omega(i_z)\bigr),\\
\Omega\left(\sup_{n\in\mathbb{N}}i_n\right)
  &=\sum_{n<\omega}\iota_n\bigl(\Omega(i_n)\bigr).
\end{aligned}
$$

第一式中，从 $\sup_{z\in\mathcal{T}_k}i_z$ 到 $k$ 的那条边保证了右端的高阶极限有定义。特别地，

$$
\tau_1=\sup_{z\in\mathcal{T}_0}(0\oplus z),\qquad
\Omega(\tau_1)=\lim_{z\in\mathcal{T}_0}\iota_z\bigl(\Omega(0\oplus z)\bigr).
$$

这就是本文对 $\Omega_\Omega$ 采用的树构造。对整个下标塔，每个 $\tau_n$ 都是 $\widehat{\Lambda}$ 的直接分枝。因此可以用提升映射 $\iota_n$ 将各层的树 $\Omega(\tau_n)$ 送到同一层，再作序数和。

$$
\Omega(\widehat{\Lambda}) = \sum_{n<\omega} \iota_n\bigl(\Omega(\tau_n)\bigr).
$$

记从第 $0$ 项加到第 $n$ 项的部分和为 $S_n$。根据第 3 节中可数和的定义，$S_n$ 正是 $\Omega(\widehat{\Lambda})$ 的第 $n$ 枝。由不动点等式 $\Omega_\Lambda=\Lambda$，我们选取 $\Omega(\widehat{\Lambda})$ 作为折叠的自变量。

## 5　带初值的折叠

先考虑第零层。在通常的序数算术中，映射 $x\mapsto\omega^x$ 把后继变为右乘 $\omega$，把严格递增基本列的极限变为相应的 $\omega$ 幂之和。任取 $\beta>0$，同样的递归从 $\beta$ 出发便给出 $x\mapsto\beta\cdot\omega^x$。允许初值变化的意义在于恒等式

$$
\beta\cdot\omega^{x+y}
=(\beta\cdot\omega^x)\cdot\omega^y.
$$

因此，折叠一个和可以分两次完成，第一次的结果作为第二次的初值。这使第 4 节中拼接的复合律也适用于折叠。

一般地，给每一层 $j$ 指定非零初值 $F_j\in\mathcal{T}_j$。将第 $i$ 层的树 $x$ 折叠到第 $j$ 层所得的树记为 $\Phi_j^F(x)$。由于高阶极限的不同部分需要折叠到不同的层，我们同时考虑所有目标层，将所得的一族树记为 $F\cdot x$，即

$$
(F\cdot x)_j=\Phi_j^F(x).
$$

零、后继和可数极限的折叠由上述序数运算给出

$$
\begin{aligned}
\Phi_j^F(0)&=F_j,\\
\Phi_j^F(x+1)&=\sum_{n<\omega}\Phi_j^F(x),\\
\Phi_j^F\left(\lim_n x_n\right)&=\sum_{n<\omega}\Phi_j^F(x_n).
\end{aligned}
$$

第二式的右端是常值序列的和。拼接的规则与下标加法并列如下，两式均按先 $x$ 后 $y$ 的次序复合。

$$
\begin{aligned}
j\oplus\bigl(x+\iota_c(y)\bigr)&=(j\oplus x)\oplus y,\\
F\cdot\bigl(x+\iota_c(y)\bigr)&=(F\cdot x)\cdot y.
\end{aligned}
$$

第二式按各分量理解。计算其中任一分量时，只需用到目标层和源下标中各次出现所对应的初值。以下取 $F_j=\Omega(j)$ 为标准初值，相应的折叠简记为 $\Phi_j$。特别地，第零层上的步进保证基本列的序数值严格递增，因而 $\Phi_0$ 在这一层上按序数值给出 $x\mapsto\omega^x$。

## 6　高阶极限的折叠

设 $p:i\to k$ 是一条非空路径，$x=\lim_p g$，其中 $g:\mathcal{T}_k\to\mathcal{T}_i$。记

$$
G_m(z)=\Phi_m^F(g(z)).
$$

第零层只能取可数极限，因此先从分枝族 $g$ 中选出一个可数序列。这一构造适用于每一层。若目标层还允许取高阶极限，再按第 2 节的方法对 $g$ 重新索引。

**可数部分。**　取 $m=k$ 时，$G_k$ 恰为 $\mathcal{T}_k$ 上的自映射。从零开始迭代这一映射，定义

$$
z_0=0,\qquad z_{n+1}=G_k(z_n),\qquad
I_j=\sum_{n<\omega}G_j(z_n).
$$

将同一枝 $g(z_n)$ 折叠到第 $k$ 层，得到下一枝的索引 $z_{n+1}$。将它折叠到目标层 $j$，则得到和式的第 $n$ 项。对 $j=0$，这就给出了折叠的全部结果。

**例。**　取 $x=\Omega(1)$，$g(z)=\iota(z+1)$，并取标准初值。此时 $k=0$。提升的前缀为零，因而 $G_0(z)=\Phi_0(z+1)$。记迭代所得的树 $z_n$ 的序数值为 $\xi_n$，则

$$
\xi_0=0,\qquad \xi_{n+1}=\omega^{\xi_n+1}.
$$

与第 4 节的下标塔类似，$\xi_n$ 和 $\xi_n+1$ 具有相同的极限。由 $\alpha\mapsto\omega^\alpha$ 的连续性，此极限是不动点。又因每一项均小于 $\varepsilon_0$，故极限恰为 $\varepsilon_0$。严格递增的 $\omega$ 幂之和等于它们的上确界，因而 $\Phi_0(\Omega(1))$ 的序数值为 $\varepsilon_0$。

**高阶部分。**　仍以 $\Omega(1)$ 为例，现将目标层改为第一层。上述迭代中各项 $z_n$ 的序数值均小于 $\varepsilon_0$，而第一层容许以整个 $\mathcal{T}_0$ 为索引集取极限。

一般地，每条非空路径 $q:j\to m$ 都允许在目标层以 $\mathcal{T}_m$ 为索引集取极限。取标准初值的折叠 $\Phi_k$ 恰好给出了第 2 节中重新索引所需的映射，因而可以作如下复合

$$
\mathcal{T}_m\xrightarrow{\ \Phi_k\ }\mathcal{T}_k
\xrightarrow{\ g\ }\mathcal{T}_i
\xrightarrow{\ \Phi_j^F\ }\mathcal{T}_j.
$$

给定 $u\in\mathcal{T}_m$，先以标准初值将 $u$ 折叠为 $\Phi_k(u)\in\mathcal{T}_k$，选出原来的一枝 $g(\Phi_k(u))$，再以给定的初值 $F$ 将这一枝折叠到第 $j$ 层。对所得的分枝族取极限，得到

$$
P_q=\lim_{u\in\mathcal{T}_m}G_j\bigl(\Phi_k(u)\bigr).
$$

这里的极限取在路径 $q$ 所确定的形状上。这一构造还可以用第 3 节的多项式函子来表述。固定 $q$，对任意 $X$ 有自然变换

$$
\mathcal{H}_i(X)\longrightarrow\mathcal{H}_j(X),\qquad
(p,f)\longmapsto(q,f\circ\Phi_{\partial p}).
$$

在容器的语言中，这个变换由一个透镜（lens）给出，它将源形状送到 $q$，并将 $q$ 的位置映回源形状的位置。取 $X=\mathcal{T}_j$、$f=G_j$，便得到上式中定义 $P_q$ 的分枝族。对每个 $q$ 都有这样的变换，因而可以合成全部 $P_q$，无须判定哪一个形状与源形状相同。

**各次出现的合成。**　序数加法依赖于次序。从 $j$ 出发的路径构成一棵以空路径为根的树，我们沿这棵树合成各项 $P_q$。

设 $q$ 的终点为 $m$。记 $B_q$ 为以 $q$ 为前缀的全部路径的贡献之和。先合成 $q$ 的所有严格延长的贡献，最后加上 $P_q$。约定空路径 $\varnothing$ 自身的贡献为 $P_{\varnothing}=0$。

以 $q_c$ 表示将 $q$ 沿分枝 $c$ 延长一步所得的路径。若 $m$ 为后继，记唯一的一步延长为 $q'$。若 $m=\sup_{z\in\mathcal{T}_\ell}m_z$，则另有一条从 $m$ 到 $\ell$ 的边，记 $q$ 沿这条边的延长为 $q_\ast$。于是

$$
B_q=
\begin{cases}
P_q, & m=0,\\
B_{q'}+P_q, & m=m'+1,\\
\displaystyle\left(\sum_{n<\omega}B_{q_n}\right)+P_q,
  & m=\sup_n m_n,\\
\displaystyle\left(\lim_{z\in\mathcal{T}_\ell}B_{q_z}\right)+B_{q_\ast}+P_q,
  & m=\sup_{z\in\mathcal{T}_\ell}m_z.
\end{cases}
$$

最后一式中，路径 $q_\ast:j\to\ell$ 既给出了取高阶极限的依据，也贡献了单独的一项 $B_{q_\ast}$。由于不同的出现对应不同的路径，同一下标的各次出现分别计入。

取根处的和 $B_{\varnothing}$，再加上可数部分，得到高阶极限的折叠公式

$$
\boxed{\displaystyle
\Phi_j^F\left(\lim_p g\right)=B_{\varnothing}+I_j}.
$$

特别地，第零层只有空路径，故 $B_{\varnothing}=0$。

**递归的良基性。**　逐枝折叠时，递归调用的自变量是原树的子树。重新索引时则须计算 $\Phi_k(u)$，其中 $u$ 可以是第 $m$ 层的任意一棵树。此时源层和目标层的变化为

$$
(i,j)\longmapsto(m,k),\qquad
q:j\to m,\quad p:i\to k.
$$

交换两个分量后，二者均沿非空路径严格下降。形成源极限和目标极限所需的两条路径同时给出了反向调用的良基性依据。整个递归定义通过了 Agda 的停机检查。

## 7　闭项与上下界定理

取第 4 节的下标塔，按标准初值折叠到第零层，得到本文的**闭项**

$$
\boxed{b=\Phi_0\bigl(\Omega(\widehat{\Lambda})\bigr)\in\mathcal{T}_0}.
$$

它的基本列由两次取部分和确定。第一次来自第 4 节中 $\Omega(\widehat{\Lambda})$ 的构造，第二次来自可数极限的折叠规则。具体地，

$$
S_n=\sum_{r=0}^{n}\iota_r\bigl(\Omega(\tau_r)\bigr),
\qquad
b[n]=\sum_{r=0}^{n}\Phi_0(S_r).
$$

至此闭项的构造已经完成。尚待确定的是，重新索引和合成各个高阶极限对序数值有何影响。下界说明重新索引后所取的分枝仍足以达到 EBO，上界说明计入全部出现的贡献也不会超过 EBO。

取第 2 节的序列 $a_0=1$，$a_{n+1}=\Omega_{a_n}$。在扩展 Buchholz 记号系统中，将每个 $\psi_0(a_n)$ 沿前驱和基本列展开，需要相应的良基性证明。给定一族这样的证明 $h$，将所得的布劳威尔树对 $n$ 取极限，记为 $R_h$。将 $b$ 忘去步进证明后所得的树记为 $\lvert b\rvert$。以 $\preceq$ 表示按序数值的比较，其中极限解释为各枝的上确界。

**上下界定理**　上述良基性证明族存在。对任意这样的 $h$，下界和上界分别为

$$
R_h\preceq \lvert b\rvert,
\qquad
\lvert b\rvert\preceq R_h.
$$

因此，闭项 $b$ 的序数值恰为 $\psi_0(\Lambda)$。与闭项的构造一样，[记号的良基性](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/WellFoundedness.agda)、[下界](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/LowerBound.agda)和[上界](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/UpperBound.agda)均在扩展直谓的框架内证出。

## 8　大数

最后，依照本系列的惯例，将前文定义的快速增长层级 $\mathbf{f}$ 应用于闭项 $b$，得到大数

$$
\mathbf{f}_b(99).
$$

## 参考文献

- Wilfried Buchholz. [A new system of proof-theoretic ordinal functions](https://epub.ub.uni-muenchen.de/3841/1/3841.pdf).
- Denis Maksudov. [The extended Wilfried Buchholz’s functions](https://sites.google.com/site/travelingtotheinfinity/the-extension-of-buchholz-s-function).
- Peter Dybjer, Anton Setzer. [The extended predicative Mahlo universe in Martin-Löf type theory](https://doi.org/10.1093/logcom/exad022).
- Nicolai Kraus, Fredrik Nordvall Forsberg, Chuangjie Xu. [Type-Theoretic Approaches to Ordinals](https://arxiv.org/abs/2208.03844). 定理 53 讨论商化的布劳威尔树上的三歧性与 LPO 的关系。
