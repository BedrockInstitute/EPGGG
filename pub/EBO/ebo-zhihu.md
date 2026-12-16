# 形式化大数数学 (3.1 - 扩展 Buchholz 序数)

> 交流 QQ 群 893531731  
> 项目仓库 [BedrockInstitute/EPGGG](https://github.com/BedrockInstitute/EPGGG)  
> 显式构造 [布劳威尔树, 折叠与大数](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Tree.lagda.md)  
> 序数值的确定 [序数记号](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Notation.lagda.md), [定理陈述](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Statement.lagda.md), [证明](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Proof.agda)

**摘要**　[前文](https://zhuanlan.zhihu.com/p/1918753452965761875)将一棵布劳威尔树的序数值估计为 $\psi(\Omega_\Omega)$, 并称这一序数为布劳威尔树壁垒序数 (BTBO). 本文突破了这一壁垒. 我们在扩展直谓的类型论中显式构造了一棵布劳威尔树, 并以扩展 Buchholz 记号为参照, 证明其序数值恰为**扩展 Buchholz 序数** (EBO)

$$
\mathrm{EBO}=\psi_0(\Lambda),\qquad
\Lambda=\min\{\alpha\mid\Omega_\alpha=\alpha\}.
$$

下标树的路径决定基本列可用的定义域. 用折叠本身重新索引, 就无须比较下标. 从树的定义到大数只用 159 行 Agda 代码, 完全独立于序数记号. 树的构造与上下界的证明均未引入额外公理.

## 1　扩展直谓性与新纲领

前文的纲领有三条, 即序数先行, 理想计算机可运行, 保证停机. 从潜无穷的立场看, 断言一个大数存在, 意味着定义它的计算能在理想计算机上经有限步终止.

用无穷树定义大数, 计算何以能终止? 以 $\omega$ 的基本列 $1,2,3,\ldots$ 为例. 从第 $n$ 项沿树向下走到零, 恰需 $n+1$ 步. 步数虽无统一的有限上界, 但对每个 $n$ 都是有限的.

给出这条基本列只需自然数和后继运算. 这里体现了**直谓性**的要求, 即定义一个对象时不诉诸包含它的总体. 依照 Martin-Löf 的**意义解释**, 树的生成规则也给出了沿树递归的根据.

**扩展直谓性**保留这一要求, 同时允许更强的构造原则. 上例的基本列以自然数为自变量. 布劳威尔树一经定义, 便可用作更高一层基本列的自变量.

接受良基树, 宇宙和归纳-递归定义等, 就能超出 Feferman 和 Schütte 所分析的直谓性界限 $\Gamma_0$. 沿着这条思路, [Dybjer 与 Setzer (2024)](https://doi.org/10.1093/logcom/exad022) 已在 Martin-Löf 类型论的扩展中给出了 Mahlo 宇宙的扩展直谓构造.

然而, 有了这一构造, 仍未必知道怎样写出相应强度的大数. 由此引出**扩展直谓大数数学**的基本问题. 给定一个理论, 能否扩展直谓地构造一棵表示其证明论序数的布劳威尔树, 再由它算出大数?

停机检查并不能确定树的序数值. 前文折叠函数的一次[订正](https://github.com/choukh/agda-googology/blob/main/src/OCF/BTBO.lagda.md)只改了四行代码. 两版都通过了停机检查, 序数值的估计却从 $\psi(\Omega_\omega)$ 变为 $\psi(\Omega_\Omega)$. 两个估计都未经形式化证明.

我们据此修订纲领, 要求构造与证明遵循同一套扩展直谓原则.

1. **显式构造序数**　在扩展直谓的类型论中, 依照布劳威尔树的生成规则, 运用递归与折叠, 显式构造一棵表示大序数的布劳威尔树. 树的定义须为闭项. 再由树上的快速增长层级计算大数. 整个构造不得依赖额外公理, 停机性须由构造本身保证.
2. **建立精确对应**　在同一框架内, 证明这棵树所表示的序数与一个指定的参照精确对应. 证明同样不得依赖额外公理. 参照在以下两种中任选其一, 选定后须证明树的序数的上下界.
   - **对应序数记号**　下界是记号的序数值不超过这棵树的序数. 上界是这棵树的序数不超过记号的序数值.
   - **对应理论 $T$ 的证明论序数**　将 $T$ 的形式证明作为有穷对象处理. 下界是凡 $T$ 能证明良基的原始递归线序确实良基, 且序型不超过这棵树的序数. 上界由一族 $T$ 能证明良基的原始递归线序给出, 这棵树的序数不超过它们序型的上确界.
3. **推广到更强的理论**　逐级重复前两步, 长远目标是为尚无已知扩展直谓归约的理论给出这样的归约. 此时第二步须选择对应理论.

设 $S$ 是一个写明的类型论片段, 其规则均有扩展直谓的辩护. 理论 $T$ 到 $S$ 的**扩展直谓归约**要求 $S$ 证明 $T$ 的一致性, 且 $T$ 的 $\Pi^0_2$ 定理都在 $S$ 中成立. 当 $T$ 含有初等算术, 并能证明有限线序良基时, 在 $S$ 中证明对应理论的下界, 便得到这样的归约.

理论与记号可以启发构造, 校准强度. 仅将枚举证明或读取序数记号所得的关系展开成树, 仍不满足第一步对生成方式的要求.

第一步保证大数存在, 第二步确定树的序数值. **本文对 EBO 完成了前两步, 其中第二步以扩展 Buchholz 记号为参照.**

同样表示 EBO, 扩展 Buchholz 记号的定义和良基性证明共用 1,663 行 Agda 代码. 布劳威尔树的良基性由构造本身保证, **树的构造连同最后的大数定义只用 159 行, 不及前者的十分之一.**

两种表示的同值证明另计. 下表不计标准库, 空行, 注释和独立的壁垒定理 (195 行).

| 内容 | 代码行数 |
|:---|---:|
| **EBO 的树表示 (含大数定义)** | **159** |
| **序数记号的定义与良基性证明** | **1,663** |
| 定理陈述 (含陈述所用的记号定义) | 119 |
| 有限树与自然数的同构及计算律 | 73 |
| 上下界证明 (含两种记号表示的对应) | 2,647 |
| 合计 | 4,661 |

## 2　下标扩张的壁垒

先在经典集合论 (ZFC) 中说明下标塔的动机. 约定 $\Omega_0=1$, 对 $\alpha>0$ 令 $\Omega_\alpha$ 为基数 $\aleph_\alpha$ 对应的初始序数. 特别地, $\Omega=\Omega_1=\omega_1$ 是第一个不可数序数.

前文每次都先将 $\Omega_\alpha$ 塌缩, 再把所得的可数序数用作下标. 为达到 EBO, 我们要在塌缩之前就能迭代 $\alpha\mapsto\Omega_\alpha$. 从 $1$ 出发, 依次得到 $\Omega$, $\Omega_\Omega$, $\Omega_{\Omega_\Omega}$ 等. 这个**下标塔**的极限正是该映射的最小不动点

$$
a_0=1,\qquad a_{n+1}=\Omega_{a_n},\qquad
\Lambda=\sup_{n<\omega}a_n.
$$

$\Lambda$ 虽不可数, 却有可数共尾列 $(a_n)$. 但 $a_1=\Omega$ 满足 $\operatorname{cf}(\Omega)=\Omega$, 无法用可数列逼近. 为此, 前文把基本列的定义域从自然数集推广到整层序数树.

记第 $i$ 层的序数树全体为 $\mathcal{T}_i$ (见第 3 节). 在**可数层** $\mathcal{T}_0$ 中, 每个极限结点的基本列都定义在自然数集上. 每棵树至多有可数多个结点, 这样的树全体却无法用自然数枚举.

前文用作下标的树由零, 后继和严格递增的可数列的极限生成, 都表示可数序数, 故称为**可数下标**. 按当时的规则, 若 $k<i$, 第 $i$ 层便允许形成高阶极限

$$
\lim_{z\in\mathcal{T}_k}g(z),\qquad
g:\mathcal{T}_k\longrightarrow\mathcal{T}_i.
$$

本文用 $\lim$ 表示树的形式极限, 用 $\sup$ 表示序数的上确界. 上式中的 $g$ 称为**广义基本列** (下文简称基本列), 其**定义域**为 $\mathcal{T}_k$. 这里不要求各项按序数值严格递增, 因而定义域的大小未必反映所得序数的共尾度.

每个 $z\in\mathcal{T}_k$ 在根处指定一枝, 相应的直接子树就是第 $z$ 项 $g(z)$. 即使两项相等, 不同的自变量仍指定不同的分枝.

前文将这个极限折叠到较低的第 $j$ 层时, 沿用原定义域的条件是 $k<j$. 由于 $k,j$ 有共同严格上界 $i$, 可用**有界三歧性**判定 $k<j$, $k=j$ 或 $j<k$.

若将 $\Omega$ 作为全体可数下标的共同严格上界加入下标系, 有界三歧性便足以比较任意两个可数下标.

**[壁垒定理](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Barrier.lagda.md)**　设下标系的扩张保持可数下标之间的严格序, 且每个可数极限下标的基本列仍共尾于该极限. 若全体可数下标有共同严格上界, 则有界三歧性蕴含有限全知原理 (LPO).

为避免引入 LPO, 可以考虑以下三种取舍.

| 放宽的要求 | 做法 | 代价 |
|:---|:---|:---|
| 容纳全部可数下标并保持其严格序和基本列的共尾性 | 改用有限记号作下标 | 须另证记号的良基性 |
| 全体可数下标有共同严格上界 | 只用可数下标 (前文) | 无法用 $\Omega$ 本身作下标 |
| **有界三歧性** | **折叠时不比较下标 (本文)** | 须重新设计高阶极限的折叠 |

本文选择第三条. 给定折叠 $v:\mathcal{T}_i\to\mathcal{T}_j$, 逐项折叠所得的 $v\circ g$ 已取值于 $\mathcal{T}_j$. 困难在于, 其定义域 $\mathcal{T}_k$ 未必能在第 $j$ 层沿用.

先选定第 $j$ 层允许的定义域 $B$. 要把 $g$ **重新索引**到 $B$ 上, 只需给出 $u:B\to\mathcal{T}_k$. 对每个 $b\in B$, 先选出 $g(u(b))$, 再折叠为 $v(g(u(b)))$.

$$
\begin{array}{ccc}
\mathcal{T}_k & \xrightarrow{\qquad g\qquad} & \mathcal{T}_i \\
{\scriptstyle u}\uparrow\phantom{\scriptstyle u} & & \phantom{\scriptstyle v}\downarrow{\scriptstyle v} \\
B & \xrightarrow{\ v\circ g\circ u\ } & \mathcal{T}_j
\end{array}
$$

在树的类型与函数所成的范畴中, 这就是 $\operatorname{Hom}$ 的**双函子性**. 沿 $u$ 重新索引 (第一变元逆变) 与沿 $v$ 逐项折叠 (第二变元协变) 可以交换次序. 关键在于 $u$ 从新定义域映回原定义域, 因而可以单凭 $j$ 选定 $B$, 无须判断 $k<j$.

然而, 双函子性并未指定 $u$. 若 $u$ 恒取零, 无论 $B$ 多大, 选出的总是原基本列的第零项 $g(0)$. 怎样构造 $u$ 才能使塌缩后的树达到 EBO?

## 3　基本列的定义域

要**用折叠本身构造 $u:B\to\mathcal{T}_k$**, 可以让 $B$ 也由树组成. 最简单的例子就是 $B=\mathbb{N}$.

设已有运算生成的树全体为 $D$. 保留这些运算, 添入一种结点, 其分枝与 $D$ 的元素一一对应. 若直接子树取自 $X$, 给出它们就相当于给出一个函数 $D\to X$. 相应的多项式函子增加一项 $X^D$. 从空集开始, 依次得到

$$
\begin{array}{|c|c|c|c|}
\hline
D & \text{新运算} & \text{函子} & \text{初始代数}\\ \hline
\varnothing & \text{零} & 1 & 1\\ \hline
1 & \text{后继} & 1+X & \mathbb{N}\\ \hline
\mathbb{N} & \text{可数极限} & 1+X+X^{\mathbb{N}} & \mathcal{B}\\ \hline
\end{array}
$$

每行的初始代数给出下一行的 $D$. 零没有分枝, 后继只有一枝 ($1$ 表示单点集). **二者生成的有限树就是[自然数](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/Tree/Naturals.lagda.md).** 再允许任意可数列取极限, 便得到通常的布劳威尔树 $\mathcal{B}$.

$\mathcal{B}$ 允许常值基本列. 我们还希望从树的构造看出可数基本列的相邻两项如何递进.

**定义 (可数层)**　可数层 $\mathcal{T}_0$ 与其上的**结构步进**关系 $\prec$ 同时归纳定义. $\mathcal{T}_0$ 中的树有三种形式

$$
0,\qquad x+1,\qquad \lim_{n<\omega}f(n).
$$

其中 $x\in\mathcal{T}_0$, 基本列 $f:\mathbb{N}\to\mathcal{T}_0$ 的每一对相邻项都须满足 $f(n)\prec f(n+1)$.

结构步进 $\prec$ 由以下四条规则生成, 其中 $f$ 为上述基本列, 加法见第 4 节.

$$
\begin{array}{cc}
\dfrac{x\ne 0}{0\prec x}
&
\dfrac{n\in\mathbb{N}}{f(n)\prec\displaystyle\lim_{m<\omega}f(m)}
\\[1.5em]
\dfrac{x\prec y\quad y\prec z}{x\prec z}
&
\dfrac{x\prec y}{a+x\prec a+y}
\end{array}
$$

第 $i+1$ 层在第 $i$ 层已有的定义域之外, 再添入 $\mathcal{T}_i$ 本身. 为使 $\Omega$ 也能作下标, 我们允许**下标树本身也取高阶极限**.

**定义 (下标树)**　下标树全体记为 $\mathcal{T}_\infty$. 下标树有三种形式

$$
0,\qquad i+1,\qquad \lim_{z\in D}i_z.
$$

其中 $i\in\mathcal{T}_\infty$, 基本列 $z\mapsto i_z$ 可取从 $D$ 到 $\mathcal{T}_\infty$ 的任意函数. 最初取 $D=\mathbb{N}$. 每生成一个下标 $k$, 就按其构造定义一层 $\mathcal{T}_k$, 从而又可取 $D=\mathcal{T}_k$. 这是一个**归纳-递归定义**.

### 从下标读出可用的定义域

折叠到第 $j$ 层时, 除 $B=\mathbb{N}$ 外还允许哪些定义域? 这取决于哪些下标出现在 $j$ 中.

对有限下标 $n$, 逐次取前驱便得到所有 $k<n$, 各一次. 例如沿 $2\to 1\to 0$ 走一步和两步, 分别得到 $B=\mathcal{T}_1$ 和 $B=\mathcal{T}_0$.

对极限下标, 既要看基本列的各项, 也要看它的定义域. 例如 $j=\lim_{z\in\mathcal{T}_1}0$ 的各项都是 $0$, 但指定 $z$ 的取值范围还用到了下标 $1$.

据此在下标树上画两种边 (图 1).

- **实线**　从 $i$ 出发, 沿每一枝连到相应的直接子树.
- **虚线**　若 $i=\lim_{z\in\mathcal{T}_k}i_z$, 再从 $i$ 连到定义域所用的下标 $k$.

![图 1　实线通向直接子树, 虚线通向基本列定义域所用的下标](图源/01-paths.svg)

**图 1　下标 $0$ 在 $j$ 中的不同出现.** 每个 $z\in\mathcal{T}_1$ 都给出一条直达 $0$ 的实线 $p_z$, 图中仅示两条. 先沿虚线 $q$ 到达 $1$, 再沿实线 $r$ 到达 $0$, 得到另一条路径 $qr$.

**定义 (下标的出现)**　称从 $i$ 到 $k$ 的一条非空有限路径 $p:i\to k$ 为 $k$ 在 $i$ 中的一次出现.

一般地, $\mathcal{T}_i$ 沿用可数层的三种构造及相邻步进条件, 另有两条生成规则.

- **高阶极限**　对每条非空路径 $p:i\to k$ 和任意基本列 $g:\mathcal{T}_k\to\mathcal{T}_i$, 可取极限 $\lim_p g\in\mathcal{T}_i$.
- **跨层拼接**　对每条实线 $c:i\to i_c$, 可将第 $i_c$ 层的非零树接在第 $i$ 层的树之后 (第 4 节).

路径的终点决定定义域. 图 1 中, $q$ 给出 $B=\mathcal{T}_1$, 而 $p_z$ 和 $qr$ 都给出 $B=\mathcal{T}_0$. 终点相同仍须区分路径, 因为所经的结点决定折叠时怎样合成各项 (第 6 节图 3).

### 结构步进与可数性

上述四条步进规则适用于下标树和各层序数树. 第 4 节的提升也保持步进. 对高阶极限, 只规定基本列的第零项 $g(0)$ 可直接步进到极限. 其余规则能否保证每一项都能步进到极限?

**定理 (可数极限的内在刻画)**　固定 $\mathcal{T}_\infty$ 或某一 $\mathcal{T}_i$ 中的一种极限构造, 记其基本列的定义域为 $D$. 以下四个条件等价.

1. 对每个合法的基本列, 每一项都能步进到该列的形式极限.
2. 在 $D$ 中, 有限后继 $0,1,2,\ldots$ 没有共同的严格步进上界.
3. $D$ 可由自然数枚举, 即存在满射 $\mathbb{N}\to D$.
4. $D$ 中的每个元素都能从零经有限次后继得到.

在任一 $\mathcal{T}_k$ 中, $\omega$ 都是全体有限后继的严格步进上界. 故以 $\mathcal{T}_k$ 为定义域时, 第一条和第三条都不成立. 特别地, 可数层 $\mathcal{T}_0$ 本身不可枚举.

## 4　下标塔与不动点

要构造下标塔, 我们把后继 $i+1$ 的唯一直接子树 $i$ 扩张成一条以 $i$ 为第零项的基本列. 定义域取 $\mathcal{T}_i$. 怎样让每个 $x\in\mathcal{T}_i$ 都给出一个下标?

有限树 $n$ 把下标 $a$ 送到 $a+n$. 一般地, 将 $x$ 中的零解释为 $a$, 后继与极限解释为下标上的相应运算, 得到**下标平移** $\rho_x(a)=a+_i x$. 还须解释跨层拼接.

在同一层, 把 $y$ 中本层的零叶换成 $x$, 便得到 $x+y$. 若 $y\ne 0$, 则 $0\prec y$. 两边左加 $x$, 得 $x=x+0\prec x+y$. 因此对一列非零树 $y_n$, 部分和 $y_0+\cdots+y_n$ 构成合法的可数基本列, 其极限称为**可数和**.

设 $c:i\to i_c$ 是一条实线, $y\in\mathcal{T}_{i_c}$ 非零. 给 $x\in\mathcal{T}_i$ 添一个标有 $(c,y)$ 的新根, 就得到跨层拼接 $x+\iota_c(y)$. 取 $x=0$ 即得 $y$ 的**提升** $\iota_c(y)$. 拼接对应于平移的复合

$$
\rho_{x+\iota_c(y)}=\rho_y\circ\rho_x.
$$

取 $a=i$, 将所得基本列 $z\mapsto i+_i z$ 的形式极限记为 $T(i)$.

**定义 (下标塔)**　从零开始迭代 $T$, 得到下标塔 $(\tau_n)_{n<\omega}$. 其形式极限记为 $\widehat{\Lambda}$, 以区别于序数 $\Lambda$.

$$
T(i)=\lim_{z\in\mathcal{T}_i}(i+_i z),\qquad
\tau_n=T^n(0),\qquad
\widehat{\Lambda}=\lim_{n<\omega}\tau_n.
$$

下标 $i$ 在 $T(i)$ 中至少出现两次. 沿实线到达第零项 $i+_i0=i$, 沿虚线到达定义域 $\mathcal{T}_i$ 所用的下标 $i$.

从序数算术看, 若 $i$ 表示 $\alpha$, 且第 $i$ 层的序数值在 $\Omega_{\alpha+1}$ 中共尾, 左加 $\alpha$ 后仍然共尾. 从零迭代 $\alpha\mapsto\Omega_{\alpha+1}$ 所得的序列与第 2 节的塔交错上升, 极限同为 $\Lambda$. 第 7 节的定理不依赖这一共尾性假设.

下标 $\widehat{\Lambda}$ 确定了一层. 这一层中该选哪棵树来塌缩? 不动点等式 $\Omega_\Lambda=\Lambda$ 提示我们选 $\Omega(\widehat{\Lambda})$.

一般地, 对每个下标 $i$ 定义 $\Omega(i)\in\mathcal{T}_i$. 令 $\Omega(0)=1$, 后继层仿照 $\omega$ 的定义

$$
\omega=\lim_{n<\omega}(n+1),\qquad
\Omega(i+1)=\lim_{z\in\mathcal{T}_i}\iota(z+1),
$$

其中 $\iota$ 表示沿实线 $i+1\to i$ 的提升. $\omega$ 在根处只有可数多枝. $\Omega(1)\in\mathcal{T}_1$ 在根处有不可数多枝, 因为可数层 $\mathcal{T}_0$ 中的每棵树都指定一枝.

若 $i=\lim_{z\in D}i_z$, 先将各项 $i_z$ 对应的树 $\Omega(i_z)$ 沿实线提升到第 $i$ 层. 当 $D=\mathbb{N}$ 时取可数和, 当 $D=\mathcal{T}_k$ 时沿虚线 $q:i\to k$ 取高阶极限.

特别地, $\widehat{\Lambda}$ 是可数极限, 因此

$$
\Omega(\widehat{\Lambda})=\sum_{n<\omega}\iota_n\bigl(\Omega(\tau_n)\bigr).
$$

这里的和只有可数多项, 被提升的树 $\Omega(\tau_n)$ 本身仍可含有高阶极限.

## 5　同一折叠的三种解释

给树的每种构造指定一种解释, 沿树递归求值, 称为**折叠**. 下标平移把树折叠成下标, 塌缩把树折叠到指定的一层. **快速增长层级本身也是一种折叠**, 它把可数层的树折叠成有限树上的自映射.

| 树的构造 | 下标平移 | 塌缩 | 快速增长层级 |
|:---|:---|:---|:---|
| 零 | 初始下标 $a$ | 非零初值 | 后继 $n\mapsto n+1$ |
| 后继 | 后继 | 右乘 $\omega$ | 迭代 $n\mapsto f^n(n)$ |
| 可数极限 | 取极限 | 取可数和 | 对角取值 $n\mapsto f_n(n)$ |

末列中, 折叠前驱得到 $f$, 折叠基本列第 $n$ 项得到 $f_n$. 塌缩时, 右乘 $\omega$ 即取同一棵树的可数和. 即使从 $1$ 出发, 折叠一次后继就得到 $\omega$. 故能塌缩到的最低一层是可数层 $\mathcal{T}_0$.

要塌缩到可数层, 第 2 节的 $v$ 取值于 $\mathcal{T}_0$, 而 $u$ 须取值于 $g$ 的定义域 $\mathcal{T}_k$. 因此我们同时定义**到各层的塌缩** $\Phi_j:\mathcal{T}_i\to\mathcal{T}_j$, 取 $\Phi_j(0)=\Omega(j)$. 这里 $i,j$ 可以任取.

塌缩的算术原型是 $x\mapsto\beta\cdot\omega^x$, 其中 $\beta>0$. 跨层拼接的规则来自恒等式

$$
\beta\cdot\omega^{x+y}=(\beta\cdot\omega^x)\cdot\omega^y.
$$

折叠 $x+\iota_c(y)$ 时, 先折叠 $x$, 再以各层所得的树为初值继续折叠 $y$. 还剩高阶极限的情形.

## 6　用折叠选取基本列中的项

设 $p:i\to k$ 是一条非空路径. 为将 $\lim_p g$ 塌缩到第 $j$ 层, 在第 2 节图中取 $v=\Phi_j$, 并对第 $j$ 层允许的**每一种**定义域 $B$ 构造 $u:B\to\mathcal{T}_k$.

**以自然数为自变量.** 每层都允许 $B=\mathbb{N}$. 把 $g(z)$ 塌缩到第 $k$ 层, 所得的树又可代入 $g$. 从零开始迭代, 令 $u(n)=z_n$, 将选出的各项塌缩到第 $j$ 层后取可数和. 从下标 $0$ 出发没有非空路径, 故塌缩到可数层时只需取这个和

$$
\begin{gathered}
z_0=0,\qquad z_{n+1}=\Phi_k(g(z_n)),\\
\Phi_0(\lim_p g)=\sum_{n<\omega}\Phi_0(g(z_n)).
\end{gathered}
$$

![图 2　蓝色斜箭头给出下一次的自变量, 红色竖箭头给出可数和的各项](图源/02-iteration.svg)

**图 2　同一项的两种用途.** 从 $g(z_n)$ 出发, 蓝色斜箭头给出下一次的自变量 $u(n+1)$, 红色竖箭头给出加项 $(v\circ g\circ u)(n)$. 各加项非零, 由第 4 节可知, 它们的部分和构成合法的可数基本列.

**以第 $m$ 层的树为自变量.** 每条非空路径 $q:j\to m$ 还允许 $B=\mathcal{T}_m$. 这时只须将第 $m$ 层的树塌缩到第 $k$ 层, 即取 $u=\Phi_k$. 第 2 节的图便成为

$$
\begin{array}{ccc}
\mathcal{T}_k & \xrightarrow{\qquad g\qquad} & \mathcal{T}_i \\
{\scriptstyle\Phi_k}\uparrow\phantom{\scriptstyle\Phi_k} & & \phantom{\scriptstyle\Phi_j}\downarrow{\scriptstyle\Phi_j} \\
\mathcal{T}_m & \xrightarrow{\ \Phi_j\circ g\circ\Phi_k\ } & \mathcal{T}_j
\end{array}
$$

拼接时, 迭代和逐项折叠沿用第 5 节更新后的初值. 上图左侧的 $\Phi_k$ 总从 $\Omega(k)$ 出发.

每条路径 $q$ 都给出一个极限 $L_q=\lim_q(\Phi_j\circ g\circ\Phi_k)$. 若只取 $m=k$ 的路径, 就得比较下标. 我们**保留所有路径给出的极限**.

**合成次序.** 沿下标树 $j$ 自下而上计算. 先合成各条实线对应的项. 后继取唯一项, 可数极限取可数和, 高阶极限沿原定义域取极限. 若有虚线, 再右加虚线对应的项.

在非空路径 $q$ 的终点, 再右加 $L_q$. 叶子处只有 $L_q$ 一项. 在根处, 最后右加可数和 $\sum_{n<\omega}\Phi_j(g(z_n))$, 就得到 $\Phi_j(\lim_p g)$.

![图 3　沿图 1 的路径自下而上合成各个极限](图源/03-composition.svg)

**图 3　沿图 1 的路径合成.** $p_z$ 和 $qr$ 都通向 $0$. 左侧沿 $q$ 对各 $L_{p_z}$ 取高阶极限, 右侧先得 $L_{qr}+L_q$. 加上可数和之前, 根处所得为

$$
\left(\lim_q\bigl(z\mapsto L_{p_z}\bigr)\right)+(L_{qr}+L_q).
$$

同一个塌缩运算在 $\operatorname{Hom}$ 的第一个变元上选取基本列中的项, 在第二个变元上逐项折叠. 整个过程无须比较下标.

## 7　EBO 的树表示与上下界定理

将第 4 节的树 $\Omega(\widehat{\Lambda})$ 塌缩到可数层, 得到

$$
\boxed{\Phi_0\bigl(\Omega(\widehat{\Lambda})\bigr)\in\mathcal{T}_0}.
$$

第 3 节的 $\prec$ 用于生成树. 为比较序数值, 我们将两种表示都解释为 $\mathcal{B}$ 中的树. 对 $s,t\in\mathcal{B}$, 记 $s\preceq t$ 表示 $s$ 的序数值不超过 $t$ 的序数值. 在这个关系下, 极限是基本列各项的最小上界.

在树一侧, 略去 $x\in\mathcal{T}_0$ 的步进证明, 便得到 $\lvert x\rvert\in\mathcal{B}$.

在扩展 Buchholz 记号中, 第 2 节的 $a_n$ 各有有限表示, $\Lambda$ 本身则超出了有限项的范围. 我们以记号序列 $(\psi_0(a_n))_{n<\omega}$ 的极限表示 $\psi_0(\Lambda)$. 例如 $\psi_0(a_1)=\psi_0(\Omega)$ 中的 $\Omega$ 指称第一个不可数序数, 整个记号则表示可数序数.

给定记号 $\psi_0(a_n)$ 的良基性证明 $h_n$, 记 $\llbracket\psi_0(a_n)\rrbracket_{h_n}$ 为依照 $h_n$ 沿前驱和基本列展开所得的树.

**上下界定理**　存在一族证明 $(h_n)_{n<\omega}$, 其中 $h_n$ 证明记号 $\psi_0(a_n)$ 良基. 对任意这样的证明族, 以下两式同时成立.

$$
\begin{aligned}
\lim_{n<\omega}\llbracket\psi_0(a_n)\rrbracket_{h_n}
&\preceq\left\lvert\Phi_0\bigl(\Omega(\widehat{\Lambda})\bigr)\right\rvert,\\
\left\lvert\Phi_0\bigl(\Omega(\widehat{\Lambda})\bigr)\right\rvert
&\preceq\lim_{n<\omega}\llbracket\psi_0(a_n)\rrbracket_{h_n}.
\end{aligned}
$$

下界说明, 重新索引后选出的各项仍足以达到 EBO. 上界说明, 即使计入每条非空路径给出的极限, 这棵树的序数值也不会超过 EBO.

因此, 树 $\Phi_0\bigl(\Omega(\widehat{\Lambda})\bigr)$ 的序数值恰为 $\psi_0(\Lambda)$. [记号的良基性](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/WellFoundedness.agda), [下界](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/LowerBound.agda)和[上界](https://github.com/BedrockInstitute/EPGGG/blob/main/src/EBO/UpperBound.agda)均在扩展直谓的框架内证出.

## 8　大数

我们从有限树出发, 最后又回到有限树. 按第 5 节的快速增长层级, 将表示 EBO 的树折叠成函数 $\mathbb{N}\to\mathbb{N}$, 在 $99$ 处取值, 便得到本文的大数

$$
\mathbf{f}_{\Phi_0(\Omega(\widehat{\Lambda}))}(99).
$$

## 参考文献

- Wilfried Buchholz. [A new system of proof-theoretic ordinal functions](https://epub.ub.uni-muenchen.de/3841/1/3841.pdf).
- Denis Maksudov. [The extended Wilfried Buchholz’s functions](https://sites.google.com/site/travelingtotheinfinity/the-extension-of-buchholz-s-function).
- Peter Dybjer, Anton Setzer. [The extended predicative Mahlo universe in Martin-Löf type theory](https://doi.org/10.1093/logcom/exad022).
- Nicolai Kraus, Fredrik Nordvall Forsberg, Chuangjie Xu. [Type-Theoretic Approaches to Ordinals](https://arxiv.org/abs/2208.03844). 定理 53 讨论商化的布劳威尔树上的三歧性与 LPO 的关系.
