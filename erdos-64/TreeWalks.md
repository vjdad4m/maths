# Prescribing a single cycle at doubly logarithmic girth

## Results

Let $G$ be a nonempty finite simple graph on $n\le 2^m$ vertices, of minimum degree at least three. All cycles are simple and may have chords. No connectivity, regularity or expansion assumption is needed.

* **Prescribed power.** If $2^k\ge36(m+12)$ and every cycle is longer than $6k+48$, there is a cycle of length exactly $2^k$.
* **Even lengths.** Under the same girth condition, every even integer $L$ with $\max(36(m+12),6k+48)\le L\le 2^k$ occurs as a cycle length.
* **After deletion, written extension.** Suppose deleting at most $|E(G)|/13$ edges leaves a graph in which every cycle is longer than $12k+120$. Then **that remaining graph** has a cycle of each even length $L$ with $\max(42(m+17),12k+120)\le L\le 2^k$.

Lean checks the first two results and the order-independent criterion used in the third. The completion, probability estimate and peeling argument for the third are given below on paper. This does not resolve Erdős #64. A counterexample could contain many short cycles. No priority claim is made.

Taking $m=\lceil\log_2 n\rceil$ and $k=\lceil\log_2(36(m+12))\rceil$ gives a girth bound $6k+48=O(\log\log n)$ on a counterexample. This improves the asymptotic dependence in the earlier [walk argument](Walks.md). The prescribed-power case follows from the second assertion since $6k+48\le 2^k$ whenever $2^k\ge 432$.

## 1. Sampling paths without immediate reversals

A dart is an oriented edge. Its reverse is denoted by $Ja$, and $J$ also denotes the corresponding permutation matrix. Put $q_x=\deg x$. Let $S$ take a vertex to a uniformly chosen dart leaving it, and let $F$ read the tail of a dart. Thus $SF=I$ and $A=FS$ averages on each star of outgoing darts. Let $B$ choose a **different** dart on the same star uniformly. The transition $P=JB$ is doubly stochastic. Set

$$E_i=SP^iF,\qquad r_x(i)=E_i(x,x),\qquad R_x(i,j)=(E_iE_j)(x,x).$$

Here $E_i$ samples an $i$-edge walk. The first step is uniform, and each later step is uniform subject to avoiding an immediate reversal. In $R$ this restriction is relaxed at the join. The matrix $E_i$ is reversible with weights $q_x$, as is seen by reversing individual paths.

The argument will use a positive sum of powers to bound the sequence $r_x$. The key point for irregular graphs is that **the same scalar polynomials work at all degrees**.

## 2. A finite symmetric matrix for the return probabilities

Write $\pi_x=q_x/\sum_y q_y$. For every finite horizon $L$, there are real $z_\ell$ and $w_\ell\ge0$ depending on $x,L$, with $\sum_\ell w_\ell=1-\pi_x$, such that

$$r_x(n)=\pi_x+\sum_\ell w_\ell Q_n(z_\ell)\quad (0\le n\le L),$$

where $Q_0(z)=1$, $Q_1(z)=z$ and $2Q_{n+2}(z)=3zQ_{n+1}(z)-Q_n(z)$. These are the spherical polynomials for the three-regular tree. There is no restriction on the real parameters in the estimates below.

On the constants of each star $B$ acts by $1$ and on its orthogonal complement by $-1/(q_x-1)$. Choose the positive symmetric square roots

$$C^2=(2B+I)/3,\qquad D^2=(I-C^2)/3.$$

They exist since $q_x\ge3$. Both are scalar on the two spaces just described. Put $\alpha=1/\sqrt2$. On layers $0,\ldots,L+1$, each a copy of the dart space, form the symmetric block tridiagonal matrix $T$. Its only nonzero diagonal block is $T_{00}=CJC$. The first off-diagonal link is $D$ and each subsequent link is $(2\alpha/3)I$.

Let $v$ be the indicator of the star at $x$ minus the constant $\pi_x$. Then $Cv=Bv=v$ and $Dv=0$. Define vectors $u_n$ by

$$u_n(0)=CP^nv,\quad u_0(j)=0\ (j>0),\quad
u_{n+1}(1)=\tfrac32 DC P^nv,\quad
u_{n+1}(j+2)=\alpha u_n(j+1).$$

We have $u_1=Tu_0$ and $2u_{n+2}=3Tu_{n+1}-u_n$ through degree $L$. In row zero, with $y=P^nv$, the two terms in $3Tu_{n+1}$ are $2CP^2y+CBy$ and $Cy-CBy$. The other rows use $2\alpha^2=1$. Layers above the time index vanish, so the truncation introduces no error.

Consequently $u_n=Q_n(T)u_0$. By symmetry and double stochasticity,

$$\langle u_0,u_n\rangle=\langle v,P^nv\rangle=q_x(r_x(n)-\pi_x).$$

The spectral theorem applied to $T$ now gives the formula with weights equal to squared projections of $u_0$ divided by $q_x$. This is an exact finite identity.

## 3. Comparing different lengths

Put $\eta=10/13$. For each $x$ there is a finite sum $H_x(n)$ of terms $ab^n$ with $a\ge0$, $b\ge3/4$, satisfying

$$H_x(0)\le45,\quad H_x(L)\ge\pi_x,\quad r_x(n)\le H_x(n),\quad
H_x(n)\le r_x(n)+80\eta^n\ \text{for even } n.$$

The comparisons are for $0\le n\le L$. To see this, reduce each scalar parameter to $z=|z_\ell|$ by parity. For $9z^2\le8$ the identity

$$4Q_{n+1}^2-6zQ_{n+1}Q_n+2Q_n^2=2(1-z^2)2^{-n}$$

gives $|Q_{n+1}-(3z/4)Q_n|\le(3/4)^{n+1}$. In the real-root case write $b\ge c\ge0$ for the roots of $2X^2-3zX+1=0$. Then $Q_{n+1}-bQ_n=(z-b)c^n$. If $b\le3/4$, this has the same bound. In either small case induction gives $|Q_n|\le40\eta^n$. If $b\ge3/4$ then $c\le2/3$ and

$$Q_n=a b^n+(1-a)c^n,\qquad a=(z-c)/(b-c)\in[0,4].$$

Keep the leading term in this last case, weighted by $w_\ell$, and add $\pi_x+40\eta^n$ to the sum. The estimates follow even for negative original parameters.

For the join in a walk we use the entrywise inequality $PAP\le P^2+A/2$. Indeed $PA$ can exceed $P$ only at a reversal, by at most $1/3$, and $JP=B\le3A/2$. Thus

$$R_x(i+1,j+1)\le r_x(i+j+2)+\tfrac12 R_x(i,j),\qquad
R_x(i,j)\le9H_x(i+j)$$

for $i+j\le L$. The latter follows by induction from $9H_x(n)\le16H_x(n+2)$.

## 4. A large return with few repeated vertices

Suppose $L,t$ are even, $32\le L$, $0<t\le L$, and every cycle has length greater than $t$. A nonbacktracking walk returning in $1$ to $t$ steps would contain a short simple cycle. Thus $H_y(t)\le80\eta^t$ for all $y$.

Choose $x$ maximizing $M=H_x(L)$. We use parameters $u,W,B_0$ satisfying

$$u\ge7/8,\quad 4096u^L\le M,\quad 0<W,\quad WL^2\eta^t\le u^t,\quad
81/80\le B_0u^2,\quad \tfrac34 B_0+\tfrac{27}8\cdot1458/W<499/500.$$

The ordinary choice is $(t,u,W,B_0)=(6k+48,49/50,2^{16},11/10)$. Indeed $M\ge1/n$ by summing $\pi_y$, and $2u^{36}\le1$ and $2\eta^3\le u^3$ give the two exponential inequalities.

The **order-independent choice** is $(12k+120,7/8,2^{20},1323/1000)$. Keep $t\le L\le 2^k$ and require just one triple $y,i,j$ with $i+j=L$ and $R_y(i,j)\ge9\cdot4096(7/8)^L$. This supplies the lower bound on $M$ by section 3. Use $2\eta^6\le u^6$ for the other exponential inequality.

In either case $r_x(L)\ge(499/500)M$ since $16\eta^L\le u^L$. Splitting each term of $H_y$ according as its base is above or below $u$ gives

$$H_y(L-a)u^a\le H_y(L)+H_y(0)u^L\le(81/80)M.$$

In particular $r_y(L-2)\le B_0M$. For $d,L-d\ge t$, comparing the bases of two individual terms and summing yields

$$H_y(d)H_x(L-d)\le H_y(t)H_x(L-t)+H_y(L-t)H_x(t)
\le162(\eta/u)^t M.$$

Set $b=B_0M$ and $c=1458M/(WL^2)$. We obtain

$$r_y(d)R_x(i,j)\le c\quad (i+j+d=L,\ d,i+j\ge t),\qquad
r_x(L)>\tfrac34b+\tfrac{27}8 L^2 c.$$

## 5. Extracting a single simple cycle

Write $\operatorname{tr}_x$ for the sum of diagonal entries over darts with tail $x$. A return may backtrack at the start. We first bound the cost of insisting on a cyclically nonbacktracking return:

$$r_x(L)=\operatorname{tr}_x(P^L A)\le \operatorname{tr}_x(P^L)+\tfrac34 b.$$

In fact the excess from replacing the last $P$ by $PA$ is at most $\sum_{a:\,\mathrm{tail}(a)=x} P^{L-1}(a,Ja)/q_x$. Smoothing the first and last transitions by $P\le(3/2)PA$ bounds $P^{L-1}(a,Ja)$ by $(9/4)r_{\mathrm{head}(a)}(L-2)/q_{\mathrm{head}(a)}\le3b/4$.

Suppose no simple cycle of length $L$ exists. Every positive-weight closed sequence in the trace must repeat a vertex among positions $1,\ldots,L$. For a pair of positions $i,i+d$, put $j=L-i-d$ and let $M_d$ be $P^d$ with entries set to zero unless the tails match. The contribution with that repetition is

$$\operatorname{tr}_x(P^i M_d P^j).$$

It vanishes if either $d$ or $i+j$ is at most $t$, by following the corresponding part of the closed sequence, rotating across the boundary if needed. Otherwise set $D_d=\operatorname{diag}(r_y(d))$. Use the three entrywise inequalities

$$P^i\le\tfrac32P^i A,\qquad SM_d\le\tfrac32D_dS,\qquad SP^j\le\tfrac32 E_j S.$$

The first follows from $i>0$ and smoothing at the last step. The third follows the same way, with $j=0$ immediate. The second follows by restricting the third at time $d$ to equal tails. Thus the trace contribution is at most

$$\tfrac{27}8(E_i D_d E_j)(x,x)\le\tfrac{27}8\max_y r_y(d)R_x(i,j)\le\tfrac{27}8 c.$$

Summing over at most $L^2$ pairs contradicts the strict inequality in section 4. This proves both the ordinary theorem and the order-independent criterion.

## 6. Many short cycles, a written consequence

This section is outside the formal proof. First consider any nonempty finite simple graph $H$ on at most $2^m$ vertices, of minimum degree **two**, with all cycles longer than $12k+120$. Write $r_x$ here for its degrees, $D'=\sum_x r_x$, and $a$ for its number of vertices of degree two. Assume $\theta=2a/D'\le1/6$. We claim that $H$ has every even cycle length $L$ in the range

$$\max(42(m+17),12k+120)\le L\le 2^k.$$

**Completion.** Use one symbol per degree-two vertex. On the finite set of words of length at most $L$ with no consecutive equal symbols, let $s_i$ prefix symbol $i$, cancelling a leading $i$ if present. If the result would be too long let $s_i$ fix the word. Each $s_i$ is an involution. No nonempty reduced product of length at most $L$ is the identity since it moves the empty word.

Let $\Gamma$ be the finite group generated by these permutations. Make one copy of $H$ per $\gamma\in\Gamma$. At vertex $i$ of degree two, add a perfect matching between its copies according to $\gamma\leftrightarrow s_i\gamma$. This gives a finite simple graph of degrees $q_x=\max(3,r_x)$. Any simple cycle of length at most $L$ stays inside one copy. Otherwise the product of the symbols crossed would be the identity. Two consecutive equal crossings are impossible because they use the same matching edge twice, so this product would be nonempty and reduced. In particular the completed graph satisfies the girth condition. The group may be huge, which is why the order-independent criterion is useful.

**Concentration in one copy.** Let $U$ be one copy, $Q=\sum_{x\in U}q_x$, and $l=L/2$. Start at $x\in U$ with probability $q_x/Q$ and take $l$ nonbacktracking steps in the completed graph. Compare to the walk in $H$ started with probabilities $r_x/D'$. For each path staying in $U$, the ratio of the two probabilities is

$$\frac{D'}{Q}\,2^{-N},$$

where $N$ counts visits to degree-two vertices at positions $1,\ldots,l-1$. Indeed the first dart is uniform in each experiment and each interior visit at degree two costs one factor $1/2$. In $H$ the dart transition preserves the uniform law, so $\mathbb E N=(l-1)\theta$. With $p_x=\sum_{y\in U}E_l(x,y)$ in the completion, Jensen's inequality gives

$$\frac1Q\sum_{x\in U} q_x p_x\ge \frac{D'}Q\,2^{-(l-1)\theta}\ge\tfrac23\,2^{-l\theta}.$$

Reversibility and Cauchy–Schwarz give $R_x(l,l)\ge q_x p_x^2/Q$. Summing this over $U$ and applying Cauchy–Schwarz again yields

$$\max_{x\in U}R_x(l,l)\ge\tfrac49\,2^{-m-L/6}\ge9\cdot4096(7/8)^L.$$

The last inequality uses $(7/8)^{21}\le 2^{-4}$, $4/21-1/6=1/42$, $L/42\ge m+17$, and $(4/9)2^{17}\ge9\cdot4096$. Sections 4 and 5 give a simple $L$-cycle in the completion. It projects isomorphically to one in $H$.

**Peeling.** Return to the original graph $G$, write $D=2|E(G)|$, and delete $s\le D/26$ edges as in the statement. Repeatedly remove vertices of degree at most one. Initially $\sum_x(3-\deg x)_+\le2s$ after edge deletion. Each removal decreases this quantity by at least one. After $b$ removals the remaining graph has $a\le2s-b$ vertices of degree two and degree sum $D'\ge D-2s-2b\ge D-6s>0$. Hence

$$12a\le24s-12b\le D-2s-2b\le D'.$$

The remaining graph is a valid $H$ and proves the deletion assertion.

**Packing.** Choose $k$ least with $2^k\ge42(m+17)$. Then $12k+120\le2^k$ since $k\ge10$. In any power-free $G$ a maximal family of edge-disjoint cycles of length at most $12k+120$ must contain at least

$$1+\left\lfloor\frac{|E(G)|}{13(12k+120)}\right\rfloor$$

members. Otherwise removing all of their edges leaves the required girth and a cycle of length $2^k$, a contradiction. In particular **more than one thirteenth of the edges** belong to that union. This quantifies a remaining obstacle. Many short cycles need not be arranged in a way that lets us join them into one prescribed cycle.

## 7. Reproduction and scope

With the repository's Lean 4.19.0 toolchain and a built Mathlib v4.19.0 checkout, run this from `erdos-64/`.

```sh
MATHLIB=/absolute/path/to/mathlib4 ./check-tree.sh
```

The script compiles the five earlier walk modules it needs and nine new modules into a fresh temporary directory with warnings as errors. See [the captured axiom report](TreeWalks.log). The checked conclusions in [TreeWalks.lean](TreeWalks.lean) are `Erdos64.Tree.single`, `power_cycle`, `prescribed` and `of_seam`. Each reports only `propext`, `Classical.choice` and `Quot.sound`. No finite enumeration or supplied search data enter these statements.

* [TreeStars](TreeStars.lean), [TreeLadder](TreeLadder.lean) and [TreeSpectral](TreeSpectral.lean) supply the matrix construction, recurrence and spectral decomposition. [TreeWalks](TreeWalks.lean) connects them to graph returns.
* [TreePolynomials](TreePolynomials.lean), [TreeProfiles](TreeProfiles.lean) and [TreeSurplus](TreeSurplus.lean) contain the scalar estimates, comparisons and numerical inequalities.
* [TreeGraph](TreeGraph.lean) and [TreeCycles](TreeCycles.lean) bound the join and the cost of repetitions, using the earlier walk witness construction.
