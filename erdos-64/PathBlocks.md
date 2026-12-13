# Repeatedly joining simple paths

**Written argument for Erdős #64.** Let $G$ be a nonempty finite simple graph of minimum degree at least three. Write $q_v=\deg(v)$, $q_-=\min q_v$ and $q_+=\max q_v$. Take an integer $d\ge2$ with $q_+/q_-\le D=2^d$. Let $r_0$ be the least power of two at least $112+8d$.

> If all cycles have length greater than $2r_0$, then $G$ has a simple cycle of power-of-two length.

In particular **girth greater than 256 suffices when $q_+\le4q_-$**, including cubic graphs, independently of order. This leaves graphs with short cycles and, for the uniform cutoff, large degree ratios. The proof is on paper. The [Lean proof at doubly logarithmic girth](TreeWalks.md) supplies a related argument for ordinary walks. It does not formalize the path distributions, modified turns or iteration here. No claim of priority is made.

## 1. Objects to be iterated

Assume there is no such cycle. We will construct probability distributions on simple paths of unbounded length in $G$. A **block** is an oriented simple path of length $r=2^a$ in our support. Write $J$ for reversal, $o$ and $e$ for the starting and ending vertices. A star is the set of blocks starting at a fixed vertex.

Each vertex $v$ carries a probability law $\mu_v$ on its star and a mass $\pi_v\in[q_v/2,q_v]$. The support is closed under reversal, with

$$w_p=\pi_{o(p)}\mu_{o(p)}(p)=w_{Jp}.$$

At every fixed offset $0\le i\le r$, the total $w$-mass of blocks with vertex $y$ at position $i$ is at most $q_y$. Write $K(x,y)=\Pr_{p\sim\mu_x}(e(p)=y)$ and $m=\max K(x,y)$.

Two blocks in the same star are **compatible** if they share only their starting vertex. We keep two errors below $\epsilon=10^{-5}$, uniformly in the vertex.

1. The sum of absolute differences between the law of the first edge under $\mu_v$ and the uniform law on its $q_v$ choices.
2. For every fixed block in that star, the $\mu_v$-probability of an incompatible block with a **different** first edge.

At $r_0$ take ordinary nonbacktracking paths with the first edge uniform and $\pi_v=q_v$. They are simple and two different paths of this length from $v$ with the same endpoint would give a cycle of length at most $2r_0$. Paths leaving by different first edges cannot meet again for the same reason. The errors vanish, the reversal and offset claims follow from the uniform dart law, and $m\le 2^{1-r_0}$.

## 2. Choosing the next block

On each star we need a stochastic transition matrix $B$, reversible for $\mu_v$, supported on compatible pairs. We claim it can be chosen with

$$0.99\mu_v(b)\le B(p,b)\le 1.51\mu_v(b)\quad\text{on compatible pairs},\qquad B\succeq -0.51I$$

in the $\mu_v$ inner product. The forbidden mass at each row is at most $1/3+2\epsilon<0.34$.

Here are the details. Suppress $v$, put $q=q_v$, $c=q/(q-1)$, and set $T(p,b)=c\mu(b)$ on compatible pairs and zero elsewhere. Its row sums $h$ differ from one by at most $3\epsilon$. We use the maximum absolute row sum norm. The inverse of $\operatorname{diag}(h)+T$ has norm at most five.

* For $3\le q\le5$, every first-edge class has positive mass. Let $U$ choose another class uniformly, then use its conditional law. The first error and forbidden mass outside one's own class give $\|T-U\|_\infty\le3\epsilon$. Write $H$ for averaging inside classes and $A_0$ for averaging those class means uniformly. Then $(I+U)^{-1}=I+(H-A_0)/(q-2)-A_0/2$, of norm at most $3.5$. Perturb by at most $6\epsilon$.
* For $q\ge6$ let $A$ be averaging under $\mu$. The difference $\|T-A\|_\infty$ is at most $1/(q-1)+1/q+2\epsilon$. Since $(I+A)^{-1}=I-A/2$ has norm at most $1.5$, the same geometric series for the inverse gives the claim.

Solve $(\operatorname{diag}(h)+T)f=1-h$. Then $\|f\|_\infty\le15\epsilon$, and

$$B(p,b)=T(p,b)(1+f(p)+f(b))$$

has the required row sums, symmetry with respect to $\mu$, and entry bounds. To check the eigenvalue bound, compare with $T_0$ given by $c\mu(b)$ for different first edges and zero otherwise. For any real vector $z$,

$$\langle z,T_0z\rangle_\mu
=c\left[\left(\sum_p\mu(p)z_p\right)^2-\sum_C\left(\sum_{p\in C}\mu(p)z_p\right)^2\right]
\ge-c(1/q+\epsilon)\|z\|_\mu^2,$$

summing over the first-edge classes $C$. Also $\|B-T_0\|_\infty\le 30\epsilon(1+3\epsilon)+1.5\epsilon<32\epsilon$. This bounds the absolute eigenvalues of the self-adjoint difference and proves the assertion.

Take $P=JB$, meaning $P(p,b)=B(Jp,b)$, with $B$ block diagonal over all stars. A chain of $s$ blocks starts with $\mu_x$ and uses $P$ thereafter. The masses $w$ are stationary and the weight of a chain started with mass $\pi_x$ is unchanged by reversing the chain and all its blocks. Indeed $w_{Jp}=w_p$ and $w_pP(p,b)=w_{Jb}P(Jb,Jp)$. In particular the endpoint matrix $E_s$ of the chain is reversible for $\pi$. Consecutive blocks meet only at their join.

## 3. Returning at a prescribed block length

We prove a bound for an even integer $s\ge4$. For each $x$ put $\tau_x=\sum_{o(p)=x} P^s(p,p)$. These are ordinary diagonal entries, without extra weights. Then

$$\max_{x,y}E_s(x,y)\le2D\left(10000(0.98)^s+8\max_x\tau_x\right). \tag{1}$$

This part of the proof concerns the endpoints only. Let $S$ choose a block according to $\mu$ and $F$ read its start, so $A=FS$ is conditional averaging on each star, $SF=I$ and $E_n=SP^nF$. Write $r_x(n)=E_n(x,x)$, using $r_x$ only for returns.

### A positive comparison sequence

For each $x$ there exists a finite sum $H_x(n)$ of terms $ab^n$ with $a\ge0$, $b\ge0.76$, such that for $0\le n\le s$,

$$H_x(0)\le106,\qquad r_x(n)\le H_x(n),\qquad
H_x(n)\le r_x(n)+200(0.8)^n\quad(n\ \text{even}).$$

For completeness, adapt the finite symmetric matrix construction of [TreeWalks](TreeWalks.md). Work in the inner product with weights $w$. Set $\gamma=0.51$, and take positive square roots

$$C^2=(B+\gamma I)/(1+\gamma),\qquad U^2=\gamma(I-C^2)/(1+\gamma).$$

They exist by section 2 and the stochasticity of $B$. On layers $0,\ldots,s+1$ of this space form the self-adjoint block tridiagonal matrix $T$ with diagonal $CJC,0,\ldots,0$ and consecutive links $U,\sqrt\gamma I/(1+\gamma),\ldots,\sqrt\gamma I/(1+\gamma)$. Let $v$ be the indicator of the star at $x$ divided by $\sqrt{\pi_x}$. It satisfies $Cv=Bv=v$ and $Uv=0$. Define

$$u_n(0)=CP^nv,\quad u_0(i)=0\ (i>0),\quad u_{n+1}(1)=(1+\gamma)UCP^nv,\quad
u_{n+1}(i+2)=\sqrt\gamma\,u_n(i+1).$$

Then $u_1=Tu_0$ and $u_{n+2}=(1+\gamma)Tu_{n+1}-\gamma u_n$ up to time $s$. In row zero the terms before subtraction for $y=P^nv$ are $CP^2y+\gamma CBy$ and $\gamma C(I-B)y$. The other rows follow by substitution and layers above the time index vanish. Thus $r_x(n)=\langle u_0,u_n\rangle$ is a convex combination of $Q_n(z)$ at real spectral parameters, where

$$Q_0=1,\quad Q_1=z,\quad Q_{n+2}=(1+\gamma)zQ_{n+1}-\gamma Q_n.$$

Reduce to $z\ge0$ by parity. For roots $b,c$ of $X^2-(1+\gamma)zX+\gamma=0$ ordered by decreasing modulus, the residual identity $Q_{n+1}-bQ_n=(z-b)c^n$ holds even at a repeated root. If $|b|\le0.76$, then $|z-b|\le2$ and induction gives $|Q_n|\le100(0.8)^n$. Otherwise both roots are real since $\sqrt\gamma<0.76$. We have $b>0.76$, $0<c\le0.51/0.76$, and

$$Q_n=\lambda b^n+(1-\lambda)c^n,\qquad
\lambda=\frac{b-\gamma c}{(1+\gamma)(b-c)}\in[0,6].$$

Keep the weighted leading terms in the latter case and add $100(0.8)^n$. This gives the claimed $H_x$, with the even comparison valid also for the original negative parameters.

There is a useful **cross estimate**. The same calculation with normalized star indicators $v_y,v_z$ gives

$$\sqrt{\pi_y/\pi_z}\ E_n(y,z)=\langle u_0^y,Q_n(T)u_0^z\rangle.$$

The majorant used for each scalar term bounds its absolute value at every time. Cauchy–Schwarz in the common eigenbasis therefore gives

$$E_n(y,z)\le\sqrt{\pi_z/\pi_y}\sqrt{H_y(n)H_z(n)}.$$

### Bounding the closing turn

Put $M=\max_x H_x(s)/\pi_x$ and choose a maximizing $x$. If $M<10000(0.98)^s/\min\pi$, the cross estimate already suffices since $\max\pi/\min\pi\le2D$. Otherwise

$$r_x(s)\ge0.98\pi_x M,\qquad H_y(s-2)\le1.06\pi_y M.$$

For the latter, use $H_y(s-2)(0.98)^2\le H_y(s)+H_y(0)(0.98)^s$ by splitting terms at base $0.98$. In particular $E_{s-2}(y,z)\le1.06\pi_z M$.

Entrywise $P\le1.51PA$. In each row $p$, $PA$ is the law at $e(p)$. Its restriction $N$ to forbidden choices satisfies $PA\le1.01P+N$ since section 2 gives $B(p,b)\ge(1-30\epsilon)\mu(b)$ on allowed pairs. Averaging the last turn allows us to write

$$r_x(s)=\sum_{o(a)=x}(P^s A)(a,a)\le1.01\tau_x+\sum_{a,b}P^{s-1}(a,Jb)\mu_x(a)\mathbf1_{\{a,b\ \text{incompatible}\}},$$

where $a,b$ start at $x$. Smoothing at both ends gives

$$P^{s-1}(a,Jb)\le1.51^2 E_{s-2}(e(a),e(b))\mu_{e(b)}(Jb).$$

Here it is essential to retain the change of mass at the second endpoint. Reversal gives $\mu_{e(b)}(Jb)=\pi_x\mu_x(b)/\pi_{e(b)}$. Combining this with the bound on $E_{s-2}$ cancels $\pi_{e(b)}$. The excess is at most

$$1.51^2\cdot1.06\pi_x M\sum_{a,b\ \text{incompatible}}\mu_x(a)\mu_x(b)\le
1.51^2\cdot1.06\cdot0.34\pi_x M.$$

It follows that $\tau_x\ge\pi_x M/8$. Now $E_s(y,z)\le\pi_z M$ proves (1).

## 4. Two cuts at a repetition

Take $s$ a power of two, $s\ge4$, and write $R=rs$. Every cyclic chain contributing positive weight to $\tau_x$ consists of simple blocks with compatible neighbors, including the last and first. If no two cyclically nonadjacent blocks intersected, this would be a simple cycle of length $R$. Hence some such pair intersects.

Here are two elementary counting rules for linear chains, with weight equal to the initial law $\mu$ followed by transition probabilities. We allow a prescribed reset at a join, using a fresh block from $\mu$ at the current vertex. This preserves $w$ as well.

* If the starting vertex ranges freely, the total weight of chains through a given vertex $y$ at a fixed offset is at most $q_y/\min\pi\le2D$. Indeed, giving the starting vertex mass $\pi$ instead makes this at most $q_y$ by stationarity and the offset hypothesis. This includes block boundaries.
* In a sum over a block connecting two prescribed vertices $u,v$, bound the turn into it by $1.51\mu_u$ and the turn out of it by $1.51\mu_v$ on the following block. The connecting block now sums to $K(u,v)\le m$. The following chain has the usual initial law. This costs a factor of at most $1.51^2m$ and decouples the two chains, allowing the vertex after the cut to range freely.

Fix two intersecting nonadjacent blocks and a pair of offsets witnessing equality of vertices. In each of the two open gaps between the blocks choose one intervening block. Apply the second rule to both. The four turns are distinct, even if a remaining chain has only one block. There are now two linear chains, each containing one marked block. The root $x$ is at a block boundary, so it remains on one of the chains, possibly at its endpoint. Sum this chain with that restriction at cost at most $2D$. Its marked vertex is now fixed, so the other chain costs at most $2D$ by the first rule. This argument counts the ordinary cyclic product of transitions as required by the trace. There are at most $s^2(r+1)^2\le4R^2$ choices of block pair and offsets. Therefore

$$\max_x\tau_x\le4R^2\cdot1.51^4m^2(2D)^2\le100D^2 R^2m^2. \tag{2}$$

## 5. Removing bad paths at both ends

We must keep the block invariant when passing to length $R$. Let a proposal be the linear chain of $s$ blocks started from the specified vertex. It is allowed to have repetitions across nonadjacent blocks. For a fixed proposal $p$, start an independent proposal $z$ at its **starting** vertex. Define $b(p)$ as the probability of a shared vertex between some block of $p$ and some block of $z$ **other than the pair of their two first blocks**. That is, exclude only the comparison of block 1 with block 1.

For a random proposal $p$ from any given $x$, each of the following three quantities is at most $64 D R^2m$.

1. The probability that $p$ is not simple.
2. The expectation of $b(p)$.
3. The expectation of $b(Jp)$, where $Jp$ reverses the whole proposal.

For the first, any repetition requires two nonadjacent blocks. For fixed blocks and offsets, cut one intervening block. Sum the first chain from $x$, then the second subject to the specified vertex equality. The cost is at most $1.51^2m\cdot 2D$. For the second, at least one of the two marked blocks is not first. Condition on the other proposal and cut a block before the marked block on that side, allowing the very first block as a cut with no incoming turn. For the third, sample $p$ forward from $x$, then a fresh proposal starting at its end. This is a linear chain of $2s$ blocks with one reset. The excluded pair is exactly the adjacent pair at the reset, so one can again cut an intervening block. In each case at most $4R^2$ position comparisons suffice. These estimates are uniform in $x$, including when testing the far end of $p$.

Set $\eta_a=2^{-a-16}$. Retain the simple proposals for which both $b(p),b(Jp)\le\eta_a$. Markov's inequality and the union bound show that at any vertex the discarded probability is at most

$$\lambda=2^8 D R^2m/\eta_a.$$

We will ensure $\lambda\le\eta_a$. The retention rule is unchanged by reversal. At vertex $v$ multiply $\pi_v$ by the retained probability and renormalize the law there. Hence the new unnormalized masses are precisely the old proposal masses restricted to retained paths. Reversal still holds. At each offset, even before restriction the stationary proposal mass is bounded by $q_y$ at $y$, so the offset condition persists.

The first-edge error grows by at most $2\eta_a$ since conditioning changes a probability law by at most twice the discarded mass in the sum norm. If the second error was bounded by $e\le\epsilon$, it is now at most $(e+\eta_a)/(1-\eta_a)\le e+2\eta_a$. Indeed the first pair uses the old bound for the fixed first block and the remaining pairs use $b(p)$. Finally the largest new endpoint probability is at most twice the largest proposal endpoint probability. By (1) and (2) we obtain the convenient loose estimate

$$m_{\rm new}\le 2^{20+3d}\left((0.98)^s+R^2m^2\right). \tag{3}$$

## 6. Iteration

Let $r=2^a$, $a\ge7$. At each step choose

$$b=14+\lfloor(a+d-9)/10\rfloor,\quad s=2^b,\quad a'=a+b,\quad R=2^{a'}.$$

At the initial step put $p=2^a-1$. Thereafter $a\ge21$ and we put $p=5a+4d+65$. In both cases assume $m\le2^{-p}$, and write $p'=5a'+4d+65$. The following three inequalities suffice.

$$p\ge4a+2b+d+40,\qquad 2p\ge2a'+p'+21+3d,\qquad s\ge36(p'+21+3d).$$

For the initial step use $2^a\ge112+8d$ and $2^a\ge128(a-6)$ for $a\ge7$. For subsequent steps substitute the linear expression for $p$ and $10(b-14)\le a+d-9$. For the third inequality set $j=b-14$. Then $a+d\le18+10j$ and $36(p'+21+3d)\le36(282+75j)\le 2^{14+j}$.

The first gives $\lambda\le\eta_a$. The second and third give $R^2m^2,(0.98)^s\le2^{-(p'+21+3d)}$ using $2(0.98)^{36}\le1$. Thus (3) gives $m_{\rm new}\le2^{-p'}$. The total of $\eta_a$ over all steps is at most $\sum_{a\ge7}2^{-a-16}=2^{-22}$. This keeps both errors below $\epsilon$ and each $\pi_v$ above $q_v/2$. Consequently all steps can be taken. Since the lengths tend to infinity and every retained path is simple, finiteness of $G$ gives the contradiction.

## Verification boundary

[PathBlocks.lean](PathBlocks.lean) checks the three exponent inequalities for every permitted scale, the resulting bounds on discarded mass and the new maximum endpoint probability **given the stated estimates**, and several numerical inequalities from the proof. [The axiom report](PathBlocks.log) uses only the standard three axioms. Run `MATHLIB=/absolute/path/to/mathlib4 ./check-blocks.sh` from `erdos-64/`.

The existence of the distributions and the block-turn adjustment, the generalized spectral comparison, the two-cut estimate, and the graph interpretation are written arguments here. The separate [TreeWalks theorem](TreeWalks.lean) is checked end to end under its own order and girth hypotheses. Neither result proves the conjecture in full.
