# Can another type family avoid the markers?

In Tatsuta's system, **every successful family must still give the original marker tests at unbounded depths**. This also holds for families that have no algorithmic description. They can use arrows, intersections and any of the atoms. Each target is required in the empty context. The result concerns the rules of Definition 5.1 without additional subtyping.

This section proves an extension of the [criterion for selections of markers](proof.md#exactly-which-subfamilies-suffice). It makes no priority claim.

## What counts as an exposed marker?

From a target type, follow zero or more intersection projections. Stop at any marker $p_d$ reached in this way. Call this marker **exposed**. An arrow stops the search.

| Target | Exposed depths |
|---|---|
| $p_3$ | 3 |
| $p_2\cap(\Omega\cap p_7)$ | 2 and 7 |
| $(p_9\to\Omega)\cap p_4$ | 4 |
| $\Omega\to p_5$ | None |

**Theorem.** A family $S$ characterizes the hereditary permutations among closed terms by requiring all its targets exactly when both conditions hold.

1. Every closed hereditary permutation has every type in $S$.
2. For each $n$, some type in $S$ exposes a marker of depth greater than $n$.

Condition 1 matters. Adding a bare $q_0$ to the full family would exclude the identity. The extra content of the theorem is that the second condition is necessary even when $S$ may use *any* types. The [fixed-type checker](HP/Matching.lean) decides condition 1 for any individual type. The [affine template decision](templates.md) checks both conditions for a whole infinite family when the marker indices are affine functions of shared natural parameters on finitely many fixed shapes. General sets of types need not have such a description.

For sufficiency, take a term having every type in $S$. Project to get markers at unbounded depths. The [finite-depth theorem](HP/Characterization.lean) recovers every shallower test. This proves membership. Condition 1 supplies the other implication.

## A single counterexample for each bound

Write $V=\lambda r x.r\,r$ and $E=V\,V$. One head step takes $E$ to $\lambda x.E$. A head normal form would need finitely many lambdas followed by a variable. Removing one lambda would give a shorter such observation on the same term, so none exists.

Define a chain by

$$
C_0(z,t)=t(z),\qquad C_{n+1}(z,t)=\lambda x.z\,(C_n(x,t)).
$$

Here $t$ is a template taking the current expected variable. At zero, use it with that variable. The bad terminal template $L(z)=E$ ignores its variable. Write $D_n=\lambda z.C_n(z,L)$. Then $D_n$ is closed and has exactly the first $n$ marker types. Each correct unary node buys one level. The next node has no head.

For a finite good comparison, take the terminal template

$$
W_w(z)=\lambda x_1\ldots x_w.z\,x_w\cdots x_1.
$$

Now $\lambda z.C_n(z,W_w)$ is a finite hereditary permutation for every $w$. All binders are fresh. In the de Bruijn representation the terminal argument indices are $0,\ldots,w-1$. The chain only changes which binder is nearest.

## Why every common arrow accepts every bad chain

Call a type **common** if every closed finite hereditary permutation has that type. Fix a common arrow $X\to Y$. We will prove $\vdash D_n:X\to Y$ for every $n$. We may choose a different good comparison for each arrow.

Define a nonnegative integer weight $b$ on types.

$$
b(\Omega)=0,\qquad b(p_d)=b(q_j)=1,
$$

$$
b(A\cap B)=\max(b(A),b(B)),
$$

$$
b(A\to B)=1+b(A)+b(B).
$$

Take $N=b(X\to Y)$ and $w=N+1$. Type the good comparison using commonness. Invert its first arrow. The current variable has type $X$ and the body is required at $Y$. Both weights are at most $N$.

### Two bounds

First, related types have equal weight. At a successor depth the rule permutes matched domains. A permutation leaves their weight sum unchanged, and the result tags have equal weight.

Second, suppose the type declared for $z$ has weight at most $N$. If $z\,t_1\cdots t_k$ has type $A$, then

$$
b(A)=0\quad\text{or}\quad k+b(A)\le N.
$$

Induct on the typing. In an application the function type is an arrow of positive weight. Its bound pays for the new argument and bounds the domain as well as the result. Intersections take the larger weight. A projection cannot increase it. The universal rule gives weight zero. [Width.lean](HP/Width.lean) proves both bounds without restricting the rest of the context.

### Transferring the terminal typing

At the terminal node the head variable has a declared type of weight at most $N$. Suppose the required type also has weight at most $N$. We can replace $W_w$ by $E$.

While lambdas remain, split intersections, discharge $\Omega$ immediately and peel an arrow using inversion. A tag cannot type a lambda. Each peeled arrow strictly decreases the weight. Thus at least one lambda remains at each recursive call. For $E$, use the expansion of $\lambda x.E$ back to $E$ after reintroducing the arrow.

The marker case needs care. The marker rule can introduce a pair of arbitrarily large types. But its required body type is an arrow chain ending in a tag. After inverting the remaining lambdas we would have to type the old head applied to $w$ arguments at a positive weight. If the arrows run out first, a lambda would have a bare tag type. Otherwise the second bound gives $w\le N$, also impossible. The new binders never change the type of the old head.

### Transferring one unary node

Consider $\lambda x.z\,t$. For an arrow demand, the new binder's type has weight at most $N$. For a marker demand, inversion chooses $A\sim_d B$ and assigns $A$ to $x$, requiring $z\,t:B$. The second bound gives $b(B)\le N$ and the first gives $b(A)=b(B)$. So even here the new binder stays within the bound.

For each application typing of $z\,t$, the function type of $z$ bounds the demanded argument type by $N$. We can transfer each such typing of $t$ by induction. Rebuild the application, intersections and projections, then apply the original introduction rule. The top case is immediate and a bare tag at the lambda is impossible. [Limits.lean](HP/Limits.lean) proves the entire transfer by induction on the number of unary nodes.

This replaces the terminal template in the good comparison by $E$ while preserving the arrow typing. The term $D_n$ does not depend on the chosen arrow or its weight.

## Finishing the necessity proof

Write $P(A)$ for the set of depths of the markers exposed by $A$. For each common type $A$ we have the following equivalence.

$$
\vdash D_n:A\quad\Longleftrightarrow\quad
\forall d\in P(A),\ d\le n.
$$

Projection gives the forward direction. For the reverse, use induction on $A$. An intersection of common types splits into its two common components. The top type always works. A bare tag cannot be common. The marker case is the exact depth calculation. The arrow case is the transfer just proved.

If the exposed depths were bounded by $n$, the nonmember $D_n$ would get **every** target. This argument only needs acceptance of all finite hereditary permutations and rejection of every $D_n$. It applies even if the arrows in the family grow without bound, since the comparison width can vary while the counterexample stays fixed.

See [common_arrow, common_exact, necessary and family_iff](HP/Families.lean). Lean's marker index $d$ denotes the mathematical depth $d+1$. A family can be thinned to powers of two, but nesting markers solely inside arrows cannot replace exposed markers in this system.
