# Why the depth tests work

This is a proof of Makoto Tatsuta's characterization, with an extra result on selecting depths. The theorem numbers refer to his [NII report](https://www.nii.ac.jp/TechReports/public_html/07-010E.pdf). See the [negative proof](negative.md) for why an effective finite certificate cannot replace all the tests.

## Start with a swap

Take $S=\lambda z x y.\,z\,y\,x$. The root binds three names. The first, $z$, is the head. The two children have heads $y$ and $x$. Those children bind no names and have no children. This is a finite hereditary permutation.

At depth one we check the head and count two arguments. At depth two we also check the two child heads. This catches both duplication and divergence.

| Term | $p_1$ | $p_2$ | Every $p_n$ |
|---|---|---|---|
| $\lambda z x y.\,z\,y\,x$ | Yes | Yes | Yes |
| $\lambda z x y.\,z\,x\,x$ | Yes | No | No |
| $\lambda z x.\, z\,D$ with $D=(\lambda u.uu)(\lambda u.uu)$ | Yes | No | No |
| $(\lambda u.\lambda z.z)D$ | Yes | Yes | Yes |

The last term discards the entire divergent argument. Only the identity remains in its Böhm tree. [Worked.lean](HP/Worked.lean) checks these contrasts. The type $\Omega$ below is unrelated to the choice of a name for a looping term.

### A concrete derivation for the swap

Choose different result tags $q_0,q_1,q_2$. Set

$$
A=q_2\to q_1\to q_0,\qquad B=q_1\to q_2\to q_0.
$$

Under $z:A,x:q_1,y:q_2$, apply $z$ to $y$ and then $x$. This gives $z\,y\,x:q_0$. Abstracting $y$ first and then $x$ gives $z:A\vdash\lambda x y.z\,y\,x:B$. Each leaf pair $(q_i,q_i)$ is related at depth one by the zero-argument case. Swapping the two pairs at the root gives $A\sim_2 B$. The final rule yields $\vdash S:p_2$. See [swap_link and swap_at_two](HP/Worked.lean).

## Which terms count?

A head normal form is $\lambda x_1\ldots x_l.y\,t_1\ldots t_m$. Its label keeps the binders and $y$. Its children come from the $t_i$. A node with no head normal form has label $\bot$.

After the distinguished first binder $z$, use the following condition at a node expecting a name $y$.

1. Expose a head normal form with fresh binders $x_1,\ldots,x_l$ and head $y$.
2. Require exactly $l$ children. Match them bijectively with those $l$ binders.
3. Each child must satisfy the same condition, expecting its matched binder.

Use the greatest relation satisfying these clauses. Equivalently, exhibit a relation containing the starting pair that is preserved at every child. This allows infinite branches. Every reached node has a head. Every new binder is used once as a child head and cannot be used lower down. Conversely the original one-level occurrence condition forces this very matching. The special root binder has already been used as the root head. This is Tatsuta's Definition 2.3 and agrees with [Bucciarelli et al., Definition 9](https://arxiv.org/pdf/2602.05654#page=7).

In [Syntax.lean](HP/Syntax.lean), index zero means the nearest binder. Under $l$ more binders the expected index $i$ becomes $i+l$. The new indices are a permutation of $0,\ldots,l-1$. The swap's two children therefore use indices $0,1$, in that order. Every permutation is on a list with multiplicities. There is no test based only on set membership.

[Tree.lean](HP/Tree.lean) calls the greatest relation **Tree**. An explicit finite height bound gives **FiniteHP**. The branching is finite, so bounded height is equivalent to a finite tree. All raw inputs in the development are finite pieces of syntax.

For an infinite example take $U=\lambda r z x.z(r\,r\,x)$ and $J=\lambda z.U\,U\,z$. Two contractions turn $U\,U\,z$ into $\lambda x.z(U\,U\,x)$. The same body returns at each depth with a fresh name. A one-pair relation proves the tree condition in de Bruijn form. A bound of $n+1$ on its height would give a bound of $n$ on that same body. Height zero is impossible. [Examples.lean](HP/Examples.lean) proves both facts. This is the unary infinite expansion used in the literature, expressed by self-application.

**Input closure matters.** [Problem 20](https://tlca.di.unito.it/opltlca/opltlcasu27.html) starts with closed terms. Tatsuta imposes the variable conditions on the observed tree. On unrestricted syntax $(\lambda u.\lambda z.z)y$ has a free $y$ and reduces to the identity. It gets every $p_n$ even in the empty context. Thus **Hereditary** tests the tree, and **TLCA** conjoins syntactic closure. The closed-input theorem has exactly the requested domain. The example **free_erasure** checks the distinction.

## From finite schemes to the whole tree

Write $P_0(i,t)$ for true. At depth $d+1$ apply the node test above, using $P_d$ for every matched child. Write $T_d(M)$ when $M$ exposes a first lambda whose body satisfies $P_d(0,-)$. For $d=1$ the node must have the right head and arity, but its children are unchecked.

The operational test uses weak head steps on the function side, then descends under exposed lambdas. A weak step is deterministic. A lambda or variable spine admits no further weak step. Hence the exposed binders, head index and ordered list of arguments are unique. [Head.lean](HP/Head.lean) proves this explicitly.

A tree satisfying the greatest relation passes every finite test by induction. Conversely, take the relation of pairs passing all positive depths. At depth two the node and the expected child indices are determined. In every deeper test the same arguments occur, and a child passing one positive level determines its expected index uniquely. Thus the same permutation works at every larger depth. Each matched child passes all depths. This proves closure of the relation and rules out any change of witnesses across levels. See **PS.labels**, **tree_iff** and **hereditary_iff** in [Tree.lean](HP/Tree.lean).

Tatsuta's schemes use arbitrary compatible beta reduction. [Full.lean](HP/Full.lean) defines that version separately. Every deterministic head observation gives such a reduct. The reverse implication for the positive root tests will follow from the typing proofs. No confluence, standardization or normalization axiom is assumed.

## The type assignment

Use atoms $q_k$, markers $p_n$ for $n\ge1$, universal type $\Omega$, arrows and binary intersections. The ordinary rules are assumption, arrow introduction and elimination, intersection introduction and the two projections. Any term has type $\Omega$ in any context. The only rule introducing a marker directly is

$$
\frac{\Gamma,z:A\vdash t:B\qquad A\sim_n B}{\Gamma\vdash\lambda z.t:p_n}.
$$

At depth zero the only related pair is $(\Omega,\Omega)$. Given pairs $A_i\sim_d B_i$ and a permutation $\pi$, form

$$
(B_{\pi(1)}\to\cdots\to B_{\pi(l)}\to q_k)
\sim_{d+1}
(A_1\to\cdots\to A_l\to q_k).
$$

The sets of tags in the child pairs are pairwise disjoint and omit $q_k$. Only arrows, $q$ and $\Omega$ occur in a related pair, so tracking the $q$ indices suffices. The empty list gives $q_k\sim_{d+1}q_k$. In [Types.lean](HP/Types.lean), **Rel.next** uses two permutations of the same list of pairs, one in binder order and one in argument order. **Ty.p d** denotes $p_{d+1}$. The report's prose and grammar give different lower bounds for the two atom families. We follow its positive marker rule and the examples allowing $q_0$. Depth zero is the base relation.

## Why reduction preserves types in both directions

The [metatheory proof](metatheory.md) establishes **beta_iff** for one step at any position, then **Steps.typed** for a finite sequence. The proof handles intersections on both sides of a projection. This matters if a redex copies its argument. When the argument is erased, $\Omega$ supplies its type. The independent weak normalization argument applies to arrow and result types, including the markers. These facts do not presuppose a typing characterization.

## Completeness from arbitrary reductions

Assume a depth-$d$ scheme for a body expecting $z$. Inductively construct $A\sim_d B$ such that the body has type $B$ in every context assigning $A$ to $z$. Allow an arbitrary lower bound on all tag indices.

At zero take $\Omega$ twice. At a successor depth choose a root tag at the lower bound. Visit the children in argument order. Give each child a lower bound strictly above every tag already used. This works because each witness type is finite. Reorder the resulting pairs into binder order using the actual child matching. The link at the parent has precisely the two arrow chains displayed above.

Under the new binders, each argument has the required type by the child induction hypothesis. Apply the head variable to those arguments, then abstract the binders. Subject expansion transfers this derivation back along the chosen reduction. Finally abstract the distinguished variable using the marker rule and expand back to the input. Thus every full depth-$n$ test gives $\vdash M:p_n$. See [Build.lean](HP/Build.lean), especially **collect_links**, **Scheme.realize** and **completeness**.

## Soundness from a finite derivation

If $\vdash M:p_n$, weak normalization exposes a lambda or a variable spine. A spine with marker result in the empty context is impossible. Invert the lambda judgment after reduction to obtain a pair $A\sim_n B$ and a body typed at $B$ with its distinguished variable at $A$.

For the induction, work in a context of $\Omega$ or arrow chains ending in a tag. Require that only the expected variable can return any tag of the current pair. This holds initially. The depth-zero case imposes no condition.

At positive depth, let the two chains in the pair have length $m$ and end in $q_k$. Expose the body's head form. If it starts with $l$ lambdas, inversion consumes $l$ of the output domains. It cannot consume more than $m$, because a lambda cannot have type $q_k$. The head must return $q_k$. Older variables cannot do so by the induction invariant. Newly bound variables cannot do so by disjointness. Hence it is the expected head.

The spine inversion in [Spine.lean](HP/Spine.lean) recovers the head variable's declared chain as the consumed argument types followed by the residual output chain. Equality of lengths forces exactly $l$ arguments. There is a subtlety when $l<m$. Each unused input domain equals its corresponding output domain. At positive child depth, that equality shares a tag, so both domains came from the same pair. At zero child depth all pairs are identical. Either way the unused suffixes cancel as lists of pairs. Thus the used arguments are a permutation of the actual binders. This includes the case of zero binders.

Each child now has the type from its pair. The old distinguished variable returns the parent tag, and the siblings have disjoint tags. The isolation invariant therefore holds again at the matched child. Induction proves its scheme. See **Separate.align**, **active_perm**, **Isolated.child** in [Colors.lean](HP/Colors.lean) and **read_link** in [Read.lean](HP/Read.lean).

Combining the implications gives, for every positive $n$,

$$
T_n(M)\ \Longrightarrow\ T_n^{\beta}(M)
\Longrightarrow\ (\vdash M:p_n)\ \Longrightarrow\ T_n(M).
$$

This proves strategy independence for these tests. Taking all depths proves both directions of the characterization. The same inclusions prove equivalence to the coinductive formulation using arbitrary head normal reducts. See [Characterization.lean](HP/Characterization.lean).

## Exactly which subfamilies suffice?

For a set $S$ of positive depths, the tests indexed by $S$ characterize the closed hereditary permutations **if and only if** $S$ is unbounded. If $S$ reaches past any requested depth, truncate the deeper scheme. In particular $p_1,p_2,p_4,p_8,\ldots$ suffice. Generating this family only requires doubling. The original family already has an effective description.

For necessity, define a body $F_0(z)=\lambda x.x$ and $F_{n+1}(z)=\lambda x.z(F_n(x))$ with fresh names. Then $\lambda z.F_n(z)$ is closed. It passes exactly the positive tests up to $n$. Indeed the faulty head appears immediately at zero, and each additional correct unary node delays the first failure by one. A bound on the selected depths now gives a counterexample, including the empty selection.

**p_exact**, **subfamily_iff** and **powers_iff** formalize this observation. It compares subfamilies of Tatsuta's markers. It makes no complexity or priority claim. A finite-depth test can still involve unbounded head reduction. No fixed finite cutoff decides the full property.
