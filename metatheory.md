# Why beta reduction preserves these typings

This supports the [typing proof](proof.md). All contexts are lists of types, ordered from the nearest binder outwards. A variable rule requires an actual lookup. The universal type $\Omega$ needs no lookup.

## Forward

Renaming transports a typing when each used slot has its old type at the new position. Under a binder, leave slot zero alone and shift the other images. Substitution works with a map giving a typed term at each declared slot. Under a binder, use the new variable for slot zero and shift the previous terms. Induction on the typing derivation proves both facts, including the permutation rule.

To invert a lambda judgment, follow a path of left and right projections through the proposed type. At an intersection introduction go down the selected premise. At a projection extend the path. At an arrow or marker leaf, only the right introduction rule can have typed the lambda. A tag leaf is impossible. This avoids assuming that a derivation ended in a particular rule.

At a redex, inversion gives a typing of the body with the argument's type in slot zero. Substitute the argument and drop that slot. Induction on the derivation handles all compatible positions. See [Meta.lean](HP/Meta.lean).

## Backward

Suppose $m[n/x]$ has type $T$. We seek a single type $X$ for $n$ that lets us restore $x:X$ in a derivation for $m$. Multiple occurrences can use different types. For instance, if one branch needs $A$ and another needs $B$, type the same argument at $A\cap B$. Each old use now takes the projection it needs. If the argument is unused, $\Omega$ works.

[Expansion.lean](HP/Expansion.lean) proves this by induction on the derivation of the substituted term. The invariant **Restore** carries three facts about the source context $D(X)$ at the current binder depth.

- A typing in $D(A)$ can be reused in $D(A\cap B)$ by the first projection.
- A typing in $D(B)$ can be reused in that same context by the second projection.
- A typing of the image of any variable yields a type $X$ for the original argument and a typing for that variable in $D(X)$.

At the outermost level $D(X)=X::\Gamma$. For the substituted slot take its actual type. For any other variable use $\Omega$ and weaken its typing. Under a new binder all three properties persist. A variable at slot zero can keep its typing independently of the context tail. For the others, invert the shift by reflecting lookups along the renaming, apply the earlier variable property, and shift back. This step deals with an argument used under arbitrarily many binders.

For each application or intersection introduction, combine the branch witnesses by intersection. For lambda introduction and the permutation rule use the lifted invariant. Projections preserve the witness. The top rule uses $\Omega$. This proves **anti_substitution**. Arrow introduction and application re-create the redex. A second induction lifts expansion through applications and lambdas, including derivations ending with any number of intersection rules. **beta_iff** follows at every compatible position.

## Exposing a head

Define a semantic predicate by recursion on the type. For a tag or marker require that weak head evaluation reaches a lambda or variable spine. For $\Omega$ accept every term. At an intersection require both predicates. At an arrow require weak head convergence and that applying the term to any argument satisfying the domain predicate yields a term satisfying the codomain predicate.

Every variable spine satisfies every predicate. Each predicate is closed under reversing weak head steps. Both facts follow by induction on the type. In the arrow case a step of the function also gives a step of the application.

The fundamental lemma substitutes terms satisfying the declared predicates into a typing. The lambda case already exposes a lambda. For its application clause use the induction hypothesis with the extra argument, then reverse the beta step. Marker introduction needs only the exposed lambda. Applying the lemma to the identity substitution proves weak head convergence at the required types. See [WeakNormalization.lean](HP/WeakNormalization.lean).

Finally, at a chain of arrows ending in a tag, expose a weak head. A variable spine finishes the job. Each exposed lambda removes one arrow by subject reduction and inversion. A bare tag cannot type a lambda. This is an induction on the length of the chain, yielding **has_head_q** in [Read.lean](HP/Read.lean). No strong normalization theorem is needed.
