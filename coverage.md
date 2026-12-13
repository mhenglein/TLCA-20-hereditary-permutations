# How much of a hereditary permutation can a type see?

**A type shared by every closed finite hereditary permutation is also shared by every closed hereditary permutation.** Consequently, no set of types can recognize just the finite ones by requiring all its members. The family can even be noncomputable.

This extension uses the empty context and the exact rules of [Tatsuta, Definition 5.1](https://www.nii.ac.jp/TechReports/public_html/07-010E.pdf), with no extra subtyping. It is separate from the original solution to [TLCA 20](https://tlca.di.unito.it/opltlca/opltlcasu27.html). No priority claim is made.

## The main result

All the input terms are finite syntax. The distinction concerns the Böhm tree, the possibly infinite tree obtained by exposing successive heads under lambdas. Let HP denote hereditary permutations and FHP the ones with finite trees.

Give each type a natural number measuring how deeply it can inspect a permutation.

$$
r(\Omega)=0,\quad r(q_k)=1,\quad r(p_n)=n+1.
$$

$$
r(A\cap B)=\max(r(A),r(B)),\quad
r(A\to B)=\max(r(A)+1,r(B)).
$$

Here $n$ starts at one. Lean writes the mathematical marker $p_{d+1}$ as `Ty.p d`, so its rank is $d+2$.

**Finite approximation.** If a term passes the depth $d$ test, one closed FHP of height at most $d+1$ matches all its judgments at rank at most $d$. This means both success and failure agree for every one of those types. At depth zero the premise only asks that a first lambda be exposed.

Here is why the bound works.

1. In a variable applied to arguments, suppose the declared head type has rank at most $d+1$. Each required argument type has rank at most $d$. An arrow pays one rank for its input. Taking an intersection or projecting from one preserves the bound. A universal typing can discard the argument.
2. Inverting a lambda typed by an arrow of rank at most $d+1$ gives a binder of rank at most $d$. A marker rule might introduce large types. But both sides of a related pair at depth $j$ have rank at most $j$ by induction on that relation. Thus inverting a marker gives the same required rank bound. Arbitrarily many consecutive lambdas are allowed.
3. Cut at depth $d$. At the frontier insert the variable that the parent expects. Its rank-zero tests are all trivial because only $\Omega$ and its intersections have rank zero. At each preceding node retain the head, all binders and the actual permutation. Use the two bounds above to replace each child while preserving the required typings in both directions. The proof also checks scope and the height bound.
4. Subject reduction and expansion transfer the result from the exposed forms back to the original term.

**Converse.** Suppose a term can be matched by some FHP at every rank. For each $n$ choose rank $n+1$ and look at $p_n$. The finite witness has that type. The original term must therefore have it too. Tatsuta’s characterization gives HP.

[FiniteCoverage.lean](HP/FiniteCoverage.lean) proves these statements in `finite_representative` and `approximation_iff`. The finite witness can depend on $d$. It need not depend on the individual type of that rank. The Lean approximation theorem also allows an open input whose free variables disappear under reduction. The witnesses are always closed. The claim about distinguishing HP from FHP uses the original closed domain.

## What changes

- **No family for finiteness.** If every finite HP has a target $A$, compare any HP with a finite witness at $r(A)$. The witness transfers $A$. Apply this separately to every required type. An explicit infinite HP then contradicts exact recognition of FHP. The Lean theorem `no_family_for_fhp` quantifies over all sets of types.
- **A simpler characterization.** HP is the smallest class of closed terms containing FHP that can be defined by requiring all members of a family of types. Every such class contains HP, and Tatsuta's markers realize equality. See `least_iff`.
- **One marker per common target.** A fixed type $A$ holds for all finite HP exactly when every term of type $p_{\max(1,r(A))}$ has type $A$. This is a semantic implication between typings. [The unrestricted test below](#unrestricted-coverage) decides this particular implication by deciding commonness.
- **A smaller positive test.** To establish that a particular family characterizes HP, the earlier criterion required acceptance of all HP and unbounded exposed marker depths. The first requirement can now be replaced by checking each target $A$ against finite permutations of height at most $r(A)+1$. `exact_iff` proves the equivalence. Width is still unrestricted.

## Two ways a simpler bound can fail

### Low rank can count many children

Let $X_k$ have $k$ input arrows, each with domain $\Omega$, ending in $q_0$. Every $X_k\to X_k$ has rank two. Yet on a permutation-shaped root with $m$ children it works precisely when $m\le k$. For $m\le k$ the head consumes the $m$ arguments at $\Omega$. If $m>k$, some lambda would have to be typed at the bare tag $q_0$.

Thus any fixed width cutoff for rank two misses some counterexample, even at tree height two. This refutes a bound that uses only rank. The span bound below uses the whole target. See `arity_iff` and `next_width`.

### Arrows alone can inspect arbitrary depth

Define $B_0=\Omega$ and $B_{j+1}=B_j\to\Omega\to\Omega$. Take $T_j=B_j\to B_j$. No marker or result tag occurs in these targets.

Every HP has every $T_j$. Indeed, a correct node with no children uses its head variable directly. Two or more binders allow the universal rule after two lambda introductions. With exactly one binder, the head application requires the child at $B_{j-1}$, so one level of the check passes to the child.

Start with $n$ correct unary nodes. Compare two closed terminal terms.

| Terminal | What happens after the prefix | Which $T_j$ hold |
|---|---|---|
| $(\lambda u.uu)(\lambda u.uu)$ | Loops without exposing a lambda | Exactly $j\le n$ |
| $V V$ where $V=\lambda r x.r r$ | Exposes more lambdas forever without reaching a variable head | All $j$ |

Both terms fail to be HP after the prefix. The first is detected because the next arrow requires a lambda or a variable spine. The second is the earlier `bad n` counterexample accepted by every arrow that is common to FHP. [ArrowDepth.lean](HP/ArrowDepth.lean) proves the distinction in `loop_iff` and `all_arrows_miss`.

So arbitrary arrow types can detect failures deep in a chain. Here $T_j$ has rank $j+1$, while depth $j$ suffices. The general rank bound need not be minimal. They still cannot replace the exposed marker tests needed for a full characterization.

## The fragment decision

**The first decision preserves both successes and failures on a fragment.** [Theorem 9](paper.pdf#page=13) bounds width by the maximum number of arrows on a type path. The height bound is one more than this number. [Theorem 10](paper.pdf#page=14) uses these bounds to decide coverage whenever the outer intersections split into markers and types satisfying the polarity condition. Result tags and the universal type are included.

### Using the checker

Run `lake build`. To try your own types, save this example to a local file and run `lake env lean` on that file.

```lean
import HP
open HP HP.Decision

#eval solve (.arr .top .top)
#eval classify (Coverage.window 1)
#eval solve (.arr (.p 1) (.p 1))
#eval solve (let X := Ty.arr (.p 1) (.arr .top .top); .arr X X)
```

The first answer is `yes`. The next two are `no` with a closed term, and the last is `unsupported`. The [executable checks](checks/Audit.lean) lock these outcomes. In Lean, `Ty.p 1` means mathematical $p_2$.

- [classify](HP/Decide.lean) uses the proved fragment directly. At $X_1\to X_1$ it finds the swap. Every negative result is a closed finite hereditary permutation that fails the target.
- [solve](HP/Extend.lean) also runs tests valid on arbitrary types. It can return a different counterexample. For example, it can reject an entire intersection from one failed conjunct even if another is unsupported.
- [decideCoverage](HP/Decide.lean) gives a Lean `Decidable` value for the quantified proposition given a proof that the target is supported. [decideMarkerFree](HP/Decide.lean) takes the simpler marker-free premise.

## Typing and search for arbitrary targets

The [second-marker example](HP/Need.lean) rules out a target-only bound on the size of every necessary witness. [Theorem 12](paper.pdf#page=16) restores a finite bound for a given normal term and target. [The proof](HP/Replay.lean) selects arrow keys once for the whole derivation. The original checker can then enumerate all needed [relation witnesses](HP/LinkList.lean). The [bounded derivation theorem](HP/Intermediate.lean) checks each intermediate judgment. It promises the existence of one bounded proof.

```lean
import HP
open HP HP.Decision HP.Fixed
def B := Ty.arr (.p 1) (.arr .top .top)
#eval width (Need.term 0) Need.goal
#eval Constraint.test (Need.term 0) Need.goal
#eval search (.arr B B) 0
#eval investigate (.arr B B) 1
```

These give `10`, `true`, `none` and the counterexample $\lambda z x.z(\lambda u.x\,u)$. Width ten bounds the marker inputs in the first proof. Width one bounds the number of children in the last search. These bounds answer different questions.

- [Constraint.test](HP/Symbolic.lean) checks a term in the empty context. It agrees with [Fixed.test](HP/FixedDecision.lean) on normal inputs. Success is sound on any term. Completeness requires beta-normal syntax. `decideFixed` takes that premise explicitly. [Finite permutations](HP/Trees.lean) have normal representatives preserving typing. This existence result does not normalize arbitrary lambda terms by running the checker.
- [Fixed.search](HP/WidthSearch.lean) checks normal trees through height $\mathrm{rank}(A)+1$ at the supplied width. A returned term is a genuine counterexample. If width $n$ passes then every smaller width passes. [Theorem 13](paper.pdf#page=19) proves both the universal test and eventual discovery of an existing failure.
- [Fixed.investigate](HP/WidthSearch.lean) calls `solve` first. On an unsupported target, it returns a new counterexample if the width search finds one. It preserves `unsupported` if that search passes.

## Combined coverage decision

[Theorem 14](paper.pdf#page=19) also bounds the test set by the span for types in which every intersection occurs positively. Count arrow domains on each path. A positive position has an even count. Each proper child then has a fixed list of input types whenever a nontrivial neutral result is required. The proof varies one child at a time. It gives a coverage criterion, without claiming a single tree that simultaneously matches all the new types.

[Theorem 15](paper.pdf#page=21) checks a stronger property of an arrow. It lets the head take any list of arguments, including open terms. The test is exact for that property. Success implies coverage. Failure of that stronger test alone gives no answer about coverage.

```lean
import HP
open HP HP.Uniform
def B := two (.p 1)
def E := two .top
def G := two (.arr (.p 1) .top)
#eval resolve 0 (.arr B B)
#eval resolve 0 (.arr G G)
#eval resolve 0 (.arr (.meet B E) B)
#eval resolve 0 (.arr (.meet G (.q 9)) G)
```

Here `two D` means $D\to\Omega\to\Omega$. The results are a counterexample, `yes`, `yes` and `unsupported`. The zero budget limits only the final general search. The complete tests use their own bounds and may find a different witness from `investigate`.

- [available](HP/Positive.lean) is a sufficient domain for a total decision. It splits exposed intersections, then admits either polarity condition or success on the stronger property. `decideAvailable` takes this Boolean premise. `decidePositive` takes just the intersection condition.
- [resolve_failure](HP/Combined.lean) proves the combined solver eventually finds a negative answer at some budget exactly when a closed hereditary counterexample exists. This includes inputs outside `available`.
- The last example illustrates a limit of the implementation. We can derive it on paper from $G\to G$ by projecting $G$ at each use of the head. The extra tag is immaterial. This earlier executable test has no general rule for discarding such alternatives. Choosing a single projection cannot be a complete rule, as [the mixed example](HP/Mixed.lean) shows.

### Why several alternatives can be necessary

The [worked example](paper.pdf#page=22) is now [proved in Lean](HP/Shape.lean) for every marker level. Take $B=p_2\to\Omega\to\Omega$ and $T=(\Omega\to\Omega)\to\Omega\to\Omega$. The type $(B\cap T)\to B$ covers every permutation. For a root with one child, project $B$ if the normal child is the new variable and $T$ if it is a lambda. For no children, project $B$. At two or more children the two lambdas suffice. The finite representative theorem lets us use these normal cases.

A fresh free child has neither $p_2$ nor $\Omega\to\Omega$, so arbitrary arguments are too strong a test. The [program checks](checks/Samples.lean) confirm that `Uniform.resolve` reports `unsupported` at budgets zero and one. `Joint.assess` proves coverage here.

## Joint coverage

[Theorem 16](paper.pdf#page=22) decides whether each child has at least one type in a finite list. Different children can use different alternatives. Each request gives a declaration and a demand. Start negatively in the declaration and positively in the demand. Reverse signs in arrow domains. For each request, at least one condition must hold.

- The declaration has no positive marker.
- The demand has no positive marker.
- Neither side has a negative tag.
- Every positive marker is the first marker.

[One representative](HP/Shared.lean) preserves every answer for a child at once. Its budget is one more than the maximum span in the requests, or zero for an empty list. It preserves successful and failed judgments. In particular, marker-free declarations and single marker declarations permit arbitrary lists of demands.

For a single declaration `D` and demands `ys`, use [decideGoals](HP/Alternatives.lean) with a proof of `Safe false D`, or `decideAlternatives` with a proof of `(goals D ys).all fits = true`. The older Boolean `Joint.covers` alone is conclusive on success only in the proved domain. The [width search](HP/Beyond.lean) finds any failure for an arbitrary list at every sufficiently large width.

### Multiple children

A row lists the demands from one [sequence of arrow choices](HP/Routes.lean) on the same head. [Proposition 17](paper.pdf#page=24) proves a decision by splitting the rows in every way. Either the tails of the selected rows cover all remaining children, or the heads of the other rows must cover every possible first child. Each split needs a successful test. At zero columns there must be an empty row.

Under two declarations of $p_2$, let $L=\Omega\to\Omega$. Each column of the rows $(p_2,p_2)$ and $(L,L)$ passes separately. A variable followed by a lambda defeats both rows. Adding the two mixed rows covers every pair. See the [checked examples](checks/Audit.lean). The [earlier row checker](HP/Oracle.lean) assumes rows of the same length and admissible cells.

### Reductions in both directions

[Theorem 18](paper.pdf#page=24) proves that a decision for one declaration and any finite list of alternative demands would decide coverage for every target. At each result arrow, the [algorithm](HP/Reduction.lean) tests the current number of arguments under every permutation and continues with one more binder. A given column always has one declaration. Conversely, the [encoding](HP/Embed.lean) turns any such list into a single common-type question. Only the one-child case can then need a choice of arrow.

Use [Joint.assess](HP/Evidence.lean) for the finite table decision. It returns `none` when a cell fails the syntactic test. `Joint.combined n A` first tries the earlier procedure at width $n$. A Boolean answer is conclusive. A negative answer from the table decision itself supplies no term. Use `Constraint.counterexample` to obtain a witness without choosing a width.

## Unrestricted coverage

[Theorem 20](paper.pdf#page=25) gives a finite test for **every target**. Let $n=s(A)$ count the arrows on a longest path through $A$. Intersections and atomic types add nothing. If $A$ fails on any closed hereditary permutation, it fails on a closed normal one with at most $n$ children at each node and at most $n$ edges along any branch. The first lambda is separate. [Width is sharp](HP/Sharp.lean) even at rank two.

For alternative pairs $(D,B)$ take the maximum span of $D\to B$, or zero for the empty list. [One small child](HP/Universal.lean) preserves every failure at once. It suffices to transfer successful typings from that child to the original one. The earlier two-way result for the four sign conditions is still useful.

- [Rows](HP/RowTest.lean) have $r$ universal inputs and a terminal tag. With at least one lambda left, the first marker succeeds precisely when there are at most $r$ arguments. A deeper marker needs exactly $r$.
- [A deeper link](HP/Clash.lean) blocks any such marker on a canonical node. The new binder must head a child with a terminal tag forbidden by the old link.
- [Resizing](HP/Retune.lean) keeps the two sides of a marker witness related. If a shortened declaration must grow, its paired demand was too large for a bounded head to supply. [Restoration](HP/Compress.lean) uses this to avoid imposing a fixed bound on all intermediate types.

For a common target, the [sufficient marker](HP/Sharp.lean) can use the minimum of the rank and the larger of the span and the largest exposed marker index. Round up to one if necessary. A high marker index under an arrow can now be ignored in this second bound.

### Three essential alternatives

Let $R=p_1\to q_9$, $D=(\Omega\to q_0)\cap R$ and $L=\Omega\to\Omega\to\Omega$. The list $[L,p_j,R]$ covers every child for each $j\ge1$. Removing any one demand breaks coverage.

| Child with expected head $x$ | Only successful demand on this example |
| --- | --- |
| $x$ | $R$ |
| $\lambda y.x(\lambda z.yz)$ | $p_j$ |
| $\lambda yz.xzy$ | $L$ |

[The Lean example](HP/Trio.lean) proves all three failures and coverage for the full list. For $j>1$ the pair $(D,p_j)$ contains a deep positive marker and negative tags. The [regression checks](checks/Audit.lean) include a single type encoding the $j=2$ example. The earlier table test returns `none`. The unrestricted decision returns `true`.

### Cost and remaining question

For the three-demand example at $j=2$, the child list has budget three. It takes 1,083 candidate bodies to exhaust the full list of shapes. The equivalent single type has span four. An exhaustive direct run on that target would visit 2,439,742,884,633,287 candidates. [The count](paper.pdf#page=30) follows from the enumeration recurrence and is separate from the Lean correctness proof. The regression test for the encoded example uses `Deep.viaChildren`.

The original witness generator materializes finite lists. It tries width one and tags zero and one before the full bound, and skips impossible searches when a known head has no tag. The full list can still exhaust practical time or memory even on small examples. The proofs establish termination in Lean.

[Both scans](HP/Solver.lean) retain the [shortcut for the widest first sample](HP/Universal.lean). The single-type decision still leaves the quantifier over an arbitrary infinite family and the requirement of unbounded exposed marker indices.

## Symbolic marker search

[Theorem 25](paper.pdf#page=30) removes the list of concrete marker witnesses. A link shares its result tag between both ends. The solver gives this tag a fresh name. It can take any value, including one in the target. [Matching](HP/Unify.lean) equates corresponding tags while separation adds disequations between the result and its children and across distinct children. [Elimination](HP/TagStore.lean) solves these requirements together. Two uses of the same binder must agree.

[The head test](HP/HeadGuard.lean) only rejects impossible plans. For example, if the head is the marker's own binder, it must take exactly as many arguments as there are further leading lambdas. When the head comes from the older context, its [possible results](HP/Hints.lean) can fix the last domains in a chain. The [generator](HP/Generate.lean) tries the remaining shapes and visits orders until one works. It may still visit every permutation.

[Proposition 28](paper.pdf#page=33) tests $\lambda f x.f x$. Put $T_{ijk}=q_i\to q_j\to q_k$. At $(T_{ijk}\to T_{jik})\to p_{d+1}$, a typing exists exactly when $d>0$ and all three tags differ. The [Lean proof](HP/SwapTest.lean) reduces the question to one related pair. At level one its domains would have to be $\Omega$. Above that level the two bare tags can be exchanged, provided they also avoid the terminal tag.

[The coverage proof](HP/Solver.lean) preserves the first failing tree for each scan, including absence of a failure. In the [recorded runs](evidence/bench.md), the solver was faster in all seven paired rounds on the encoded three-demand example at $p_8$. On the small pool it was faster in one of seven rounds for direct search and four of seven for tables. On both pool scans its median was higher. These local measurements can fluctuate.

## Matching the children

[Theorem 29](paper.pdf#page=34) gives the same answers as the constraint solver at **each** width. The conclusion includes the first failing child and the first closed counterexample. [Matching.test](HP/Matching.lean) is sound on every input. Completeness for typing assumes beta-normal form. There is no such input restriction on the target of either coverage decision.

- For a closed normal marker abstraction, [read the head indices](HP/HeadMatch.lean). Check arity and width. If more than one level remains, recursively match the child indices to the newly bound positions. The first level alone ignores children. For example, $\lambda xab.x\,b\,b$ has marker type $p_d$ exactly for $d=1$. Lean proves the full equivalence in `repeated_iff`.
- For an older head, [trace the available arrows](HP/MatchPlan.lean). Direct use of the marker binder at a nonempty demand fixes its type. An independent route can pair its result with itself. Recheck the entire body so that repeated uses agree. One unresolved route keeps the full search.
- Concrete endpoints [match by terminal tag](HP/KeyMatch.lean). At positive child depth separation makes the matching unique. At depth zero all children are $\Omega$, and multiplicities matter. The largest chain length anywhere in either endpoint is [the exact width](HP/Fan.lean) for a related pair. Thus `Matching.related d X Y` decides the relation at depth $d$ without a width argument.
- A symbolic endpoint may contain two names whose values coincide. [Edge matching](HP/EdgeMatch.lean) tries unused partners and checks consistency after each edge. [Lifting the matching](HP/Connect.lean) accounts for repeated values. The [continuation proof](HP/Under.lean) justifies testing rigid tags literally.

The [paired measurements](evidence/matching.md) include negative tests and slowdowns. It remains open here how to reduce the choices for unresolved routes and limit the number of candidate trees.
