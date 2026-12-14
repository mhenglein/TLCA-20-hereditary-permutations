# Deciding coverage for infinite families of types

**Result, 14 December 2026.** A finite list of type templates can describe infinitely many types. In each template the arrows, intersections and tags stay fixed. Every marker index can be an affine expression in the same natural parameters. Lean decides whether **every closed hereditary permutation has every generated type**. It also decides whether requiring those types characterizes the hereditary permutations on closed terms.

[Coverage and witnesses](HP/Templates.lean) · [Exact characterization](HP/TemplateExact.lean) · [Examples](checks/FamilySamples.lean) · [Verification](evidence/verification.json) · [Issue #1](https://github.com/mhenglein/TLCA-20-hereditary-permutations/issues/1)

## What is finite?

Write $P(j)=p_{j+1}$, so $P(0)$ is the first marker. In Lean this is `Ty.p j`. A template can put

$$
P(c+a_1 x_1+\cdots+a_r x_r)
$$

at any marker position, with $c,a_i,x_i\in\mathbb N$. Each occurrence has its own offset and coefficients. The longest coefficient list sets the arity $r$. Shorter lists omit trailing zeros. An instance supplies exactly $r$ numbers. A list of templates denotes the union of their instances. Every type in this union is required, even when two templates overlap.

For a fixed shape the vector of indices has a base vector and one period vector per parameter. Taking finite unions gives explicitly presented [semilinear sets](https://www.csa.iisc.ac.in/~deepakd/atc-common/ginsburg-spanier-PJM-1966.pdf#page=2) of marker indices. The implementation takes the coefficients directly. It has no parser or conversion from a logic of arithmetic constraints.

Let $s$ be the maximum number of arrows along a path in the type, $m$ the number of marker occurrences and $B=\max(s-1,0)$. The [finite test](HP/Templates.lean) for a template has the following bounds.

| Quantity | Bound |
|---|---|
| Parameter tuples in the full test list | Exactly $(B+1)^r$ |
| Each sampled parameter | At most $B+m^2$ |
| Each marker index passed to the fixed-type checker after renaming | Less than $s+m$ |
| Width and depth of a returned failing tree | At most $s$ each, with depth measured below the first lambda |

These are separate bounds. A sampled **type** may have very large literal indices. The [renaming proof](HP/MarkerNames.lean) justifies using bounded names inside the checker. Search over individual types can still be expensive.

## Why one value for “large” can give the wrong answer

Put $F(j)=P(j)\to\Omega$. Consider the family

$$
\big(F(y)\cap(F(x)\cap F(2y))\big)\to F(x+y).
$$

If the body under the first lambda begins with another lambda, the result arrow holds because its codomain is $\Omega$. The bare variable requires the declaration to supply that exact arrow, by [`identity_only`](HP/Extend.lean). Thus coverage of one instance holds exactly when $x=0$, $y=0$ or $x=y$. All four pairs in $\{0,1\}^2$ pass. This includes the accidental equality at $(1,1)$.

Here $s=2$ and $B=1$. The actual four samples are $(0,0),(0,1),(1,0),(3,1)$. For the last one the sampler first settles $y=1$. It keeps $x$ away from crossings at 1 and 2. The identity fails at $(3,1)$. The smaller pair $(1,2)$ also fails. **First** refers to the proved sample order, followed by the original tree order for that instance.

After `lake build`, run this example with `lake env lean Example.lean`.

```lean
import HP
open HP HP.Marker

def F (a b : Nat) := Template.arr (.p ⟨0,[a,b]⟩) .top
def trap := Template.arr (.meet (F 0 1) (.meet (F 1 0) (F 0 2))) (F 1 1)

#eval trap.tests
#eval (Marker.failure [trap]).map fun w => (w.point.args,w.term)
-- some ([3, 1], HP.Tm.lam (HP.Tm.var 0))

#eval Marker.classify [.p ⟨1,[2]⟩]                -- exact
#eval Marker.classify [.arr (.p ⟨0,[1]⟩) .top]   -- extra 0
#eval Marker.classify [.p ⟨1,[2]⟩,trap]           -- missed, with a witness
```

The first classification requires the even positive marker depths. The next puts arbitrarily deep markers under an arrow. They cannot be obtained by intersection projections. The last family has unbounded exposed markers but excludes the identity.

## Proof of the finite test

### 1. Changing high marker indices preserves coverage

For a concrete type $A$ of span $s$, let $f$ fix indices below $B$ and send each index at least $B$ to an index at least $B$. Apply $f$ simultaneously to all markers. [`covers_rename`](HP/MarkerTransfer.lean) proves that coverage of $A$ implies coverage of $f(A)$. The map may identify indices. In the example, send 3 to 1 and 4 to 2, fixing the rest. This maps the failing instance at $(3,1)$ to the covered one at $(1,1)$. Thus the converse fails.

The [fixed-type width theorem](HP/Universal.lean) reduces the conclusion to typing finite permutation trees of depth and width at most $s$. The same tree is used before and after renaming. At a marker introduction one must also transform the witness pair for the relation in [Tatsuta’s rule](https://www.nii.ac.jp/TechReports/public_html/07-010E.pdf#page=7).

* [`trim_link`](HP/MarkerCut.lean) cuts both endpoints after $k$ domain steps. On an arrow chain it descends into each domain at budget $k-1$ and keeps the result at $k$. At budget zero it retains the terminal tag. Applying the cut to each pair preserves the permutation between the orders. Tags can only disappear, so separation survives. A link at depth $d$ gives a link at depth $e$ after cutting whenever $d=e$ or both depths exceed $k$.
* [`block`](HP/MarkerTransfer.lean) follows a block of lambdas. The old head has either bounded span or a declaration from a link. Ordinary arrow binders spend a unit. A marker binder can use the current budget on both endpoints. When the old head has bounded span, every argument type it supplies fits the smaller budget, so the two budgets agree there. For a larger linked head, a level-one row is unchanged at positive budget and its [marker test](HP/RowTest.lean) only distinguishes index zero. At higher levels [tag separation](HP/Clash.lean) rules out the marker judgment. The required child exists because the binder list is a permutation.
* At the root, exposed markers always hold on hereditary permutations. Coverage also forces the widest sample to pass. Consequently each outer arrow has a result spine ending in tops after all projections. There is no marker introduction on that spine. The first possible such introduction below the root has budget at most $s-1$. This gives the stated cutoff.

For the concrete checker we use the simpler unguarded cutoff $s$. [`compact_same`](HP/MarkerNames.lean) uses an inverse on the indices that occur in the input. The root judgments then agree in both directions on the visited trees. [`scan_same`](HP/Solver.lean) transfers equality through the traversal, including the order of failures. This argument does not claim agreement on all terms.

### 2. One representative per pattern of small and large coordinates

The [affine sampler](HP/Affine.lean) recurses on the number of coordinates. For the next coordinate $x$, each form is $a x+b$, where $b$ still depends on the remaining coordinates.

* For $x<B$, plug the value into every form and recurse.
* For $x\ge B$, recursively sample the remaining forms $b$. For each resulting suffix, choose the first value at least $B$ outside a finite forbidden list. For each pair of different slopes, round the crossing down, clamp negative values to zero and exclude the result if it is at least $B$. There are at most $m^2$ exclusions. Testing one more candidate than the number of exclusions must succeed.

If two forms agree at the large representative, they have equal slopes and equal remaining values. By induction they agree at the actual tuple too. Each changed value is at least $B$ at both ends. For positive slope this follows from the large coordinate, and for zero slope it follows from induction. [`Represents.extend`](HP/Affine.lean) therefore gives a single map $f$ as in step 1, extended by the identity elsewhere.

Every actual instance follows from its representative. Conversely, all representatives are actual instances. This proves `Template.finite_iff`. The visitor scans templates in input order. At each parameter it tries the small values in increasing order before the large branch. The recursion has $B+1$ branches and removes a parameter at every step. [`visit_eq`](HP/Templates.lean) proves that the streaming visitor agrees with the ordered finite list. Each call to the fixed-type decision terminates in Lean.

### 3. Recovering witnesses and deciding exactness

`Marker.failure` returns `none` exactly on coverage. [`failure_first` and `failure_some`](HP/Templates.lean) certify the template, parameter vector and original target, every preceding sample's coverage, and the exact first tree from `Matching.counterexample` for this target. The term is closed, beta-normal, and a finite hereditary permutation. It lacks the target type.

The [family theorem](families.md) requires coverage and arbitrarily deep exposed markers. An exposed occurrence is reachable through intersections alone. One positive coefficient there suffices. Setting every parameter to $n$ makes its index at least $n$. Otherwise all exposed indices are constant. Their maximum positive depth, or zero for no exposed occurrence, is a bound $N$.

[`Marker.classify`](HP/TemplateExact.lean) gives three outcomes. A coverage failure takes precedence.

| Result | Certificate |
|---|---|
| `missed w` | A hereditary permutation fails the instance in `w.point`. |
| `extra N` | All instances cover, yet `Family.bad N` is closed, fails heredity and has every generated type. |
| `exact` | A closed term has every generated type exactly when it is a hereditary permutation. |

The bounded case uses `Family.common_exact` on the one bad chain shared by all instances. The unbounded case projects the exposed markers and uses the original characterization. This direct proof avoids an appeal to classical choice. It decides a property of the **family**. Recognition of hereditary permutations from terms remains [non-enumerable](HP/Turing.lean).

## Bounds and the open question

[`MarkerExample`](HP/MarkerExample.lean) gives types of span $k+4$ with a single marker. At index $k$ coverage holds. At index $k+1$ it fails on the same closed normal term $\lambda h\,z.\,h\,(\lambda w.\,z\,w)$ for every $k$. The construction uses $C_0=\Omega$ and $C_{n+1}=C_n\to q_n$. The relation between $C_n$ and itself holds at depth exactly $n$. A finite list of child demands covers every other required case and leaves that link test on the displayed term. [`lower`](HP/MarkerExample.lean) rules out every uniform substitution cutoff below $s-3$ for $s\ge4$.

**Open.** Can the coverage cutoff be reduced from $s-1$ to $s-2$ for all spans $s\ge4$, or can a substitution allowed at the latter cutoff destroy coverage? A failure on one selected tree alone would leave the question open. The starting type must cover all closed hereditary permutations.

The procedure accepts finitely many shapes, fixed tags and the specified affine parameterization. Arbitrary infinite families, recursively growing arrow shapes and general constraints on parameters remain outside this decision procedure. No mathematical priority is claimed. See the [internal review](reviews/README.md#affine-marker-families) and [independent scan profile](evidence/scan.md).
