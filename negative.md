# Why effective finite derivations cannot characterize all hereditary permutations

A finite proof can be found by searching through candidates. An infinite Böhm tree can pass every check tried so far and fail at the next node. The following diagonal argument turns this difference into a theorem.

## The exact claim

A recursively enumerable set has a machine which halts exactly on its members. [Turing.lean](HP/Turing.lean) proves that **no binary Turing machine** does this for hereditary permutations. The contradiction holds even if we only require the machine to be correct on closed inputs. The final theorem about inference systems quantifies over three arbitrary finite transition tables. It assumes no decision procedure for the language or the rules.

The proof uses a second formulation internally. [Negative.lean](HP/Negative.lean) uses recursive enumerability in its finite-witness form. A predicate $P$ on lambda terms is recursively enumerable, written **RE**, when one closed lambda program $v$ has these properties.

1. On the syntax code of any term $t$ and a natural number $k$, it reduces to a Church boolean.
2. $P(t)$ holds exactly when some $k$ gives true.

The program must give a boolean for invalid certificates too. **EnumerableOn Closed** only asks for this behavior on closed inputs. No arbitrary function from numbers to terms serves as a program. **flags_distinct** proves that a program cannot reduce to both booleans. Applying each result to a swap and a faulty term would otherwise contradict invariance of the first depth test.

[Tape.lean](HP/Tape.lean) uses one two-way infinite tape with blank bit zero. A state is a row of a finite table with one action per bit. An action writes a bit, moves left or right and names a next state. A missing row halts. For observations after halting, the configuration stays fixed. Two finite lists describe the visited region. The first starts immediately to the left of the head, the second at the head. Reading past either list gives a blank. A left move makes the previous left bit current and puts the written bit next on its right.

A leaf is the bit 1. A fork is 0 followed by the two subtree codes. **word_prefix** proves unique parsing even in front of arbitrary suffixes. Thus trailing blanks cannot merge distinct inputs. Judgment trees and ordered premise lists use the same finite data language.

[Compile.lean](HP/Compile.lean) represents the state and both tape halves by closed lambda terms. A finite case analysis implements the entire table. Operations on the two lists read a bit, remove its first cell or add one cell. **step_program** and **halt_program** implement one step and the halting test. A fold on the syntax tree produces the input tape, and a Church numeral iterates the step program. **bounded** proves the result for every finite table, input and time bound. This constructs the total verifier needed above from any putative recognizer. Only this direction is needed. The main theorem does not assume an equivalence of machine models.

## Tatsuta's proof

[Tatsuta, section 3](https://www.nii.ac.jp/TechReports/public_html/07-010E.pdf#page=4) uses indices of unary primitive recursive functions. His set PPR contains the indices of functions that are strictly positive on every input.

To check the diagonal step, encode a partial recursive computation by two primitive recursive functions. The first looks for a zero on a coded input and witness. The second postprocesses the least successful witness. For program $x$ on its own input, fix $x$ in the first function. Form the primitive recursive index for the resulting unary witness test. This index is in PPR exactly if the self-computation never halts. The transformation of indices is effective by composition and pairing. If PPR were recursively enumerable, a partial program could return one precisely on those $x$ whose self-computation diverges. Applying it to its own index gives a contradiction.

Tatsuta uses [representability of recursive functions](https://plato.stanford.edu/entries/lambda-calculus/recursive-functions.html) to express the total evaluator for primitive recursive indices by a lambda term. For an index $e$, his fixed point builds a unary chain. At stage $k$, a positive numerical result selects a constant function returning the expected node. A zero selects a divergent self-application. Thus an everywhere-positive index gives the infinite unary permutation. A least zero gives a bottom at a finite depth. Constructing the term from the index only inserts its numeral into fixed syntax. This verifies the reduction in Theorem 3.6. Finite proof enumeration then gives Theorem 3.7.

## The Lean proof by self-quotation

The formal proof establishes the same two conclusions by a different route. It replaces the index enumeration with one explicit term that can compute the syntax of its own application. The first bad node returns a wrong variable. This avoids a second divergence argument.

### 1. Quote an application

Write $[t]$ for the closed code of $t$. [Quote.lean](HP/Quote.lean) represents a leaf by $L=\lambda l n.l$ and a node by

$$
N=\lambda a b l n.n\,(a\,l\,n)\,(b\,l\,n).
$$

Encode a variable, abstraction or application with a distinct tag and its data. A variable index uses a unary tree. In particular the code of an application can be built from the two child codes by a fixed term $C$. This construction is syntax-directed and injective.

A fold on a tree code can quote the code itself. Its leaf result is $[L]$. Its branch function takes quoted child codes $a,b$ to $C\,(C\,[N]\,a)\,b$. Induction on the input tree proves the required reductions. Hence a fixed closed term $Q$ satisfies

$$
Q\,[t]\ \longrightarrow_\beta^*\ [\,t\,[t]\,].
$$

This is **diag_spec**. It receives syntax as input. There is no operation inspecting an unknown running term.

### 2. Turn a verifier into a unary chain

Let $v$ be any closed candidate verifier, $x$ a closed input code, $S$ Church successor, and $K=\lambda z y.y$. Define

$$
F=\lambda r e k.(v\,e\,k)\, K\,(\lambda z y.z\,(r\,r\,e\,(S\,k)\,y)),
$$

$$
H(x,k)=\lambda z.F\,F\,x\,\overline{k}\,z.
$$

[Stream.lean](HP/Stream.lean) checks each beta step, including the shifts under binders.

- If the test succeeds, $H(x,k)$ reduces to $\lambda z y.y$. Its first head is wrong.
- If the test fails, it reduces to $\lambda z y.z(F\,F\,x\,\overline{k+1}\,y)$. The sole child continues from the next certificate.

A test at depth $d$ therefore succeeds exactly if no certificate in $[k,k+d)$ succeeds. The proof is induction on $d$. Every stage has a first lambda, which supplies the base case. The finite-depth typing theorem and subject reduction and expansion transfer the tests along full beta reductions. Those lemmas are independent of this argument. [Counter.lean](HP/Counter.lean) proves the interval statement **Stream.prefix_iff** and its consequence

$$
H(x,0)\in HP\quad\Longleftrightarrow\quad
\neg\exists k.\ v\,x\,\overline{k}\longrightarrow_\beta^*\mathrm{true}.
$$

### 3. Make the input its own code

Form $D=\lambda u.H(Q\,u,0)$, with the parameter shifted correctly under the binder for $z$. Take $W=D\,[D]$. It is closed and reduces to $H([W],0)$ by the quotation lemma. If $v$ recognizes hereditary permutations, then

$$
W\in HP\quad\Longleftrightarrow\quad v\text{ accepts }[W]
\quad\Longleftrightarrow\quad W\notin HP.
$$

In particular checking only closed inputs cannot save the verifier. **diagonal_closed**, **diagonal_steps**, **diagonal_spec**, **not_re** and **tlca_not_re** in [Negative.lean](HP/Negative.lean) prove this argument. The two negative theorems have no premises.

## From inference rules to a finite-witness verifier

[Rules.lean](HP/Rules.lean) allows any finite ordered list of premises per instance, including none. Judgment codes and witnesses are finite binary trees. An instance with conclusion $j$ and premise list $s$ is available if a witness $w$ passes the local program on $(j,s,w)$. For an enumerated rule set the witness can include the stage when the instance appeared and any required language-membership evidence. A separate witness allows the target program to recognize a conclusion of the requested shape for the input. A fixed type and an arbitrary context fit this model. A further enumerable side condition can be included in the target check.

Derivability is inductive. The local programs receive no oracle for derivability. Lean builds a search program from them.

1. Encode a proof as a pair of a labeled conclusion with its witness and a list of premise proofs. Read a forest as an empty leaf or a pair of a proof and a forest.
2. Compute both readings of every candidate tree, retaining its raw data, child data, conclusion, premise list and two validity flags. The proof flag checks one witnessed rule and the forest flag of the children. The forest flag checks each proof. **extract** and **certificate** prove soundness and completeness of this coding. Even an irregular code can only pass by producing a derivable judgment.
3. [Pair.lean](HP/Pair.lean) and **Rules.combine** compile these operations into one lambda term for combining two summaries. **Rules.observe** checks a final pair consisting of a proof and a target witness. It verifies the proof and checks its conclusion against the subject.
4. [Search.lean](HP/Search.lean) represents each finite layer by a program answering existential queries over its elements. Start with the leaf. At the next layer test the leaf and all pairs of elements of the previous layer. A Church numeral iterates the construction. Every finite derivation has a height, so some layer contains its certificate. Each layer is finite, however expensive to search.

Consequently **Rules.enumerable** constructs a verifier from local programs.

### Removing the local-program assumption

[Turing.Presentation](HP/Turing.lean) takes three finite tables. The first recognizes legal judgments. The second recognizes a conclusion paired with the list of premises of an instantiated rule. The third recognizes a subject code paired with a target judgment. Inference requires both the first and second machines to halt and all premises to be provable. A declaration, term and type can be encoded in one judgment. Equality to a fixed type, an existential context and any further enumerable shape restriction fit this formulation.

If the two local machines halt after $m$ and $n$ steps, the larger bound works for both. Conversely any common successful bound gives both halting witnesses. Each bound is represented by a finite tree whose right branch has the chosen length. A second tree supplies the bound for the target machine. **allowed_iff**, **derivation_iff** and **typable_iff** prove that this translation neither loses nor adds judgments or terms. **effective** uses the actual simulations to build the local programs. None of these steps assumes an algorithm for finding a proof.

**Presentation.obstruction** excludes the characterization for every such presentation. **Presentation.fixed_type** also states the result for a fixed type with an arbitrary context. Applying it to a separate calculus requires a coding of its target relation by this presentation. The theorem quantifies over presentations directly. [The direct recognizer theorem](HP/Turing.lean) is **no_recognizer**. It takes any finite machine table and needs no assumption about proof systems.

There is no contradiction with Tatsuta's positive theorem. That theorem requires a derivation at **every** depth. One successful finite proof only establishes its own depth.
