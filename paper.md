# The possible orders of finite weak central groupoids

**Math Hackathon · Problem 02 · Lean-checked order theorem**

**Theorem.** The possible orders of a nonempty finite weak central groupoid are exactly the positive squares and twice the positive squares. In other words, if a nonempty finite set M with a binary operation satisfies

```math
x=(y\star x)\star\bigl(x\star(z\star y)\bigr)\qquad(x,y,z\in M).\tag{E1485}
```

then |M| = m² or |M| = 2m² for some positive integer m. Every such order occurs. No commutativity, cancellation or identity element is assumed.

**Idea.** Count the repetitions of each output in a row. They give a single integer for each vertex. If some path through that vertex uses the wrong midpoint, we can find another vertex where the integer is exactly twice as large. All vertices where this process stops have the same integer. A single edge from a stopping vertex then gives the formula for the order.

Sections 1–3 contain the proof. [E1485.lean](E1485.lean) verifies both directions of the order theorem and the complete list of fiber sizes using Lean 4.15.0 and its standard library. Section 4 gives independent computational checks. The full-row classification in the appendix is a separate mathematical argument and has not been formalized.

**Prior work.** Alex Meiburg proved this theorem first, with a [Lean proof](https://github.com/Timeroot/equational_theories/blob/ae4e42129aa5f8a7d8dec220d81b26fe478e803e/equational_theories/Spectrum/WeakCentralSpectrum.lean) and a [written proof](https://github.com/Timeroot/equational_theories/blob/ae4e42129aa5f8a7d8dec220d81b26fe478e803e/docs/1485_finite_spectrum_theorem.md) in a [commit dated 21 September 2026 (UTC)](https://github.com/Timeroot/equational_theories/commit/ae4e42129aa5f8a7d8dec220d81b26fe478e803e). Both proofs count repeated outputs and show that these counts double. This paper gives a later proof, checked in Lean using only its standard library.

## 1. Uniformity of the fibers

Following the project’s graph construction, draw a → b when b = a ⋆ t for some t. Equivalently, a = s ⋆ b for some s. Write I(b) for the predecessors of b and O(b) for its successors. Every pair has the path a → a ⋆ c → c. Paths here may repeat vertices. The identity becomes

```math
a\to b\quad\Longrightarrow\quad (b\star x)\star(x\star a)=x\quad\text{for every }x.\tag{1}
```

To check the equivalence, E1485 expresses every element as a product. If b = a ⋆ (p ⋆ q), then a = (q ⋆ a) ⋆ b. This proves the forward implication. Hence for w = y ⋆ z we have y = s ⋆ w, and E1485 gives x = (w ⋆ x) ⋆ (x ⋆ y). This is the dual identity. Applying it to a = (p ⋆ q) ⋆ b gives b = a ⋆ (b ⋆ p), proving the reverse implication. Formula (1) now follows from a = s ⋆ b.

For each b, form a bipartite graph H(b) with separate copies of I(b) and O(b). Join a on the left to c on the right exactly when a ⋆ c = b. Neither side has isolated vertices.

**Fiber lemma.** Across any edge a — c of H(b), the following sets have the same size.

```math
C(b,c)=\{y:b\star y=c\},\qquad D(a,b)=\{w:w\star b=a\}.
```

The inverse maps are y ↦ y ⋆ a and w ↦ c ⋆ w. Indeed, b ⋆ y = c gives c → y, so (y ⋆ a) ⋆ b = a by (1), and a → b gives c ⋆ (y ⋆ a) = y. Conversely, w ⋆ b = a gives w → a, so b ⋆ (c ⋆ w) = c, and b → c gives (c ⋆ w) ⋆ a = w.

**Connectivity.** In fact any two right vertices of H(b) share a left neighbor. Write them as c and d. Choose t and z with t ⋆ c = b and b ⋆ z = d. Set p = z ⋆ t. Then z → p → t. Applying (1) to p → t at c gives

```math
b\star(c\star p)=(t\star c)\star(c\star p)=c.
```

Now both z and c ⋆ p point to p. Applying (1) at b to these two arrows gives

```math
(p\star b)\star d=b=(p\star b)\star c.
```

So p ⋆ b is the required common neighbor. Since no vertex is isolated, H(b) is connected. The bijections along its edges prove uniformity for the two translations at b. This argument does not use finiteness.

From here on write N = |M|. At b every symbol occurring in its row or column appears the same number of times within that row or column. Write q(b) for this common repetition count. Partitioning the inputs shows that the row and column have the same number d(b) of distinct outputs. For every arrow a → b we have

```math
|C(a,b)|=q(a),\quad |D(a,b)|=q(b),\quad
|I(b)|=|O(b)|=d(b)=N/q(b).
```

**Example.** In the two-element NAND table, row 0 is constant and row 1 contains both symbols. Thus q(0) = 2 and q(1) = 1. The fiber lemma compares both translations at the same element.

## 2. An exact doubling step

Call a path a → b → c good when a ⋆ c = b, and bad otherwise. The path through a ⋆ c is always good. For every path put t = a ⋆ c. We will compare two sets of inputs for the same column.

```math
X=D(a,b),\qquad Y=\{d\star a:\ d\in C(b,c)\},\qquad
D(a,t)=\{e:e\star t=a\}.
```

**Claim 1.** Both X and Y have size q(b). Both lie in D(a,t). If the path is bad, the two sets are disjoint, so q(t) ≥ 2q(b).

First, if e ⋆ b = a then b → c gives (c ⋆ e) ⋆ a = e by (1). As c → c ⋆ e, applying (1) at a gives e ⋆ (a ⋆ c) = a. Thus X lies in D(a,t).

Next take d with b ⋆ d = c. The arrow a → b gives c ⋆ (d ⋆ a) = d, so d ↦ d ⋆ a is injective on C(b,c). Also c → d gives (d ⋆ a) ⋆ t = a. This puts Y inside D(a,t) and proves the two sizes.

Finally, if e = d ⋆ a is in both sets, then d → e. Applying (1) at b gives (e ⋆ b) ⋆ (b ⋆ d) = b, or a ⋆ c = b. This is impossible for a bad path. The claim follows.

**Claim 2.** If any bad path passes through b as midpoint, there exists a vertex t with q(t) = 2q(b).

For a predecessor u of b, the set C(u,b) = {v : u ⋆ v = b} lies in O(b). Thus q(u) ≤ d(b), with equality exactly when every path u → b → v is good. A bad path guarantees at least one predecessor with strict inequality.

Choose a predecessor a of b with the largest q(a) strictly below d(b). Choose c in O(b) outside C(a,b), and put t = a ⋆ c. We prove that X and Y from Claim 1 exhaust D(a,t).

Let e belong to D(a,t) outside X. Then e ⋆ t = a, so e → a. Put r = e ⋆ b. Since r ≠ a, the path e → a → b is bad. Claim 1 applied to that path gives

```math
q(r)\ge 2q(a)>q(a),\qquad r\to b.
```

By the extremal choice of a, we must have q(r) = d(b). Thus every path r → b → v is good, in particular r ⋆ c = b. Put d = c ⋆ e. Applying (1) to e → r at c and to t → c at e gives

```math
b\star d=(r\star c)\star(c\star e)=c,\qquad
d\star a=(c\star e)\star(e\star t)=e.
```

So d belongs to C(b,c) and e belongs to Y. We have proved the disjoint union D(a,t) = X ⊔ Y, hence q(t) = 2q(b). The maximization is what turns the inequality into an equality.

## 3. The order follows

Call b terminal if every path with midpoint b is good. Any vertex with maximal q is terminal by Claim 1. Claim 2 shows that starting from any b we can repeatedly double q until we reach a terminal vertex. Finiteness guarantees termination.

If b is terminal and u → b, then C(u,b) = O(b), so q(u) = d(b). Similarly, if b → v, then D(b,v) = I(b), so q(v) = d(b). Now take any two terminal vertices b and b′. The vertex w = b ⋆ b′ is a successor of the first and a predecessor of the second. Thus d(b) = q(w) = d(b′). All terminal vertices have the same q, necessarily the maximum Q.

Fix one terminal vertex b and any successor w. Write m = q(w) = d(b) = N/Q. Starting at w, the doubling process gives Q = 2ʲm for some integer j ≥ 0. Consequently

```math
N=mQ=2^j m^2=
\begin{cases}
(2^{j/2}m)^2,&j\ \text{even},\\
2(2^{(j-1)/2}m)^2,&j\ \text{odd}.
\end{cases}
```

**Realizing both families.** Take an alphabet with m letters. On ordered pairs of letters define (i,j) ⋆ (k,ℓ) = (j,k). Then (y ⋆ x) ⋆ (x ⋆ w) = x for all x,y,w, so E1485 holds. This gives order m². The two-element NAND operation u ⋆ v = 1 − uv satisfies E1485 by direct substitution. Taking its coordinatewise product with the pair construction gives order 2m². This completes the proof.

**Stronger conclusion.** The fiber sizes are exactly m, 2m, …, 2ʲm. Each is Q divided by a power of two by Claim 2. The chain starting at m visits every listed value. To rule out smaller values, it suffices to show that every d(b) is itself a fiber size.

For a fixed b, choose an incoming a maximizing q(a) without restriction. If C(a,b) omits c in O(b), write c = b ⋆ z and put p = z ⋆ a. The common-neighbor argument of Section 1 applied to every element of C(a,b) shows C(a,b) ∪ {c} ⊆ C(p ⋆ b,b), contradicting maximality. Thus d(b) is also a fiber size, d(b) ≤ Q and q(b) ≥ m.

## 4. Formal verification and computational checks

**Formal statements.** In [E1485.lean](E1485.lean), `order_fin` takes an arbitrary operation on Fin n satisfying E1485 and a proof of n > 0. It concludes that n is a positive square or twice a positive square. The theorem `order_iff` also constructs the two families, using an explicit enumeration of a finite carrier without repeats. The stronger fiber statement is `Model.spectrum`.

The formal proof of `Model.claim2` maximizes q(a) among predecessors with a bad continuation, equivalent to q(a) < d(b) in Section 2. Lean checks the exhaustive disjoint union, termination, terminal values and final arithmetic. Each declaration in [axioms.txt](axioms.txt) depends only on `propext`, `Classical.choice` and `Quot.sound`. Run `lean -DwarningAsError=true E1485.lean` from this directory. No program output is used as a proof premise.

### Finite tests

These checks supplement the proof. They include an exhaustive search of all labeled multiplication tables through order four. The search prunes a partial table only when an entire instance of E1485 is already evaluated and false. The numbers of models at orders 1, 2, 3 and 4 were 1, 2, 0 and 24, respectively.

The larger examples test each step of the counting argument. The third column counts all bad paths. The fourth counts those selected by the maximality condition in Claim 2. The last counts paths where the inequality in Claim 1 is strict. Every selected path attained equality.

| Model | Order | Bad paths | Selected | More than double |
|---|---:|---:|---:|---:|
| Ordered pairs on three letters | 9 | 0 | 0 | 0 |
| Four-bit NAND | 16 | 369 | 108 | 113 |
| Cyclic five-bit twist | 32 | 2,101 | 405 | 821 |
| Pairs on three letters × two-bit NAND | 36 | 729 | 486 | 81 |
| Pairs on two letters × five-bit twist | 128 | 33,616 | 6,480 | 13,136 |
| Modified graph, one label bit | 8 | 16 | 16 | 0 |
| Modified graph, two label bits | 16 | 144 | 96 | 16 |
| Modified graph, three label bits | 32 | 976 | 432 | 208 |
| Modified graph, four label bits | 64 | 5,904 | 1,728 | 1,808 |

### Four examples outside the benchmark product families

The last four rows use a modification of the directed graph on a Boolean cube with two auxiliary bits. A vertex is (U,i,j), where U is a subset of a k-element set S and i,j are bits. Put an arrow from (U,i,j) to (V,s,t) exactly when U ∪ V = S and

```math
s = \begin{cases} j\oplus(i\land t),&U=V=S,\\ j,&\text{otherwise}.\end{cases}
```

Here ⊕ denotes exclusive OR. For endpoints with labels U and W choose the intermediate label V = S ∖ (U ∩ W). There is exactly one intermediate pair of bits making both arrows hold. In fact, the two transitions cannot both use the altered rule, since U = V = W = S is impossible for k ≥ 1. If the first transition is ordinary it fixes the first intermediate bit, and the second transition then fixes the second bit. If the first transition is altered, the second is ordinary and one solves for the bits in the opposite order.

Define the product to be that unique intermediate vertex. It satisfies E1485. Indeed, put p = y ⋆ x and q = x ⋆ (z ⋆ y). Then p → x → q. The label of x is the prescribed midpoint label for p and q since the labels satisfy the NAND identity. Uniqueness of the auxiliary bits gives p ⋆ q = x.

Every declared arrow occurs in the product graph. For an arrow from a vertex with label U to one with label V, extend it by an arrow to a vertex with label S ∖ V. Such an extension always exists by the bit rule. The intermediate label is precisely V since S ∖ V ⊆ U, so this arrow begins a distinguished path.

**Why these examples differ.** The vertices with the most distinct outputs have U = S since the outdegree at U is $2 \cdot 2^{|U|}$. Inside this four-vertex subgraph, the number of two-step paths from (S,1,j) to (S,s,1) is two when s = j and zero otherwise. There are also pairs with one path. In a direct product of ordered-pair models, NAND cubes and their five-cycle twists, the subgraph on maximum-output vertices always has exactly one two-step path for every ordered pair. The Boolean factors each have a unique full row with a loop, and the ordered-pair factors have the unique-path property. This is an isomorphism invariant, so none of the four examples is a product of those families.

The four examples together have 2,272 paths selected by Claim 2. Each gives exact doubling. In the 64-element example, 1,808 other bad paths give a strict inequality. These counts are finite checks and are independent of the formal proof.

### Sources and scope

[Equational Theories Project paper, p. 8](https://teorth.github.io/equational_theories/paper.pdf#page=8) gives the order question. The project’s [blueprint, Chapter 12](https://teorth.github.io/equational_theories/blueprint/weak-central-groupoids-chapter.html) gives the graph language, dual identity and five-cycle twists.

[Bruno Le Floch, 5 November 2024, 07:15](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/1485.html#:~:text=Here%20is%20another%20conjecture) states the equal-fiber conjecture addressed by Section 1.

The order theorem is due to Alex Meiburg, whose [Lean proof](https://github.com/Timeroot/equational_theories/blob/ae4e42129aa5f8a7d8dec220d81b26fe478e803e/equational_theories/Spectrum/WeakCentralSpectrum.lean) and [written proof](https://github.com/Timeroot/equational_theories/blob/ae4e42129aa5f8a7d8dec220d81b26fe478e803e/docs/1485_finite_spectrum_theorem.md) predate this paper. Meiburg's [`degree_support` theorem](https://github.com/Timeroot/equational_theories/blob/ae4e42129aa5f8a7d8dec220d81b26fe478e803e/equational_theories/Spectrum/WeakCentral/Halving.lean) also shows that the numbers of distinct outputs in a row are successive doublings of their minimum, which overlaps with the fiber sizes found here. An earlier version of this paper did not cite this work. I claim no priority for the order theorem.

### Symbolic verification of the identities

All 18 equality checks in nine groups passed. The variables stand for arbitrary elements. Each group lists hypotheses, substitutions into E1485 and the equalities to check. The checker merges equal terms and propagates equality through the binary operation. It uses no multiplication tables. Every run also recomputes each group from scratch without the E1485 instances. None of the 18 goals followed in this negative control.

The last group assumes r ⋆ c = b, the result of the maximality argument. The program checks the equations that follow from that fact. The separate Lean proof verifies this assumption and the remaining counting argument.

The checker is in [symbolic.js](symbolic.js). Its expected output is in [symbolic.txt](symbolic.txt).

### Finite examples and exhaustive enumeration

The enumeration and examples are in [finite.js](finite.js). The expected output is in [finite.txt](finite.txt). Run `./reproduce.sh` for the formal and computational checks. [README.md](README.md) gives direct commands for each expected output.

## Appendix. Classifying the tables with a full row

Suppose a row or column contains every symbol. The elements can then be identified with all subsets of a finite set S, with multiplication of the following form for some permutation σ of S.

```math
U\star V=S\setminus\bigl(\sigma^{-1}(U)\cap\sigma(V)\bigr),\qquad \sigma^5=\mathrm{id}.
```

Conversely, every such operation has a full row and a full column and satisfies E1485. In particular N = 2ᵏ for k = |S|, which is a square for even k and twice a square for odd k. A constant row or column also suffices. The first possible noncommutative example under this hypothesis has 32 elements.

[Boolean algebra axioms, Chapter 7, p. 179](https://www.cs.cmu.edu/~cdm/resources/main-fund.pdf#page=191) records Wolfram’s two Boolean axioms. With commutativity, the other axiom there is E1485. This gives the classical commutative case independently. The project’s five-cycle twist gives the examples. Alex Meiburg's [notes of 20 September 2026](https://github.com/Timeroot/equational_theories/blob/430bef6ef2032256bddafd86066c8e4203e021ab/docs/1485_spectrum_research.md#4-classification-of-the-constant-rowcolumn-case) already classify the closely related case of a constant row or column by a different argument. The argument below addresses the converse under the full-row hypothesis.

### A. A single full row gives a partial order

Assume O(e) = M. Define f(x) = e ⋆ x and g(x) = x ⋆ e. The map f is a permutation. By Section 1 so is g. If the column at e is full, Section 1 gives the same number of distinct outputs in its row, so the row is full as well. More generally, the opposite operation x ∘ y = y ⋆ x satisfies E1485 because its identity expands to x = ((y ⋆ z) ⋆ x) ⋆ (x ⋆ y), the dual law proved in Section 1. If O(a) consists only of e, then a → e → y for every y via the distinguished path, so O(e) = M. The dual argument covers constant columns.

Since every vertex points to and from e, formula (1) gives

```math
f(x)\star v=x\ \Longleftrightarrow\ x\to v,\qquad
u\star g(x)=x\ \Longleftrightarrow\ u\to x.\tag{2}
```

For the forward directions use the definition of an edge. For the reverse directions write v = x ⋆ y or u = y ⋆ x and use y → e or e → y. Taking v = e and u = e shows g = f⁻¹.

**Reversal.** If a → b, then I(f(b)) ⊆ I(a). In fact, given d → f(b), apply (1) at e to get b ⋆ f(d) = e. Applying (1) to a → b at f(d) gives f(d) = e ⋆ (f(d) ⋆ a). Cancelling f gives d = f(d) ⋆ a, hence d → a.

In particular a → b implies f²(b) → a. Applying this twice shows that f² preserves edges. It is a permutation of a finite set, so its inverse preserves edges too. Consequently u → g(v) is equivalent to f(v) → u. The reverse direction follows by applying reversal and then f⁻².

Define u ≥ v by I(u) ⊇ I(v). Since f(v) → v, the inclusion implies f(v) → u. Conversely u → g(v) implies I(v) ⊆ I(u) by the reversal argument with b = g(v). We have obtained

```math
u\ge v\ \Longleftrightarrow\ u\to g(v)\ \Longleftrightarrow\ f(v)\to u
\ \Longleftrightarrow\ f(v)\ge f(u).\tag{3}
```

Define J(u,v) = f(u) ⋆ g(v). The path through this product and (3) make J(u,v) an upper bound for both arguments. By (2), J(u,v) = u exactly when u ≥ v, and J(u,v) = v exactly when v ≥ u. This proves antisymmetry. We now have a partial order with top e, order-reversing bijection f and bottom f(e).

### B. Why the upper bound must be the join

Write ↓u for the elements at most u and ↑u for those at least u. The image of v ↦ J(u,v) is exactly ↑u. Its nonempty fibers have equal size by Section 1 at f(u), since g permutes the inputs. The fiber over u is ↓u. Hence

```math
|\downarrow u|\,|\uparrow u|=N,\qquad
\#\{(u,v):J(u,v)=x\}=\sum_{u\le x}|\downarrow u|.\tag{4}
```

The sum counts pairs r ≤ u ≤ x. The next step constructs that many representations of x explicitly. It will force J to be the least upper bound.

Let c = f⁵ and define two lower bounds

```math
A_x(y)=g\bigl(J(f(y),f(x))\bigr),\qquad
B_x(z)=f\bigl(J(g(x),g(z))\bigr).
```

Then Aₓ(y) ≤ x,y and Bₓ(z) ≤ x,z. Also Aₓ(y) = y when y ≤ x. Since a ⋆ b = J(g(a),f(b)), substituting a = g²(z) and b = f²(y) into (1) and using (3) yields

```math
z\ge c(y)\quad\Longrightarrow\quad J(A_x(y),B_x(z))=x.\tag{5}
```

**A bijective rectangle.** Taking z = c(y) in (5) shows that J maps ↓y × ↓c(y) onto M. The rectangle has size N by (4), because c reverses order. Thus the restriction is bijective for every y.

Fix x and put T(r) = Bₓ(c(r)) for r ≤ x. By (5), J(r,T(r)) = x. This makes T a permutation of ↓x. Indeed, if v = T(r), then v ≤ c(r), so r ≤ c⁻¹(v). The rectangle ↓c⁻¹(v) × ↓v contains (r,v) and has a unique representation of x. This proves injectivity, and finiteness gives surjectivity.

For r ≤ u ≤ x we have c(r) ≥ c(u). Equation (5) gives J(u,T(r)) = x. These pairs are distinct because T is a permutation. By (4) they exhaust the representations. Therefore

```math
u,r\le x\quad\Longrightarrow\quad
\bigl(J(u,T(r))=x\ \Longleftrightarrow\ r\le u\bigr).\tag{6}
```

If r ≤ x,y, use (5) with z = c(r) to get J(Aₓ(y),T(r)) = x. Equation (6) forces r ≤ Aₓ(y). This proves Aₓ(y) = x ∧ y. Applying f to this equality gives J(f(y),f(x)) = f(x ∧ y). Because f is an order-reversing bijection, J is the join. It follows that Bₓ(z) = x ∧ z as well.

### C. Recovering the bits

Now (5) at z = c(y) gives a splitting identity in this finite lattice. With 0 denoting the bottom, we have

```math
x=(x\wedge y)\vee(x\wedge c(y)),\qquad y\wedge c(y)=0.
```

For the second equality, any common lower bound t of y and c(y) gives two pairs (t,0) and (0,t) in the bijective rectangle with the same join. Thus t = 0.

An atom is a minimal nonzero element. By the splitting identity, each atom lies below exactly one of y and c(y). Every x is the join of the atoms below it. Otherwise, letting w be their join, the split at w gives a nonzero x ∧ c(w). An atom below this element would be below x and disjoint from w, a contradiction.

Map each element to its set of atoms. This is an order embedding that sends meets to intersections and c to complementation. Its image contains the empty set and all singletons, and closure under intersections and complements gives every subset of the finite atom set S.

Write C for complementation. The order automorphism σ = Cf comes from a permutation of S, so it commutes with C. We have f = Cσ and f⁵ = C, hence σ⁵ = id. Substitution into a ⋆ b = J(g(a),f(b)) proves the stated formula.

Conversely the row and column at S are permutations. Direct substitution in the proposed product gives

```math
(Y\star X)\star\bigl(X\star(Z\star Y)\bigr)
=(\sigma^{-2}Y\cap X)\cup\bigl(X\cap C(\sigma Z\cap\sigma^3Y)\bigr)=X,
```

since σ³ = σ⁻². Commutativity would give f = g and σ² = id, hence σ = id. The shortest nontrivial cycle allowed by σ⁵ = id has length five. On five bits a five-cycle gives a noncommutative example. This completes the proof.
