# Exact Selector Counting on the Odd Flat Carrier: Refutation of the Linear Routing Law and the Count 103,275

**Won Chul Yang** — Independent Researcher, Seoul, Republic of Korea — wcy0969@gmail.com

*Public edition v1.0 (2026). Part of the author's dual-rail carrier series
(see the companion releases in §10). The structural results are proved in
full; the finitely many closure facts they consume are certified by
replayable computations shipped with this paper, and the interpolation
lemma and final arithmetic are additionally machine-verified in
dependency-minimal Lean 4 (core only; no mathlib; no `native_decide`; no
`sorry`; kernel axiom profile at most `[propext, Quot.sound]`).*

**Abstract.** On the odd flat carrier — the height-two lattice whose atoms
are k rail-swap pairs together with one swap-fixed atom e — consider the
clone G = Clo{∧, ∨, P} and, over the projection base x₁, the selector data
that a ternary G-term induces on inputs containing the fixed atom. We
prove two results. First, the linear routing law, which predicts 2n + 1
fixed-point extension behaviors at every arity n, is false for n ≥ 3: an
explicit term Q₂ = (x₁ ∧ (x₂ ∨ Px₂)) ∨ (x₂ ∧ Px₂) routes conditionally on
a coordinate rather than globally. Second, for k ≥ 3 the exact ternary
selector count is

C(3, k≥3) = 45³ + 6·45² = **103,275**:

the realizable selector tables are exactly those satisfying three
necessity laws — signed binary-minor compatibility, the constant-e slice
sparsity law #{i : A_i ≠ e} ≤ 1, and the BX-forcing law A_i ≠ e ⟹
B_{i,X} = e — and every such table is realized, by a Baker–Pixley-style
near-unanimity interpolation over certified pair witnesses. The necessity
laws rest on three finite closure computations and the sufficiency on a
finite family of projection saturations; all are shipped as replayable
certificates and have been reproduced independently for this edition. The
count is stated for k ≥ 3 and claims nothing at k = 2; the general-arity
extension-count problem and the product formula for the full restriction
count are stated as open.

**Keywords:** clone theory; flat lattices; near-unanimity terms;
Baker–Pixley interpolation; certified computation; Lean 4.

**MSC 2020:** 08A40, 06B25, 08A70, 68V15.

---

## 1 Introduction

The author's dual-rail carrier series [7, 8, 9] studies clones of the form
G = Clo{∧, ∨, P} on small flat lattices, where P is an atom involution.
On the four-state dual-rail carrier the resolved atoms form a single
P-orbit, and the restriction theory is completely understood: the outer
fragment is exactly the self-dual clone of the resolved face [9]. The
present paper concerns the next carrier in the family, the **odd flat
carrier**, whose resolved atoms consist of k swap pairs *plus one
P-fixed atom e* — the minimal setting in which "resolution to a fixed
point" becomes expressible inside the clone.

The question is extension counting: over a fixed behavior on the
fixed-point-free inputs (the *base*), how many distinct behaviors can a
G-term exhibit on the inputs that contain e? A natural conjecture — the
**linear routing law** — predicts that a term's fixed-point behavior is
governed by a single global routing target: one of the n coordinates,
forward or backward, or the fixed point itself, for 2n + 1 behaviors in
total. The law is correct at n = 2 (a certified closure computation gives
exactly 5 = 2·2 + 1 behaviors) and its lower bound is correct at every
arity. We show it is **false** from n = 3 on, by the explicit term

Q₂ = (x₁ ∧ (x₂ ∨ Px₂)) ∨ (x₂ ∧ Px₂),

which behaves as x₁ on fixed-point-free inputs but routes *conditionally
on coordinate 2* — to e when x₂ = e, to x₁ otherwise — a behavior no
global target produces (Theorem 4.1).

The refutation opens the exact-counting problem at n = 3, and the second
result closes it for every k ≥ 3:

> **Theorem 6.3.** For k ≥ 3, the ternary selector count over the base x₁
> is C(3, k≥3) = 45³ + 6·45² = 103,275.

The proof has the shape of a certified-computation argument in the
tradition of computer-assisted combinatorics, with a clean structural
core:

- **Necessity** (§5). Every realizable selector table satisfies three
  laws, each obtained by specializing the term along a finite family of
  substitutions and consulting a finite closure computation: (i) *signed
  binary minors* — every signed diagonal identification of a ternary term
  is a binary term, so its induced binary table must be one of the five
  certified binary patterns; (ii) the *constant-e slice law* — holding one
  coordinate at e produces a binary term of the expanded clone
  Clo{∧, ∨, P, e}, whose certified quotient closure forces
  #{i : A_i ≠ e} ≤ 1; (iii) the *BX-forcing law* A_i ≠ e ⟹ B_{i,X} = e,
  from a certified ternary closure probe. The laws successively cut the
  a-priori envelope 2,460,375 → 166,375 → 151,875 → 103,275, and each cut
  is strict, witnessed explicitly.
- **Sufficiency** (§6). Every table satisfying the three laws is realized
  by a G-term. The engine is the Baker–Pixley principle [1]: the carrier
  lattice has near-unanimity terms of every arity m ≥ 3 (the lattice
  terms NU_m = ⋁_r ⋀_{s≠r} y_s, which use only ∧ and ∨), so the set of
  realizable tables — closed under pointwise NU_m — contains every table
  all of whose *pair* projections are realized. The 66 pair witnesses are
  supplied by a certified family of projection saturations. The
  interpolation then climbs a DAG of 4,017 near-unanimity nodes to the
  full 12-cell table.

The certificates (finite closure outputs, the C++ saturation replay, and
the arithmetic/witness scripts) ship with the paper and were reproduced
independently on a second toolchain for this edition. The interpolation
lemma and the final count are additionally machine-verified in Lean 4
(§9).

**Scope discipline.** Three boundaries are stated up front. The count is
asserted for k ≥ 3, where the third orbit makes the cell alphabet stable;
k = 2 is not claimed. The result is a *selector count* — a size statement
about extension data — and is not identified with any obstruction-
theoretic or cohomological invariant of the carrier series. The
general-arity count, the equal-fiber factorization of the full
restriction count, and the general fixed-point-free product formula are
open; §8 states them precisely.

## 2 The Odd Flat Carrier

**Definition 2.1.** Fix k ≥ 1. The odd flat carrier is the height-two
lattice

M = {⊥} ∪ R ∪ {⊤}, R = R_even ⊔ {e}, R_even = O₁ ⊔ ⋯ ⊔ O_k,

whose atoms are the 2k + 1 elements of R: the k orbit pairs
O_a = {r_a, Pr_a} and the single atom e. Distinct atoms meet at ⊥ and
join at ⊤. The involution P swaps each pair O_a and fixes e, ⊥, ⊤; it is
a lattice automorphism. The clone under study is

G = Clo{∧, ∨, P},

the clone of term operations generated by the lattice operations and P.
An n-ary G-term t is **R-valued** on a set of inputs if its values there
lie in R.

**Lemma 2.2** (automorphism equivariance). *Let Aut(M) be the group of
lattice automorphisms of M commuting with P. Then Aut(M) contains the
wreath group of all permutations of the k orbit pairs combined with
independent within-pair flips (fixing e, ⊥, ⊤), and every G-term commutes
with every element of Aut(M).*

*Proof.* Any permutation of the atoms extends to a lattice automorphism
of a flat lattice (meets and joins of distinct atoms are ⊥ and ⊤
regardless of names). A permutation that maps each pair O_a to some pair
O_b — preserving or swapping the two members — commutes with P, and fixes
e since e is the unique P-fixed atom. This gives the wreath group. Each
generator of G commutes with each φ ∈ Aut(M): the lattice operations
because φ is a lattice automorphism, and P because φ commutes with P by
definition. Commuting with φ is preserved under composition of term
operations, so every G-term commutes with every φ. ∎

## 3 Selector Coordinates at Arity Three

Fix k ≥ 3 and consider ternary G-terms t that are R-valued on R³ and
whose restriction to the fixed-point-free part is the first projection:

t|_{R_even³} = x₁ (the **base**).

The inputs in R³ ∖ R_even³ — those containing e — fall into
Aut(M)-orbits, and by Lemma 2.2 the value of t is constant in a
structured sense along each orbit. The following lemma extracts the
resulting finite data.

**Lemma 3.1** (cell reduction). *Let t be as above, k ≥ 3. Then:*

1. *t(e, e, e) = e.*
2. *(Two-e cells.) For each coordinate i, there is a single symbol
   A_i ∈ {e, +, −} such that for every resolved v ∈ R_even, the value of
   t on the input with v at coordinate i and e elsewhere is e, v, or Pv
   according as A_i = e, +, −.*
3. *(One-e cells.) For each coordinate i, writing the input as e at
   position i and resolved u, v at the two other positions (in position
   order), there are symbols B_{i,S}, B_{i,A} ∈ {e, +, −} and
   B_{i,X} ∈ {e, +ℓ₁, −ℓ₁, +ℓ₂, −ℓ₂} such that:*
   - *if v = u (same-orbit, same sign): t = e, u, or Pu according to
     B_{i,S};*
   - *if v = Pu (same-orbit, opposite sign): t = e, u, or Pu according to
     B_{i,A};*
   - *if u and v lie in distinct orbits: t = e, u, Pu, v, or Pv according
     to B_{i,X}, where ℓ₁, ℓ₂ denote the first and second non-e
     coordinate literal.*

*Proof.* Throughout, t commutes with Aut(M) (Lemma 2.2), and the value of
t on the given inputs lies in R by assumption.

(1) The input (e, e, e) is fixed by all of Aut(M), so t(e, e, e) is an
Aut(M)-fixed element of R; the only such element is e.

(2) Fix i and v, and abbreviate the input as ⟨v @ i⟩. Suppose
t⟨v @ i⟩ = u with u ∉ {e, v, Pv}; then u lies in an orbit O_b disjoint
from the orbit of v. Choose φ ∈ Aut(M) that flips O_b and fixes every
other atom; φ fixes the input, so u = t⟨v @ i⟩ = φ(t⟨v @ i⟩) = Pu ≠ u, a
contradiction. Hence t⟨v @ i⟩ ∈ {e, v, Pv}. For well-definedness across
v: given resolved v, w, choose ψ ∈ Aut(M) with ψ(v) = w (orbit
transitivity with a flip if needed; k ≥ 2 suffices here); then
t⟨w @ i⟩ = ψ(t⟨v @ i⟩), so the branch (e / literal / P-literal) is the
same for w as for v.

(3) The same two-step argument applies to each one-e family. For the S-
and A-cells the two resolved entries generate a single orbit O(u), and
any output outside {e, u, Pu} lies in a disjoint orbit, excluded by a
flip fixing the input (k ≥ 2). For the X-cell the entries occupy two
distinct orbits; an output outside {e, u, Pu, v, Pv} lies in a third
orbit, excluded by a flip of that orbit — this is where k ≥ 3 is used.
Uniformity across the choices of orbits and signs follows from
transitivity of the wreath group on ordered pairs of distinct signed
orbits. ∎

**Definition 3.2.** The **selector table** of t is the 12-tuple

θ(t) = (A₁, A₂, A₃; B_{1,S}, B_{1,A}, B_{1,X}, …, B_{3,S}, B_{3,A}, B_{3,X}),

and

R₃^G = { θ(t) : t a ternary G-term, R-valued on R³, t|_{R_even³} = x₁ }.

By Lemma 3.1, two terms over the base x₁ with the same table have the
same restriction to all of R³, so |R₃^G| is exactly the number of
distinct R³-restrictions in the x₁-fiber. We write C(3, k≥3) = |R₃^G|
(the certificates confirm the value is the same for every k ≥ 3; the
alphabet of Lemma 3.1 is k-independent once k ≥ 3).

The a-priori envelope is |{e,+,−}|³ · |{e,+,−}|⁶ · 5³ = 3⁹·5³ =
2,460,375 tables.

## 4 Refutation of the Linear Routing Law

The linear routing law asserts that the fixed-point behavior of a term
over the base x₁ is one of 2n + 1 **global** targets: route every
e-containing input to the literal at a fixed position j (forward or
backward), or route every such input to e. At n = 3 and base x₁ the
seven global targets correspond to constant tables; the law predicts
C(3, k) = 7.

**Theorem 4.1** (refutation). *For every k ≥ 1, the ternary G-term*

Q₂ = (x₁ ∧ (x₂ ∨ Px₂)) ∨ (x₂ ∧ Px₂)

*satisfies Q₂|_{R_even³} = x₁, is R-valued on R³, and routes
conditionally: for every x ∈ R³,*

Q₂(x) = e if x₂ = e, and Q₂(x) = x₁ if x₂ ≠ e.

*In particular Q₂'s table is not any of the seven global targets, and
together with its coordinate-3 twin Q₃ = (x₁ ∧ (x₃ ∨ Px₃)) ∨ (x₃ ∧ Px₃)
one gets C(3, k) ≥ 9 > 7 for every k ≥ 1. For k ≥ 3, C(3, k) > 7
refutes the law.*

*Proof.* Evaluate the two subterms on resolved inputs. If x₂ ∈ R_even,
then x₂ and Px₂ are the two distinct atoms of one orbit, so
x₂ ∨ Px₂ = ⊤ and x₂ ∧ Px₂ = ⊥; hence
Q₂ = (x₁ ∧ ⊤) ∨ ⊥ = x₁. If x₂ = e, then x₂ ∨ Px₂ = e ∨ e = e and
x₂ ∧ Px₂ = e, so Q₂ = (x₁ ∧ e) ∨ e; for x₁ ≠ e the meet of the two
distinct atoms x₁, e is ⊥, giving Q₂ = ⊥ ∨ e = e, and for x₁ = e it is
e ∨ e = e. So Q₂ = e whenever x₂ = e, and Q₂ = x₁ otherwise. In
particular Q₂ is R-valued on R³ and restricts to x₁ on R_even³.

Its behavior is not a global target: on the input (a, b, e) with
a, b ∈ R_even it returns a (so it is not the global e-route and not a
position-2 or position-3 route), while on (a, e, b) it returns e (so it
is not the global x₁-route, nor a position-1 backward route, nor any
position route with either sign — all of which return a resolved value
here). The twin Q₃ behaves symmetrically in coordinate 3 and differs from
Q₂ on (a, e, b) versus (a, b, e). Hence the x₁-fiber contains the seven
global targets, Q₂, and Q₃ — nine distinct restrictions. ∎

In selector coordinates (k ≥ 3), Q₂'s table reads off directly from
Q₂ = e on {x₂ = e} and Q₂ = x₁ elsewhere. Every cell whose
representative input has e in position 2 maps to e; the cells with e in
position 1 output x₁ = e as well; and the cells with e in position 3
output the literal at position 1. Hence the table is

A₁ = A₂ = A₃ = e; B_{1,·} = B_{2,·} = e;
B_{3,S} = B_{3,A} = +, B_{3,X} = +ℓ₁

— non-e exactly on the coordinate-3 block. No global target produces a
mixed table: the e-route has every entry e, and a position route has
A_j ≠ e. (The table also visibly satisfies the three necessity laws of
§5, as it must.)

## 5 The Three Necessity Laws

The binary case anchors everything. For binary terms over the base x₁
(that is, s|_{R_even²} = x₁, R-valued on R²), the cell reduction
(the evident two-variable analogue of Lemma 3.1) yields a pair
(α, β) ∈ {e, +, −}²: α classifies s(v, e) and β classifies s(e, v).

**Fact 5.1** (certified; binary closure). *The realizable binary pairs
are exactly*

P₂ = {(e,e), (+,e), (−,e), (e,+), (e,−)},

*i.e. C(2, k) = 5 = 2·2 + 1: at most one of the two cells is non-e. This
is the complete closure computation of the binary x₁-fiber, certified in
the shipped package (and consistent with the linear law, which is true
at n = 2).*

**Law 1** (signed binary minors). *For every ternary t over the base x₁
and every signed diagonal identification — substituting x_l := x_j or
x_l := Px_j, or substituting a fresh common variable into two positions
with a sign — the resulting binary term is a binary G-term over a base
projection, so its induced pair lies in P₂ (up to the sign bookkeeping).
Working out the induced pairs for the identifications that hit the A and
B cells yields, for each coordinate i:*

(A_i, B_{i,S}) ∈ P₂ and (A_i, B_{i,A}) ∈ P₂.

*Consequently, for fixed i the triple (A_i, B_{i,S}, B_{i,A}) has 11
admissible values (2 with A_i ≠ e, forcing B_{i,S} = B_{i,A} = e, and
3 · 3 = 9 with A_i = e), and with the 5-valued B_{i,X} unconstrained at
this stage the envelope is (11·5)³ = 166,375.*

*Proof.* A signed identification of a G-term is again a G-term (the
substituted arguments are terms), it is R-valued on R² whenever t is
R-valued on R³, and its fixed-point-free restriction is a signed
projection; composing with P if needed normalizes the base to x₁ without
changing the *set* P₂ (which is stable under the sign flip of either
cell, as flipping replaces a ± entry by ∓ and P₂ contains both). The
identification x_l := x_j sends the two-e input ⟨v @ i⟩ (i ∉ {j, l}) …
more directly: choose the identification so that one binary cell reads
the A_i cell of t and the other reads the B_{i,S} (resp. B_{i,A}) cell —
e.g., for i = 2, the minor s(u, w) = t(w, u, w) has s(v, e) = t(e, v, e)
(the A₂ cell) and s(e, v) = t(v, e, v) (the B_{2,S} cell), while
s′(u, w) = t(w, u, Pw) reads (A₂, B_{2,A}). By Fact 5.1 each induced
pair lies in P₂. The count: if A_i ≠ e (2 signs), both memberships force
the B-entry to e; if A_i = e, both pairs lie in P₂ automatically and the
two B-entries are free (3 each). Total 2 + 9 = 11 per coordinate. ∎

**Law 2** (constant-e slice sparsity). *Substituting e for one
coordinate of t yields a binary term of the expanded clone
G_e = Clo{∧, ∨, P, e}. The complete R-valued quotient closure of the
binary x₁-fiber of G_e is certified to consist of 225 = 45·5 patterns,
whose one-variable completion cells always form a P₂ pair. Applied to
the three slices of t, this yields*

(A_j, A_l) ∈ P₂ for every pair j ≠ l, equivalently #{i : A_i ≠ e} ≤ 1,

*and the envelope shrinks to 5³·(9³ + 6·9²) = 151,875.*

*Proof.* The slice s(u, v) = t(u, v, e) is a G_e-term, R-valued on R²,
with fixed-point-free base x₁. Its completion cells s(v, e) = t(v, e, e)
and s(e, v) = t(e, v, e) read exactly the cells A₁ and A₂ of t, and the
certified closure of the binary G_e-fiber shows those two cells always
form a pair in P₂. The three slices give all three pairs (A_j, A_l).
Membership of all pairs in P₂ says no two A's are simultaneously non-e.
The count: the B_X-entries contribute 5³; the (B_S, B_A)-profile
contributes 9³ when all A_i = e and 9² for the two passive coordinates
when exactly one A_i ≠ e (3 positions × 2 signs, with the active
coordinate's B_S = B_A = e forced by Law 1); total
5³(9³ + 6·9²) = 151,875. ∎

**Law 3** (BX-forcing). *For every realizable table and every
coordinate i:*

A_i ≠ e ⟹ B_{i,X} = e.

*This is a certified ternary closure fact: the shipped probe computes
the relevant ternary quotient closure and shows every realizable table
with A_i ≠ e has B_{i,X} = e. It is not implied by Laws 1–2: the table
with A₁ = +, B_{1,X} = +ℓ₁, and every other entry e satisfies Laws 1–2
and violates Law 3 — so the 151,875-envelope is not exact.*

**Definition 5.2.** M_BX(3) is the set of tables satisfying Laws 1–3.

**Proposition 5.3** (count of the envelope). *|M_BX(3)| = 45³ + 6·45² =
91,125 + 12,150 = 103,275.*

*Proof.* Case 1: all A_i = e. Each coordinate contributes its
(B_S, B_A, B_X)-block freely within Law 1: 3·3·5 = 45; total 45³ =
91,125. Case 2: exactly one A_i ≠ e (3 positions, 2 signs). The active
coordinate is fully forced (B_S = B_A = e by Law 1, B_X = e by Law 3);
the two passive coordinates contribute 45 each; total 6·45² = 12,150.
By Law 2 no other case occurs. Sum: 103,275. ∎

## 6 Sufficiency: Near-Unanimity Interpolation

It remains to realize every table in M_BX(3). The engine is the
principle of Baker and Pixley [1]: in the presence of near-unanimity
terms, global realization reduces to realization of small projections.
We use the following self-contained form.

**Lemma 6.1** (near-unanimity terms). *For every m ≥ 3, the lattice term*

NU_m(y₁, …, y_m) = ⋁_{r=1}^{m} ⋀_{s≠r} y_s

*is a G-term (it uses only ∧ and ∨), and in every lattice it satisfies
the near-unanimity law: if all arguments except possibly one equal x,
then NU_m evaluates to x.*

*Proof.* Suppose y_s = x for all s ≠ bad. The meet ⋀_{s≠bad} y_s equals
x; every other meet ⋀_{s≠r} y_s (r ≠ bad) contains the factor x and is
therefore ≤ x, and contains… precisely: it is a meet of x's and possibly
y_bad, hence equals x ∧ y_bad or x, in both cases ≤ x. The join of x
with elements ≤ x is x. ∎

**Lemma 6.2** (majority-lift interpolation). *Let A be a set equipped
with operations NU_m : A^m → A (m ≥ 3) satisfying the near-unanimity
law, let I be a finite index set, and let S ⊆ A^I be closed under the
coordinatewise application of every NU_m. Let θ ∈ A^I be a target such
that for every pair i, j ∈ I there is a witness w ∈ S with w(i) = θ(i)
and w(j) = θ(j). Then θ ∈ S.*

*Proof.* We show by induction on |J| that for every nonempty J ⊆ I some
w_J ∈ S agrees with θ on J. For |J| ≤ 2 this is the pair-witness
hypothesis (a singleton {i} uses the pair (i, i)). For |J| = m ≥ 3,
enumerate J = {j₁, …, j_m} and let w_{J∖{j_r}} ∈ S be the inductive
witnesses. Define

w_J = NU_m(w_{J∖{j₁}}, …, w_{J∖{j_m}}) (coordinatewise),

which lies in S by closure. At a coordinate c = j_p ∈ J, every parent
w_{J∖{j_r}} with r ≠ p agrees with θ at c (since c ∈ J∖{j_r}); at most
the p-th argument deviates, so the near-unanimity law gives
w_J(c) = θ(c). Taking J = I completes the proof. ∎

Instantiate: A = M (the carrier), I = the 12-cell index set, S = the set
of 12-tuples of cell values realized by G-terms over the base x₁
(recording actual carrier values; S is closed under coordinatewise NU_m
because applying NU_m to m terms is again a G-term over the base x₁ —
NU_m of m copies of x₁ is x₁ by the near-unanimity law — and evaluation
is pointwise). A table θ ∈ M_BX(3), read as its tuple of carrier values
on cell representatives, is then realized as soon as all its pair
projections are realized; Lemma 3.1 converts the realized tuple back
into the table.

**Fact 6.2′** (certified; pair witnesses). *For every subset
{A₁, A₂, A₃} ∪ S′ with S′ ⊆ B-cells, |S′| ≤ 3, the projection of the
realizable set onto those cells is computed by the shipped saturation
replay (subset sizes 1, 2, 3: 9, 36, 84 projections; maximal projection
sizes 27, 95, 275; status PASS). In particular, for every θ ∈ M_BX(3)
and every pair of cells, some realizable tuple agrees with θ on that
pair. The replay was recompiled and re-run independently for this
edition; the output is byte-identical to the shipped certificate.*

**Theorem 6.3** (exact count). *For k ≥ 3,*

R₃^G = M_BX(3) and C(3, k≥3) = 103,275.

*Proof.* (⊆) Laws 1–3 (§5). (⊇) Let θ ∈ M_BX(3). By Fact 6.2′ every
pair projection of θ is realized; by Lemmas 6.1–6.2 (with the DAG over
the 12-cell index set: 66 pair leaves, 4,017 near-unanimity nodes) θ is
realized by a G-term over the base x₁. The count is Proposition 5.3. ∎

## 7 Consequences and Cross-Checks

With the fixed-point-free ternary factor F(3, k≥3) = 2⁴·4⁶·6 = 393,216
(whose k = 1 constituent, the crown count 2^{2^{n−1}}, is proved in
[9]; the general product formula remains open, §8), the plug-in product
for the full ternary restriction count is

F(3, k≥3) · C(3, k≥3) = 393,216 · 103,275 = 40,609,382,400,

subject to the equal-fiber question of §8. The bound chain

2,460,375 → 166,375 → 151,875 → 103,275

is strictly decreasing, with explicit witnesses at each cut (the full
semantic envelope fails Law 1; the Law-1 envelope fails Law 2; the
Law-2 envelope fails Law 3 by the table of Law 3's statement). All
arithmetic in this paper is re-checked by the shipped script and by the
Lean development.

## 8 What Remains Open

Stated as problems, with their current status flags from the author's
program:

1. **General-arity extension counts.** For n ≥ 4 the exact C(n, k) is
   unknown; the linear law provides only the lower bound 2n + 1, and for
   n ≥ k + 1 a signature-isolation regime with count (2k+1)^{e(n,k)},
   e(n, k) = S(n, k+1)·2^{n−k−1}, takes over; the boundary is not
   located.
2. **Equal-fiber factorization.** That every base fiber has the same
   size as the x₁-fiber is verified at n = 2 and open at n ≥ 3; the
   product of §7 is exact only modulo this.
3. **The fixed-point-free product formula.** The formula
   F(n, k) = ∏_{b=1}^{min(n,k)} (2b)^{S(n,b)·2^{n−b}} is
   numerically verified in the shipped scripts and proved here only in
   its k = 1 constituent [9]; a full proof of the general formula is
   open.
4. **k = 2.** The ternary count at k = 2 (only two orbits; the X-cell
   alphabet degenerates) is not asserted by Theorem 6.3.

**A scope guard.** The counts of this paper are sizes of extension-data
sets. They are not claimed to coincide with, measure, or refine any
obstruction-theoretic invariant of the carrier series; size and
obstruction are independent axes in this program.

## 9 Certificates and Mechanization

**Certified layer.** The paper consumes four finite computations, all
shipped as replayable artifacts with frozen outputs: (C1) the binary
closure behind Fact 5.1; (C2) the binary G_e quotient closure behind
Law 2 (225 patterns); (C3) the ternary closure probe behind Law 3;
(C4) the projection saturations behind Fact 6.2′ (C++; subset widths
1–3). For this edition, (C4) was recompiled from source on an
independent toolchain and its output verified byte-identical to the
shipped certificate, and the arithmetic/witness script was re-run with
all items PASS.

**Lean layer** (core Lean 4; no mathlib; no `native_decide`; no
`sorry`; kernel axioms at most `[propext, Quot.sound]`):

- `majority_lift` — Lemma 6.2 in full abstract form (index set as a
  duplicate-free list; NU family as a hypothesis carrying the
  near-unanimity law);
- `nu_lattice_law` — Lemma 6.1 for the concrete odd flat carrier at
  k = 3 (the 9-atom carrier M₉ with explicit meet/join tables),
  machine-checked;
- `q2_refutes` — Theorem 4.1's witness evaluations on M₉ by kernel
  `decide` (Q₂ = x₁ on fixed-point-free inputs; Q₂(a, b, e) = a;
  Q₂(a, e, b) = e);
- `count_103275` — Proposition 5.3's arithmetic, including the
  envelope chain values, by kernel `decide`.

The division of labor is stated honestly: the finite closure facts
(C1)–(C4) are certificate-level premises, not Lean theorems; the
structural spine (interpolation, the witness evaluations, the counting)
is machine-verified.

## 10 References

1. Kirby A. Baker, Alden F. Pixley. *Polynomial interpolation and the
   Chinese Remainder Theorem for algebraic systems.* Mathematische
   Zeitschrift 143:165–174, 1975. doi:10.1007/BF01187059.
2. Dietlinde Lau. *Function Algebras on Finite Sets.* Springer, 2006.
   doi:10.1007/3-540-36023-9.
3. Emil L. Post. *The Two-Valued Iterative Systems of Mathematical
   Logic.* Princeton University Press, 1941. doi:10.1515/9781400882366.
4. Ivo G. Rosenberg. *Complete sets of operations for finite algebras.*
   Mathematische Nachrichten 44(1–6):253–258, 1970.
   doi:10.1002/mana.19700440120.
5. Yu. I. Janov, A. A. Muchnik. *On the existence of k-valued closed
   classes without a finite basis.* Doklady Akademii Nauk SSSR
   127:44–46, 1959.
6. Won Chul Yang. *Finite-Energy Epistemic Logic with Conservative
   Pointed Extension and Negation Geometry.* Public edition v1.0, 2026.
   DOI: 10.5281/zenodo.21800031.
7. Won Chul Yang. *The Price of NOT on D4.* Public edition v1.0, 2026.
   DOI: 10.5281/zenodo.21800033.
8. Won Chul Yang. *T0 Is a Maximal Clone on the Three-Element Domain.*
   Public edition v1.0, 2026. DOI: 10.5281/zenodo.21866478.
9. Won Chul Yang. *The Resolved-Face Crown of the Dual-Rail Carrier:
   Self-Dual Completeness, the Exact Count, and One-Constant
   Completion.* Public edition v1.0, 2026. DOI: 10.5281/zenodo.21866741.

---

## Authorship & provenance

Won Chul Yang, independent researcher. The mathematics of this paper is
the author's, developed inside the author's flat-carrier programme; the
finite closure computations were produced and certified inside that
programme, and were independently reproduced for this edition. AI
assistance (Anthropic Claude family) was used for the machine-
verification layer — the Lean 4 development, the independent replay of
the certificates, and the preparation of this manuscript — with the
Lean 4 kernel as the acceptance gate for that layer. The refutation of
the linear routing law (Theorem 4.1) and the closure of the exact count
at 103,275 supersede the corresponding conjectural statements in the
author's earlier internal manuscripts. Corrections are invited.

Licenses: Apache-2.0 (Lean artifacts, scripts, and certificates),
CC BY 4.0 (text).
