/-
FlatCarrier.M9 -- the concrete odd flat carrier at k = 3 (nine elements)
and the finite facts of the paper checked by kernel decide:

  nu3 near-unanimity law on M9        (Lemma 6.1 instance, m = 3);
  q2 base identity + conditional routing + non-globality
                                      (Theorem 4.1 witness evaluations);
  the count arithmetic 45^3 + 6*45^2 = 103,275 and the envelope chain
                                      (Proposition 5.3 / Section 7).

Encoding: 0 = bottom, {1,2},{3,4},{5,6} the three P-pairs, 7 = e (the
P-fixed atom), 8 = top.

Core Lean 4 only; kernel decide; no native_decide; no sorry.
-/

namespace FlatCarrier

abbrev M9 := Fin 9

/-- flat-lattice meet: idempotent; bottom absorbs; top is neutral;
    distinct atoms meet at bottom. -/
def meet9 (a b : M9) : M9 :=
  if a = b then a else if a = 8 then b else if b = 8 then a else 0

/-- flat-lattice join: idempotent; top absorbs; bottom is neutral;
    distinct atoms join at top. -/
def join9 (a b : M9) : M9 :=
  if a = b then a else if a = 0 then b else if b = 0 then a else 8

/-- the atom involution: swaps each pair, fixes 0, e = 7, top. -/
def p9 (a : M9) : M9 :=
  if a = 1 then 2 else if a = 2 then 1
  else if a = 3 then 4 else if a = 4 then 3
  else if a = 5 then 6 else if a = 6 then 5
  else a

/-- resolved (atom) predicate and the fixed-point-free part. -/
def isRes (a : M9) : Bool := decide (1 ≤ a.val ∧ a.val ≤ 7)
def isEven (a : M9) : Bool := decide (1 ≤ a.val ∧ a.val ≤ 6)

/-- p9 is an involution fixing exactly 0, 7, 8 among 0..8. -/
theorem p9_invol : ∀ a : M9, p9 (p9 a) = a := by decide
theorem p9_fixes_e : p9 7 = 7 := by decide

/-- meet9/join9 lattice sanity (idempotent, commutative, bounds),
    and p9 is a lattice automorphism. -/
theorem lattice_sanity :
    (∀ a : M9, meet9 a a = a ∧ join9 a a = a) ∧
    (∀ a b : M9, meet9 a b = meet9 b a ∧ join9 a b = join9 b a) ∧
    (∀ a : M9, meet9 0 a = 0 ∧ join9 8 a = 8 ∧
      meet9 8 a = a ∧ join9 0 a = a) ∧
    (∀ a b : M9, p9 (meet9 a b) = meet9 (p9 a) (p9 b) ∧
      p9 (join9 a b) = join9 (p9 a) (p9 b)) := by
  decide

/-- the ternary lattice near-unanimity term. -/
def nu3 (a b c : M9) : M9 :=
  join9 (join9 (meet9 a b) (meet9 a c)) (meet9 b c)

/-- ★ Lemma 6.1 at m = 3 on M9: the near-unanimity law, kernel-checked. -/
theorem nu3_law : ∀ x y : M9,
    nu3 x x y = x ∧ nu3 x y x = x ∧ nu3 y x x = x := by
  decide

/-- the refutation term Q2 = (x1 ∧ (x2 ∨ Px2)) ∨ (x2 ∧ Px2). -/
def q2 (x1 x2 x3 : M9) : M9 :=
  join9 (meet9 x1 (join9 x2 (p9 x2))) (meet9 x2 (p9 x2))

/-- ★ Theorem 4.1 witness facts, kernel-checked exhaustively:
    (base)  Q2 = x1 on fixed-point-free resolved inputs;
    (route) Q2 = e whenever x2 = e (resolved inputs);
            Q2 = x1 whenever x2 ≠ e (resolved inputs). -/
theorem q2_behavior : ∀ x1 x2 x3 : M9,
    isRes x1 → isRes x2 → isRes x3 →
    ((x2 = 7 → q2 x1 x2 x3 = 7) ∧ (x2 ≠ 7 → q2 x1 x2 x3 = x1)) := by
  decide

/-- ★ non-globality: on the sample inputs (1,3,7) and (1,7,3), Q2's value
    pair (1,7) differs from the value pair of every global routing target
    (the e-route and the six signed position routes). -/
theorem q2_not_global :
    (q2 1 3 7, q2 1 7 3) = ((1 : M9), (7 : M9)) ∧
    (q2 1 3 7, q2 1 7 3) ∉ ([
      ((7 : M9), (7 : M9)),          -- e-route
      (1, 1), (2, 2),                -- position 1, forward / backward
      (3, 7), (4, 7),                -- position 2 (e maps to e)
      (7, 3), (7, 4)                 -- position 3
    ] : List (M9 × M9)) := by
  decide

/-- ★ the count arithmetic of Proposition 5.3 and the envelope chain. -/
theorem count_103275 :
    45 ^ 3 + 6 * 45 ^ 2 = 103275 ∧
    45 ^ 3 = 91125 ∧ 6 * 45 ^ 2 = 12150 ∧
    (11 * 5) ^ 3 = 166375 ∧
    5 ^ 3 * (9 ^ 3 + 6 * 9 ^ 2) = 151875 ∧
    3 ^ 9 * 5 ^ 3 = 2460375 ∧
    393216 * 103275 = 40609382400 := by
  decide

end FlatCarrier
