/-
FlatCarrier.MajorityLift -- the Baker-Pixley-style interpolation lemma
(Lemma 6.2 of the paper), in full abstract form:

  Given an operation family NU_m (m >= 3) satisfying the near-unanimity
  law on a value type A, a set S of I-tuples closed under coordinatewise
  NU_m, and a target theta all of whose PAIR projections are witnessed in
  S, every finite indexing of coordinates has a witness in S agreeing
  with theta on it.

Indexings are functions Fin (m+1) -> I (duplicates harmless), so the
induction is structural on m; finite choice is proved constructively.

Core Lean 4 only; kernel proofs; no native_decide; no sorry.
-/

namespace FlatCarrier

/-- pointwise (coordinatewise) application of an m-ary operation. -/
def liftOp {A I : Type} (m : Nat) (op : (Fin m → A) → A)
    (ws : Fin m → (I → A)) : I → A :=
  fun i => op (fun r => ws r i)

/-- an operation family with the near-unanimity law for every m ≥ 3. -/
structure NUFamily (A : Type) where
  nu : (m : Nat) → (Fin m → A) → A
  law : ∀ (m : Nat), 3 ≤ m → ∀ (x y : A) (bad : Fin m),
    nu m (fun r => if r = bad then y else x) = x

/-- constructive finite choice over `Fin m`. -/
theorem finChoice {α : Type} :
    ∀ {m : Nat} {P : Fin m → α → Prop},
    (∀ p, ∃ w, P p w) → ∃ f : Fin m → α, ∀ p, P p (f p)
  | 0, P, _ => ⟨fun p => p.elim0, fun p => p.elim0⟩
  | m + 1, P, h => by
      obtain ⟨w0, hw0⟩ := h 0
      obtain ⟨f, hf⟩ := finChoice (fun p => h p.succ)
      refine ⟨fun p => Fin.cases w0 f p, ?_⟩
      intro p
      refine Fin.cases ?_ ?_ p
      · simpa using hw0
      · intro q
        simpa using hf q

/-- the order-preserving embedding of `Fin m` into `Fin (m+1)` that skips
    the index `r`. -/
def skip {m : Nat} (r : Fin (m + 1)) (s : Fin m) : Fin (m + 1) :=
  if s.val < r.val then ⟨s.val, by omega⟩
  else ⟨s.val + 1, by omega⟩

/-- every index other than `r` is in the image of `skip r`. -/
theorem exists_skip_eq {m : Nat} {q r : Fin (m + 1)} (h : q ≠ r) :
    ∃ s : Fin m, skip r s = q := by
  have hne : q.val ≠ r.val := fun hv => h (Fin.ext hv)
  rcases Nat.lt_or_ge q.val r.val with hlt | hge
  · have hqm : q.val < m := by
      have := r.isLt
      omega
    refine ⟨⟨q.val, hqm⟩, ?_⟩
    unfold skip
    rw [if_pos (by exact hlt)]
  · have hgt : r.val < q.val := by omega
    have hqm : q.val - 1 < m := by
      have := q.isLt
      omega
    refine ⟨⟨q.val - 1, hqm⟩, ?_⟩
    unfold skip
    dsimp only
    rw [if_neg (by omega)]
    exact Fin.ext (by dsimp only; omega)

/-- ★ the majority-lift interpolation lemma (abstract Baker-Pixley step). -/
theorem majority_lift_indexed {A I : Type} (F : NUFamily A)
    (S : (I → A) → Prop)
    (hS : ∀ (m : Nat) (ws : Fin m → (I → A)), 3 ≤ m →
      (∀ r, S (ws r)) → S (liftOp m (F.nu m) ws))
    (θ : I → A)
    (hpair : ∀ i j : I, ∃ w, S w ∧ w i = θ i ∧ w j = θ j) :
    ∀ (m : Nat) (J : Fin (m + 1) → I),
      ∃ w, S w ∧ ∀ p, w (J p) = θ (J p) := by
  intro m
  induction m with
  | zero =>
      intro J
      obtain ⟨w, hw, h1, _⟩ := hpair (J 0) (J 0)
      refine ⟨w, hw, ?_⟩
      intro p
      have hp : p = 0 := Fin.ext (by omega)
      rw [hp]
      exact h1
  | succ m ih =>
      intro J
      match m, ih with
      | 0, _ =>
          obtain ⟨w, hw, h1, h2⟩ := hpair (J 0) (J 1)
          refine ⟨w, hw, ?_⟩
          intro p
          rcases (by omega : p.val = 0 ∨ p.val = 1) with h | h
          · rw [show p = (0 : Fin 2) from Fin.ext h]
            exact h1
          · rw [show p = (1 : Fin 2) from Fin.ext h]
            exact h2
      | m' + 1, ih =>
          -- m' + 3 coordinates, parents have m' + 2
          have hparents : ∀ p : Fin (m' + 3),
              ∃ w, S w ∧ ∀ s : Fin (m' + 2),
                w (J (skip p s)) = θ (J (skip p s)) :=
            fun p => ih (fun s => J (skip p s))
          obtain ⟨f, hf⟩ := finChoice hparents
          refine ⟨liftOp (m' + 3) (F.nu (m' + 3)) f,
            hS _ f (by omega) (fun r => (hf r).1), ?_⟩
          intro q
          show F.nu (m' + 3) (fun r => f r (J q)) = θ (J q)
          have hargs : (fun r => f r (J q)) =
              (fun r => if r = q then f q (J q) else θ (J q)) := by
            funext r
            by_cases hrq : r = q
            · rw [if_pos hrq, hrq]
            · rw [if_neg hrq]
              obtain ⟨s, hs⟩ := exists_skip_eq
                (show q ≠ r from fun hh => hrq hh.symm)
              have hval := (hf r).2 s
              rw [hs] at hval
              exact hval
          rw [hargs]
          exact F.law (m' + 3) (by omega) (θ (J q)) (f q (J q)) q

end FlatCarrier
