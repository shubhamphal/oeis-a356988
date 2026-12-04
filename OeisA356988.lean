module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Complete Resolution of the Conjectures of Peter Bala on OEIS A356988

Let `a(1) = 1` and `a(n) = n - a(a(n - a(a(a(n - 1)))))` for `n >= 2` (OEIS A356988, introduced
by Peter Bala on September 8, 2022 and further discussed in the context of meta-nested recurrences
by Benoit Cloitre, Haobo Ma, and Wenlin Zhang in 2026). Bala proposed two conjectures on `a`:

1. For every `n >= 2`, `a(n) + a(a(n - a(a(n - a(a(n)))))) = n`.
2. For every `k >= 2`, putting `m = 2 * k - 1`, one has
   `a(m * n - a(k * n)) = a(m * n - a(m * n - a(m * n - a(k * n))))` for every `n >= 1`.

This module gives a self-contained, elementary, computer-free resolution of both conjectures and
establishes the complete dynamical and Diophantine theory governing them:

* Existence and uniqueness of `a` on positive integers (independent of `a(0)`), the unified
  Fibonacci-interval law `a(F_m + d) = min(F_{m-1} + d, F_m)` for `m >= 3` and `0 <= d < F_{m-1}`,
  Bala's Lucas-to-Fibonacci plateaus and Fibonacci-to-Lucas unit-slope ramps, slowness and
  co-slowness, the general `r`-fold iterate formula and exact level sets for all `r >= 1`, all ten
  Fibonacci and Lucas multiple formulas on OEIS A356988, and sharp bounds `3/5 <= a(n)/n <= 3/4`
  for `n >= 3` together with the distinct subsequential limits `(sqrt 5 - 1)/2` along `F_m` and
  `(5 + sqrt 5)/10` along `L_m` (proving non-convergence of `a(n)/n`).
* An unconditional proof of Conjecture (1) for all `n >= 2`, the same-index autonomous identity
  `a(n) = n - a(a(n - a(a(a(n)))))`, the universal period-2 attractor of the reflection operator
  `T_n(x) = n - a(a(x))` giving `T_n^(2j+1)(n) = a(n)` and `T_n^(2j+2)(n) = n - a^[3](n)` for all
  `j >= 1`, the exact transient gap `T_n^2(n) - T_n^4(n)`, and the complete classification of
  `a(n) + a(a(T_n^q(n))) = n` across every depth `q >= 0` (`q = 0` gives Fibonacci numbers, `q = 1`
  gives Lucas numbers, even `q >= 2` gives all `n >= 2`, and odd `q >= 3` gives
  `{2} union U_{m >= 4} [F_m + F_{m-4}, L_{m-1}]`).
* The exact `< / = / >` trichotomy of the mirror operator `R_M(y) = a(M - a(M - y))` for all
  `1 <= y < M`, two Cassini-type quadratic invariants of value `+-16 * (-1)^t`, and the
  zero-exception two-parameter golden-ratio dichotomy: for all `1 <= k < m`, the identity
  `a(m * n - a(k * n)) = a(m * n - a(m * n - a(m * n - a(k * n))))` holds for every `n >= 1` if and
  only if `k^2 - 10 * k * m + 5 * m^2 < 0` and `11 * k^2 - 6 * k * m - m^2 < 0`, equivalently
  `5 - 2 * sqrt 5 < k / m < (3 + 2 * sqrt 5) / 11`, with universal one-sided inequalities and
  unbounded violations of opposite signs in the subcritical and supercritical regimes.
* An unconditional disproof of Conjecture (2), conceptual minimality proofs for the minimal-`k`
  counterexample `(k, n) = (10, 52)` (`379 > 378`) and the minimal-product counterexample
  `(k, n) = (28, 1)` (`m * n = 55 = F_10`, `22 > 21`), and the sharp threshold classification that
  Conjecture (2) holds for a given `k >= 2` across all `n >= 1` if and only if `k <= 9`
  (reflecting the irrational cutoff `5 + 2 * sqrt 5 = 9.4721359...`), while the one-sided bound
  `LHS >= RHS` holds for all `k >= 2` and `n >= 1` with unbounded excess for every `k >= 10`.
-/

@[expose] public section

namespace OeisA356988

/-! ### Public definitions -/

/-- Predicate asserting that `f` satisfies the OEIS A356988 recurrence on all positive integers. -/
def IsA356988 (f : ℕ → ℕ) : Prop :=
  f 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → f n = n - f (f (n - f (f (f (n - 1)))))

/-- Canonical total computable realization of OEIS A356988, normalized by `seqA 0 = 0`. -/
def seqA (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ r k =>
      if k = 0 then 0
      else if k = 1 then 1
      else k - r (r (k - r (r (r (k - 1))))))
    n n

/-- The `r`-fold functional iterate `a^[r](n)` of `seqA`, with `iterA 0 n = n`. -/
def iterA : ℕ → ℕ → ℕ
  | 0, n => n
  | r + 1, n => seqA (iterA r n)

/-- The Lucas sequence `L_n` (OEIS A000032): `L_0 = 2`, `L_1 = 1`, `L_{n+2} = L_n + L_{n+1}`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

/-- The single-step second-iterate reflection operator `T_n(x) = n - a(a(x))`. -/
def reflectStep (n x : ℕ) : ℕ :=
  n - seqA (seqA x)

/-- The reflection orbit `q |-> T_n^q(n)` starting at `n` under `reflectStep n`. -/
def reflectOrbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | q + 1 => reflectStep n (reflectOrbit n q)

/-- The two-fold mirror operator `R_M(y) = a(M - a(M - y))` underlying Conjecture (2). -/
def mirrorMap (M y : ℕ) : ℕ :=
  seqA (M - seqA (M - y))

/-- Left-hand side `a(m * n - a(k * n))` of the two-parameter Bala reflection identity. -/
def balaLhs (k m n : ℕ) : ℕ :=
  seqA (m * n - seqA (k * n))

/-- Right-hand side `a(m * n - a(m * n - a(m * n - a(k * n))))` of the two-parameter identity. -/
def balaRhs (k m n : ℕ) : ℕ :=
  seqA (m * n - seqA (m * n - seqA (m * n - seqA (k * n))))

/-- Lower homogeneous quadratic form `k^2 - 10 * k * m + 5 * m^2` cutting out `5 - 2 * sqrt 5`. -/
def lowerQuad (k m : ℕ) : ℤ :=
  (k : ℤ) ^ 2 - 10 * (k : ℤ) * (m : ℤ) + 5 * (m : ℤ) ^ 2

/-- Upper quadratic form `11 * k^2 - 6 * k * m - m^2` cutting out `(3 + 2 * sqrt 5) / 11`. -/
def upperQuad (k m : ℕ) : ℤ :=
  11 * (k : ℤ) ^ 2 - 6 * (k : ℤ) * (m : ℤ) - (m : ℤ) ^ 2

/-- Membership of the rational slope `k / m` in the open golden window. -/
def InGoldenWindow (k m : ℕ) : Prop :=
  lowerQuad k m < 0 ∧ upperQuad k m < 0

/-! ### Private Fibonacci and Lucas arithmetic helpers -/

private lemma fib_small :
    Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧ Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧
      Nat.fib 4 = 3 ∧ Nat.fib 5 = 5 ∧ Nat.fib 6 = 8 ∧ Nat.fib 7 = 13 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma fib_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Nat.fib n :=
  Nat.fib_pos.mpr hn

private lemma fib_ge_two {n : ℕ} (hn : 3 ≤ n) : 2 ≤ Nat.fib n := by
  have h3 : Nat.fib 3 = 2 := rfl
  have hle : Nat.fib 3 ≤ Nat.fib n := Nat.fib_mono hn
  omega

private lemma fib_strict_mono {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) : Nat.fib a < Nat.fib b :=
  (Nat.fib_lt_fib ha).mpr hab

private lemma fib_step_sub (n : ℕ) (hn : 2 ≤ n) :
    Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := by
  have hrw : n = (n - 2) + 2 := by omega
  conv_lhs => rw [hrw, Nat.fib_add_two]
  have heq : n - 2 + 1 = n - 1 := by omega
  rw [heq]

private lemma fib_add_one_eq (m : ℕ) (hm : 1 ≤ m) :
    Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  exact Nat.fib_add_two

private lemma fib_sub_step (m a : ℕ) (h : a + 2 ≤ m) :
    Nat.fib (m - a) = Nat.fib (m - (a + 2)) + Nat.fib (m - (a + 1)) := by
  have hs := fib_step_sub (m - a) (by omega)
  have e1 : m - a - 2 = m - (a + 2) := by omega
  have e2 : m - a - 1 = m - (a + 1) := by omega
  rwa [e1, e2] at hs

private lemma fib_ge_self {n : ℕ} (hn : 5 ≤ n) : n ≤ Nat.fib n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 4
    · subst hk
      have h5 : Nat.fib 5 = 5 := rfl
      exact le_of_eq h5.symm
    · have hk5 : 5 ≤ k := by omega
      have h1 : k ≤ Nat.fib k := ih hk5
      have h2 : 1 ≤ Nat.fib (k - 1) := fib_pos_of_pos (by omega)
      have hstep : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := fib_add_one_eq (k) (by omega)
      omega

private lemma lucas_eq_fib (n : ℕ) (hn : 1 ≤ n) :
    lucas n = Nat.fib (n - 1) + Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1; rfl
    · by_cases hk2 : k = 2
      · subst hk2; rfl
      · have hk3 : 3 ≤ k := by omega
        have hrec : lucas k = lucas (k - 2) + lucas (k - 1) := by
          have hrw : k = (k - 2) + 2 := by omega
          conv_lhs => rw [hrw, lucas]
          have heq : k - 2 + 1 = k - 1 := by omega
          rw [heq]
        have hi1 : lucas (k - 2) = Nat.fib (k - 3) + Nat.fib (k - 1) := by
          have h := ih (k - 2) (by omega) (by omega)
          have e1 : k - 2 - 1 = k - 3 := by omega
          have e2 : k - 2 + 1 = k - 1 := by omega
          rwa [e1, e2] at h
        have hi2 : lucas (k - 1) = Nat.fib (k - 2) + Nat.fib k := by
          have h := ih (k - 1) (by omega) (by omega)
          have e1 : k - 1 - 1 = k - 2 := by omega
          have e2 : k - 1 + 1 = k := by omega
          rwa [e1, e2] at h
        have hf1 : Nat.fib (k - 1) = Nat.fib (k - 3) + Nat.fib (k - 2) :=
          fib_sub_step k 1 (by omega)
        have hf2 : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k :=
          fib_add_one_eq (k) (by omega)
        omega

private lemma lucas_add_one_eq (m : ℕ) :
    lucas (m + 1) = Nat.fib m + Nat.fib (m + 2) := by
  have h := lucas_eq_fib (m + 1) (by omega)
  simpa only [Nat.add_sub_cancel] using h

private lemma lucas_add_two_eq (m : ℕ) :
    lucas (m + 2) = Nat.fib (m + 1) + Nat.fib (m + 3) :=
  lucas_add_one_eq (m + 1)

private lemma lucas_ge_fib_succ (n : ℕ) : Nat.fib (n + 1) ≤ lucas n := by
  by_cases hn : n = 0
  · subst hn
    change 1 ≤ 2
    omega
  · have h := lucas_eq_fib n (by omega)
    omega

/-- Every integer `n >= 2` lies in a Fibonacci band `[F_m, F_{m+1})` with `m >= 3`. -/
private lemma exists_fib_band (n : ℕ) (hn : 2 ≤ n) :
    ∃ m : ℕ, 3 ≤ m ∧ Nat.fib m ≤ n ∧ n < Nat.fib (m + 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk
      refine ⟨3, le_rfl, ?_, ?_⟩
      · rw [fib_small.2.2.2.1]
      · rw [fib_small.2.2.2.2.1]; omega
    · obtain ⟨m, hm3, hlo, hhi⟩ := ih (by omega)
      by_cases heq : k + 1 < Nat.fib (m + 1)
      · exact ⟨m, hm3, by omega, heq⟩
      · have hmv : k + 1 = Nat.fib (m + 1) := by omega
        refine ⟨m + 1, by omega, by omega, ?_⟩
        rw [hmv]
        exact fib_strict_mono (by omega) (by omega)

/-- Every integer `y >= 4` lies in a unique half-open band `(F_t, F_{t+1}]` with `t >= 4`. -/
private lemma exists_fib_half_open (y : ℕ) (hy : 4 ≤ y) :
    ∃ t : ℕ, 4 ≤ t ∧ Nat.fib t < y ∧ y ≤ Nat.fib (t + 1) := by
  obtain ⟨m, hm3, hlo, hhi⟩ := exists_fib_band (y - 1) (by omega)
  have hm4 : 4 ≤ m := by
    by_contra hlt
    have hm3' : m = 3 := by omega
    subst hm3'
    change y - 1 < 3 at hhi
    omega
  exact ⟨m, hm4, by omega, by omega⟩

/-! ### Section 1: Realization, uniqueness, well-posedness, and Fibonacci-Lucas blocks -/

private def seqAFuel (fuel k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ r j =>
      if j = 0 then 0
      else if j = 1 then 1
      else j - r (r (j - r (r (r (j - 1))))))
    fuel k

private lemma seqAFuel_succ_ge2 (f k : ℕ) (hk : 2 ≤ k) :
    seqAFuel (f + 1) k =
      k - seqAFuel f (seqAFuel f (k - seqAFuel f (seqAFuel f (seqAFuel f (k - 1))))) := by
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  change (if k = 0 then 0 else if k = 1 then 1 else _) = _
  simp only [h0, h1, ↓reduceIte]
  rfl

private lemma seqAFuel_bounds (fuel : ℕ) :
    ∀ k : ℕ, 1 ≤ k → k ≤ fuel → 1 ≤ seqAFuel fuel k ∧ seqAFuel fuel k ≤ k := by
  induction fuel with
  | zero => intro k hk hkf; omega
  | succ f ih =>
    intro k hk hkf
    by_cases hk1 : k = 1
    · subst hk1; exact ⟨le_rfl, le_rfl⟩
    · rw [seqAFuel_succ_ge2 f k (by omega)]
      have b1 := ih (k - 1) (by omega) (by omega)
      have b2 := ih (seqAFuel f (k - 1)) b1.1 (by omega)
      have b3 := ih (seqAFuel f (seqAFuel f (k - 1))) b2.1 (by omega)
      have b4 := ih (k - seqAFuel f (seqAFuel f (seqAFuel f (k - 1)))) (by omega) (by omega)
      have b5 := ih (seqAFuel f (k - seqAFuel f (seqAFuel f (seqAFuel f (k - 1))))) b4.1 (by omega)
      omega

private lemma seqAFuel_step (fuel : ℕ) :
    ∀ k : ℕ, 1 ≤ k → k ≤ fuel → seqAFuel (fuel + 1) k = seqAFuel fuel k := by
  induction fuel with
  | zero => intro k hk hkf; omega
  | succ f ih =>
    intro k hk hkf
    by_cases hk1 : k = 1
    · subst hk1; rfl
    · rw [seqAFuel_succ_ge2 (f + 1) k (by omega), seqAFuel_succ_ge2 f k (by omega)]
      set t1 := seqAFuel f (k - 1)
      have r1 : seqAFuel (f + 1) (k - 1) = t1 := ih (k - 1) (by omega) (by omega)
      have b1 := seqAFuel_bounds f (k - 1) (by omega) (by omega)
      set t2 := seqAFuel f t1
      have r2 : seqAFuel (f + 1) t1 = t2 := ih t1 b1.1 (by omega)
      have b2 := seqAFuel_bounds f t1 b1.1 (by omega)
      set t3 := seqAFuel f t2
      have r3 : seqAFuel (f + 1) t2 = t3 := ih t2 b2.1 (by omega)
      have b3 := seqAFuel_bounds f t2 b2.1 (by omega)
      set t4 := seqAFuel f (k - t3)
      have r4 : seqAFuel (f + 1) (k - t3) = t4 := ih (k - t3) (by omega) (by omega)
      have b4 := seqAFuel_bounds f (k - t3) (by omega) (by omega)
      have r5 : seqAFuel (f + 1) t4 = seqAFuel f t4 := ih t4 b4.1 (by omega)
      rw [r1, r2, r3, r4, r5]

private lemma seqAFuel_eq_seqA {fuel k : ℕ} (hk : 1 ≤ k) (hkf : k ≤ fuel) :
    seqAFuel fuel k = seqA k := by
  induction fuel with
  | zero => omega
  | succ f ih =>
    by_cases heq : k = f + 1
    · subst heq; rfl
    · rw [seqAFuel_step f k hk (by omega), ih (by omega)]

/-- The canonical realization takes junk value `seqA 0 = 0`. -/
theorem seqA_zero : seqA 0 = 0 := rfl

/-- Initial condition `a(1) = 1` of OEIS A356988. -/
theorem seqA_one : seqA 1 = 1 := rfl

private lemma seqA_pos_le {n : ℕ} (hn : 1 ≤ n) : 1 ≤ seqA n ∧ seqA n ≤ n :=
  seqAFuel_bounds n n hn le_rfl

/-- Defining meta-nested recurrence `a(n) = n - a(a(n - a(a(a(n - 1)))))` for all `n >= 2`. -/
theorem seqA_rec (n : ℕ) (hn : 2 ≤ n) :
    seqA n = n - seqA (seqA (n - seqA (seqA (seqA (n - 1))))) := by
  obtain ⟨f, rfl⟩ : ∃ f : ℕ, n = f + 1 := ⟨n - 1, by omega⟩
  change seqAFuel (f + 1) (f + 1) = _
  rw [seqAFuel_succ_ge2 f (f + 1) hn]
  have hsub : f + 1 - 1 = f := by omega
  rw [hsub]
  have e1 := seqAFuel_eq_seqA (fuel := f) (k := f) (by omega) le_rfl
  have b1 := seqA_pos_le (n := f) (by omega)
  rw [e1]
  have e2 := seqAFuel_eq_seqA (fuel := f) (k := seqA f) b1.1 b1.2
  have b2 := seqA_pos_le (n := seqA f) b1.1
  rw [e2]
  have e3 := seqAFuel_eq_seqA (fuel := f) (k := seqA (seqA f)) b2.1 (by omega)
  have b3 := seqA_pos_le (n := seqA (seqA f)) b2.1
  rw [e3]
  have e4 := seqAFuel_eq_seqA (fuel := f)
    (k := f + 1 - seqA (seqA (seqA f))) (by omega) (by omega)
  have b4 := seqA_pos_le (n := f + 1 - seqA (seqA (seqA f))) (by omega)
  rw [e4]
  have e5 := seqAFuel_eq_seqA (fuel := f)
    (k := seqA (f + 1 - seqA (seqA (seqA f)))) b4.1 (by omega)
  rw [e5]

/-- The canonical sequence `seqA` satisfies `IsA356988`. -/
theorem isA356988_seqA : IsA356988 seqA :=
  ⟨seqA_one, seqA_rec⟩

/-- Strict well-posedness bounds `1 <= a(n) < n` for every `n >= 2`. -/
theorem seqA_bounds (n : ℕ) (hn : 2 ≤ n) : 1 ≤ seqA n ∧ seqA n < n := by
  have hrec := seqA_rec n hn
  have b1 := seqA_pos_le (n := n - 1) (by omega)
  have b2 := seqA_pos_le (n := seqA (n - 1)) b1.1
  have b3 := seqA_pos_le (n := seqA (seqA (n - 1))) b2.1
  have b4 := seqA_pos_le (n := n - seqA (seqA (seqA (n - 1)))) (by omega)
  have b5 := seqA_pos_le (n := seqA (n - seqA (seqA (seqA (n - 1))))) b4.1
  omega

/-- Uniqueness on positive integers: any `f` obeying `IsA356988` agrees with `seqA` for `n >= 1`,
regardless of the value assigned to `f 0`. -/
theorem isA356988_unique (f : ℕ → ℕ) (hf : IsA356988 f) (n : ℕ) (hn : 1 ≤ n) :
    f n = seqA n := by
  induction n using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      rw [hf.1, seqA_one]
    · have hm2 : 2 ≤ m := by omega
      have b1 := seqA_pos_le (n := m - 1) (by omega)
      have b2 := seqA_pos_le (n := seqA (m - 1)) b1.1
      have b3 := seqA_pos_le (n := seqA (seqA (m - 1))) b2.1
      have b4 := seqA_pos_le (n := m - seqA (seqA (seqA (m - 1)))) (by omega)
      have e1 : f (m - 1) = seqA (m - 1) := ih (m - 1) (by omega) (by omega)
      have e2 : f (seqA (m - 1)) = seqA (seqA (m - 1)) := ih _ (by omega) b1.1
      have e3 : f (seqA (seqA (m - 1))) = seqA (seqA (seqA (m - 1))) := ih _ (by omega) b2.1
      have e4 : f (m - seqA (seqA (seqA (m - 1)))) =
          seqA (m - seqA (seqA (seqA (m - 1)))) := ih _ (by omega) (by omega)
      have e5 : f (seqA (m - seqA (seqA (seqA (m - 1))))) =
          seqA (seqA (m - seqA (seqA (seqA (m - 1))))) := ih _ (by omega) b4.1
      rw [hf.2 m hm2, seqA_rec m hm2, e1, e2, e3, e4, e5]

private lemma seqA_init :
    seqA 2 = 1 ∧ seqA 3 = 2 ∧ seqA 4 = 3 ∧ seqA 5 = 3 ∧ seqA 6 = 4 ∧ seqA 7 = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma seqA_eq_closedA_all (n : ℕ) (hn : 2 ≤ n) :
    ∀ m : ℕ, 3 ≤ m → Nat.fib m ≤ n → n < Nat.fib (m + 1) →
      seqA n = min (Nat.fib (m - 1) + (n - Nat.fib m)) (Nat.fib m) := by
  induction n using Nat.strong_induction_on with
  | h x ih =>
    intro m hm3 hlo hhi
    have eval_band : ∀ y k d : ℕ, y < x → 3 ≤ k → d < Nat.fib (k - 1) → y = Nat.fib k + d →
        seqA y = min (Nat.fib (k - 1) + d) (Nat.fib k) := by
      intro y k d hyx hk3 hdk hyk
      have hfk : 2 ≤ Nat.fib k := fib_ge_two hk3
      have hstep : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := fib_add_one_eq (k) (by omega)
      have h := ih y hyx (by omega) k hk3 (by omega) (by omega)
      have hsub : y - Nat.fib k = d := by omega
      rwa [hsub] at h
    have eval_a2 : ∀ k d : ℕ, 5 ≤ k → d < Nat.fib (k - 1) → Nat.fib k + d < x →
        seqA (seqA (Nat.fib k + d)) = min (Nat.fib (k - 2) + d) (Nat.fib (k - 1)) := by
      intro k d hk5 hdk hlt
      have hstep1 : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := fib_step_sub k (by omega)
      have hstep2 : Nat.fib (k - 1) = Nat.fib (k - 3) + Nat.fib (k - 2) :=
        fib_sub_step k 1 (by omega)
      have hfk2 : 2 ≤ Nat.fib (k - 2) := fib_ge_two (by omega)
      have ha1 : seqA (Nat.fib k + d) = min (Nat.fib (k - 1) + d) (Nat.fib k) :=
        eval_band _ k d hlt (by omega) hdk rfl
      rw [ha1]
      by_cases hd2 : d < Nat.fib (k - 2)
      · have hmin1 : min (Nat.fib (k - 1) + d) (Nat.fib k) = Nat.fib (k - 1) + d := by omega
        rw [hmin1]
        exact eval_band _ (k - 1) d (by omega) (by omega) hd2 rfl
      · have hmin1 : min (Nat.fib (k - 1) + d) (Nat.fib k) = Nat.fib k := by omega
        rw [hmin1]
        have ha_fk : seqA (Nat.fib k) = min (Nat.fib (k - 1) + 0) (Nat.fib k) :=
          eval_band (Nat.fib k) k 0 (by omega) (by omega) (by omega) (by omega)
        have hle1 : Nat.fib (k - 1) + 0 ≤ Nat.fib k := by omega
        have hle2 : Nat.fib (k - 1) ≤ Nat.fib (k - 2) + d := by
          have := Nat.fib_mono (show k - 3 ≤ k - 2 by omega); omega
        rw [ha_fk, min_eq_left hle1, min_eq_right hle2]
        omega
    have eval_a3 : ∀ k d : ℕ, 6 ≤ k → d < Nat.fib (k - 1) → Nat.fib k + d < x →
        seqA (seqA (seqA (Nat.fib k + d))) = min (Nat.fib (k - 3) + d) (Nat.fib (k - 2)) := by
      intro k d hk6 hdk hlt
      have hstep1 : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := fib_step_sub k (by omega)
      have hstep2 : Nat.fib (k - 1) = Nat.fib (k - 3) + Nat.fib (k - 2) :=
        fib_sub_step k 1 (by omega)
      have hstep3 : Nat.fib (k - 2) = Nat.fib (k - 4) + Nat.fib (k - 3) :=
        fib_sub_step k 2 (by omega)
      have hfk3 : 2 ≤ Nat.fib (k - 3) := fib_ge_two (by omega)
      have ha2 := eval_a2 k d (by omega) hdk hlt
      rw [ha2]
      by_cases hd3 : d < Nat.fib (k - 3)
      · have hmin2 : min (Nat.fib (k - 2) + d) (Nat.fib (k - 1)) = Nat.fib (k - 2) + d := by omega
        rw [hmin2]
        have heq : k - 2 - 1 = k - 3 := by omega
        have h := eval_band _ (k - 2) d (by omega) (by omega) (by omega) rfl
        rwa [heq] at h
      · have hmin2 : min (Nat.fib (k - 2) + d) (Nat.fib (k - 1)) = Nat.fib (k - 1) := by omega
        rw [hmin2]
        have ha_fk : seqA (Nat.fib (k - 1)) = min (Nat.fib (k - 2) + 0) (Nat.fib (k - 1)) := by
          have heq : k - 1 - 1 = k - 2 := by omega
          have h := eval_band (Nat.fib (k - 1)) (k - 1) 0 (by omega) (by omega)
            (by rw [heq]; omega) (by omega)
          rwa [heq] at h
        have hle1 : Nat.fib (k - 2) + 0 ≤ Nat.fib (k - 1) := by omega
        have hle2 : Nat.fib (k - 2) ≤ Nat.fib (k - 3) + d := by
          have := Nat.fib_mono (show k - 4 ≤ k - 3 by omega); omega
        rw [ha_fk, min_eq_left hle1, min_eq_right hle2]
        omega
    obtain ⟨_, hf1, hf2, hf3, hf4, hf5, hf6, _⟩ := fib_small
    obtain ⟨ha2, ha3, ha4, ha5, ha6, ha7⟩ := seqA_init
    by_cases hm5 : m ≤ 5
    · have hx7 : x ≤ 7 := by
        have hle : Nat.fib (m + 1) ≤ Nat.fib 6 := Nat.fib_mono (by omega)
        omega
      rcases (show m = 3 ∨ m = 4 ∨ m = 5 by omega) with rfl | rfl | rfl
      · change 2 ≤ x at hlo; change x < 3 at hhi
        have hx2 : x = 2 := by omega
        rw [hx2]; rfl
      · change 3 ≤ x at hlo; change x < 5 at hhi
        rcases (show x = 3 ∨ x = 4 by omega) with rfl | rfl <;> rfl
      · change 5 ≤ x at hlo; change x < 8 at hhi
        rcases (show x = 5 ∨ x = 6 ∨ x = 7 by omega) with rfl | rfl | rfl <;> rfl
    · have hm6 : 6 ≤ m := by omega
      set d := x - Nat.fib m
      have hfm1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := fib_add_one_eq (m) (by omega)
      have hfm0 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_step_sub m (by omega)
      have hfm_1 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) :=
        fib_sub_step m 1 (by omega)
      have hfm_2 : Nat.fib (m - 2) = Nat.fib (m - 4) + Nat.fib (m - 3) :=
        fib_sub_step m 2 (by omega)
      have hfm_3 : Nat.fib (m - 3) = Nat.fib (m - 5) + Nat.fib (m - 4) :=
        fib_sub_step m 3 (by omega)
      have hp5 : 1 ≤ Nat.fib (m - 5) := fib_pos_of_pos (by omega)
      have hp4 : 1 ≤ Nat.fib (m - 4) := fib_pos_of_pos (by omega)
      have hd_lt : d < Nat.fib (m - 1) := by omega
      have hx_eq : x = Nat.fib m + d := by omega
      rw [seqA_rec x (by omega)]
      by_cases hd0 : d = 0
      · -- Boundary x = F_m: x - 1 = F_{m-1} + (F_{m-2} - 1).
        have hxm1 : x - 1 = Nat.fib (m - 1) + (Nat.fib (m - 2) - 1) := by omega
        have ht3 : seqA (seqA (seqA (x - 1))) = Nat.fib (m - 3) := by
          by_cases hm6e : m = 6
          · subst hm6e
            have hxm7 : x - 1 = 7 := by omega
            rw [hxm7, ha7, ha5, ha3, hf3]
          · rw [hxm1]
            have e0 : m - 1 - 1 = m - 2 := by omega
            have h := eval_a3 (m - 1) (Nat.fib (m - 2) - 1) (by omega) (by rw [e0]; omega)
              (by omega)
            have e1 : m - 1 - 3 = m - 4 := by omega
            have e2 : m - 1 - 2 = m - 3 := by omega
            rw [e1, e2] at h
            omega
        rw [ht3]
        -- x - F_{m-3} = F_m - F_{m-3} = F_{m-1} + F_{m-4} in [F_{m-1}, F_m).
        have hs0 : x - Nat.fib (m - 3) = Nat.fib (m - 1) + Nat.fib (m - 4) := by omega
        rw [hs0]
        have e0 : m - 1 - 1 = m - 2 := by omega
        have hs2 := eval_a2 (m - 1) (Nat.fib (m - 4)) (by omega) (by rw [e0]; omega) (by omega)
        have e1 : m - 1 - 2 = m - 3 := by omega
        have e2 : m - 1 - 1 = m - 2 := by omega
        rw [e1, e2] at hs2
        omega
      · -- Interior x = F_m + d with 1 <= d < F_{m-1}: x - 1 = F_m + (d - 1).
        have hxm1 : x - 1 = Nat.fib m + (d - 1) := by omega
        rw [hxm1]
        have ht3 := eval_a3 m (d - 1) hm6 (by omega) (by omega)
        rw [ht3]
        by_cases hcase1 : d ≤ Nat.fib (m - 4)
        · -- Subcase 1: 1 <= d <= F_{m-4}, where s0 = F_{m-1} + (F_{m-4} + 1).
          have hmin3 : min (Nat.fib (m - 3) + (d - 1)) (Nat.fib (m - 2)) =
              Nat.fib (m - 3) + (d - 1) := by omega
          rw [hmin3]
          have hs0 : x - (Nat.fib (m - 3) + (d - 1)) =
              Nat.fib (m - 1) + (Nat.fib (m - 4) + 1) := by omega
          rw [hs0]
          have e2 : m - 1 - 1 = m - 2 := by omega
          have hs2 := eval_a2 (m - 1) (Nat.fib (m - 4) + 1) (by omega)
            (by rw [e2]; omega) (by omega)
          have e1 : m - 1 - 2 = m - 3 := by omega
          rw [e1, e2] at hs2
          rw [hs2]
          omega
        · by_cases hcase2 : d ≤ Nat.fib (m - 2)
          · -- Subcase 2: F_{m-4} < d <= F_{m-2}; t3 = F_{m-2}, s0 = F_{m-1} + d <= F_m.
            have hmin3 : min (Nat.fib (m - 3) + (d - 1)) (Nat.fib (m - 2)) =
                Nat.fib (m - 2) := by omega
            rw [hmin3]
            by_cases hdeq : d < Nat.fib (m - 2)
            · have hs0 : x - Nat.fib (m - 2) = Nat.fib (m - 1) + d := by omega
              rw [hs0]
              have hs2 := eval_a2 (m - 1) d (by omega) hdeq (by omega)
              have e1 : m - 1 - 2 = m - 3 := by omega
              have e2 : m - 1 - 1 = m - 2 := by omega
              rw [e1, e2] at hs2
              omega
            · have hs0 : x - Nat.fib (m - 2) = Nat.fib m + 0 := by omega
              rw [hs0]
              have hs2 := eval_a2 m 0 (by omega) (by omega) (by omega)
              omega
          · -- Subcase 3 (plateau): F_{m-2} < d < F_{m-1}; t3 = F_{m-2}, s0 = F_m + (d - F_{m-2}).
            have hmin3 : min (Nat.fib (m - 3) + (d - 1)) (Nat.fib (m - 2)) =
                Nat.fib (m - 2) := by omega
            rw [hmin3]
            have hs0 : x - Nat.fib (m - 2) = Nat.fib m + (d - Nat.fib (m - 2)) := by omega
            rw [hs0]
            have hs2 := eval_a2 m (d - Nat.fib (m - 2)) (by omega) (by omega) (by omega)
            omega

/-- Unified closed form on every Fibonacci interval `[F_m, F_{m+1})`: for all `m >= 3` and
`0 <= d < F_{m-1}`, `a(F_m + d) = min(F_{m-1} + d, F_m)`. -/
theorem seqA_fib_add (m d : ℕ) (hm : 3 ≤ m) (hd : d < Nat.fib (m - 1)) :
    seqA (Nat.fib m + d) = min (Nat.fib (m - 1) + d) (Nat.fib m) := by
  have hfm : 2 ≤ Nat.fib m := fib_ge_two hm
  have hstep : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := fib_add_one_eq (m) (by omega)
  have h := seqA_eq_closedA_all (Nat.fib m + d) (by omega) m hm (by omega) (by omega)
  have hsub : Nat.fib m + d - Nat.fib m = d := by omega
  rwa [hsub] at h

/-- Bala's Lucas-to-Fibonacci plateau law: for all `m >= 3` and `0 <= j <= F_{m-3}`,
`a(L_{m-1} + j) = F_m`. -/
theorem seqA_plateau (m j : ℕ) (hm : 3 ≤ m) (hj : j ≤ Nat.fib (m - 3)) :
    seqA (lucas (m - 1) + j) = Nat.fib m := by
  have hl : lucas (m - 1) = Nat.fib (m - 2) + Nat.fib m := by
    have h := lucas_eq_fib (m - 1) (by omega)
    have e1 : m - 1 - 1 = m - 2 := by omega
    have e2 : m - 1 + 1 = m := by omega
    rwa [e1, e2] at h
  by_cases htop : j < Nat.fib (m - 3)
  · have hfm_1 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) :=
      fib_sub_step m 1 (by omega)
    have hfm0 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_step_sub m (by omega)
    have hrw : lucas (m - 1) + j = Nat.fib m + (Nat.fib (m - 2) + j) := by omega
    rw [hrw, seqA_fib_add m (Nat.fib (m - 2) + j) hm (by omega)]
    omega
  · have hjeq : j = Nat.fib (m - 3) := by omega
    by_cases hm3 : m = 3
    · subst hm3
      change j = 0 at hjeq
      subst hjeq; rfl
    · have hfm_1 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) :=
        fib_sub_step m 1 (by omega)
      have hfm1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m :=
        fib_add_one_eq (m) (by omega)
      have hp : 1 ≤ Nat.fib m := fib_pos_of_pos (by omega)
      have hrw : lucas (m - 1) + j = Nat.fib (m + 1) + 0 := by omega
      have h0 : 0 < Nat.fib (m + 1 - 1) := by simp only [Nat.add_sub_cancel]; omega
      rw [hrw, seqA_fib_add (m + 1) 0 (by omega) h0]
      simp only [Nat.add_sub_cancel, add_zero]
      exact min_eq_left (Nat.fib_mono (by omega))

/-- Bala's Fibonacci-to-Lucas unit-slope law: for all `m >= 2` and `0 <= j <= F_{m-1}`,
`a(F_{m+1} + j) = F_m + j`. -/
theorem seqA_slope (m j : ℕ) (hm : 2 ≤ m) (hj : j ≤ Nat.fib (m - 1)) :
    seqA (Nat.fib (m + 1) + j) = Nat.fib m + j := by
  have hstep : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := fib_add_one_eq (m) (by omega)
  by_cases hm2 : m = 2
  · subst hm2
    change j ≤ 1 at hj
    by_cases hj0 : j = 0
    · subst hj0; rfl
    · have hj1 : j = 1 := by omega
      subst hj1; rfl
  · have hlt : j < Nat.fib m :=
      lt_of_le_of_lt hj (fib_strict_mono (by omega) (by omega))
    rw [seqA_fib_add (m + 1) j (by omega) hlt]
    simp only [Nat.add_sub_cancel]
    exact min_eq_left (by omega)

/-- Slowness (step size in `{0, 1}`): for every `n >= 1`, `a(n + 1)` equals `a(n)` or `a(n) + 1`. -/
theorem seqA_slow (n : ℕ) (hn : 1 ≤ n) :
    seqA (n + 1) = seqA n ∨ seqA (n + 1) = seqA n + 1 := by
  by_cases hn1 : n = 1
  · subst hn1
    left
    rw [seqA_init.1, seqA_one]
  · obtain ⟨m, hm3, hlo, hhi⟩ := exists_fib_band n (by omega)
    have hstep1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m :=
      fib_add_one_eq (m) (by omega)
    have hstep0 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_step_sub m (by omega)
    set d := n - Nat.fib m
    have h1 : seqA n = min (Nat.fib (m - 1) + d) (Nat.fib m) := by
      have hrw : n = Nat.fib m + d := by omega
      rw [hrw]
      exact seqA_fib_add m d hm3 (by omega)
    by_cases hnext : n + 1 < Nat.fib (m + 1)
    · have h2 : seqA (n + 1) = min (Nat.fib (m - 1) + (d + 1)) (Nat.fib m) := by
        have hrw : n + 1 = Nat.fib m + (d + 1) := by omega
        rw [hrw]
        exact seqA_fib_add m (d + 1) hm3 (by omega)
      omega
    · by_cases hm3e : m = 3
      · subst hm3e
        change 2 ≤ n at hlo; change n < 3 at hhi
        have hn2 : n = 2 := by omega
        rw [hn2, seqA_init.1, seqA_init.2.1]
        exact Or.inr rfl
      · have h2 : seqA (n + 1) = Nat.fib m := by
          have hrw : n + 1 = Nat.fib (m + 1) + 0 := by omega
          rw [hrw, seqA_slope m 0 (by omega) (Nat.zero_le _), add_zero]
        have hs0 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_step_sub m (by omega)
        have hlt2 : Nat.fib (m - 2) < Nat.fib (m - 1) := fib_strict_mono (by omega) (by omega)
        rw [h1, h2, min_eq_right (by omega)]
        exact Or.inl rfl

/-- Co-slowness: the complementary sequence `g(n) = n - a(n)` also advances by `0` or `1`. -/
theorem seqA_coslow (n : ℕ) (hn : 1 ≤ n) :
    n + 1 - seqA (n + 1) = n - seqA n ∨ n + 1 - seqA (n + 1) = n - seqA n + 1 := by
  have hb := seqA_pos_le hn
  have hs := seqA_slow n hn
  omega

private lemma seqA_mono {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) : seqA x ≤ seqA y := by
  induction y with
  | zero => omega
  | succ k ih =>
    by_cases hxk : x = k + 1
    · subst hxk; exact le_rfl
    · have h1 : seqA x ≤ seqA k := ih (by omega)
      have h2 := seqA_slow k (by omega)
      omega

private lemma coA_mono {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) : x - seqA x ≤ y - seqA y := by
  induction y with
  | zero => omega
  | succ k ih =>
    by_cases hxk : x = k + 1
    · subst hxk; exact le_rfl
    · have h1 : x - seqA x ≤ k - seqA k := ih (by omega)
      have h2 := seqA_coslow k (by omega)
      omega

/-! ### Section 2: All-iterate law, level sets, Fibonacci/Lucas multiples, and ratio spectrum -/

private lemma iterA_one (n : ℕ) : iterA 1 n = seqA n := rfl

private lemma iterA_two (n : ℕ) : iterA 2 n = seqA (seqA n) := rfl

private lemma iterA_three (n : ℕ) : iterA 3 n = seqA (seqA (seqA n)) := rfl

private lemma iterA_fixed_one (r : ℕ) : iterA r 1 = 1 := by
  induction r with
  | zero => rfl
  | succ k ih => simp only [iterA, ih, seqA_one]

/-- Master closed form for every iterate `a^[r]` on every Fibonacci band `[F_m, F_{m+1})`:
for `r >= 1`, `m >= 3`, and `0 <= d < F_{m-1}`, `a^[r](F_m + d) = min(F_{m-r} + d, F_{m-r+1})` when
`r + 2 <= m`, and `a^[r](F_m + d) = 1` when `m < r + 2`. -/
theorem iterA_fib_add (r m d : ℕ) (hr : 1 ≤ r) (hm : 3 ≤ m) (hd : d < Nat.fib (m - 1)) :
    iterA r (Nat.fib m + d) =
      if r + 2 ≤ m then min (Nat.fib (m - r) + d) (Nat.fib (m - r + 1)) else 1 := by
  induction r with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      rw [iterA_one, seqA_fib_add m d hm hd]
      have hcond : 1 + 2 ≤ m := hm
      have heq : m - 1 + 1 = m := by omega
      simp only [hcond, ↓reduceIte, heq]
    · have hs1 : 1 ≤ s := by omega
      rw [iterA, ih hs1]
      by_cases hsm : s + 2 ≤ m
      · simp only [hsm, ↓reduceIte]
        by_cases hsm1 : s + 1 + 2 ≤ m
        · simp only [hsm1, ↓reduceIte]
          have hstep1 : Nat.fib (m - s + 1) = Nat.fib (m - s - 1) + Nat.fib (m - s) :=
            fib_add_one_eq (m - s) (by omega)
          have hstep2 : Nat.fib (m - s) = Nat.fib (m - s - 2) + Nat.fib (m - s - 1) :=
            fib_sub_step (m - s) 0 (by omega)
          by_cases hds : d < Nat.fib (m - s - 1)
          · have hmin : min (Nat.fib (m - s) + d) (Nat.fib (m - s + 1)) =
                Nat.fib (m - s) + d := by omega
            rw [hmin, seqA_fib_add (m - s) d (by omega) hds]
            have e1 : m - s - 1 = m - (s + 1) := by omega
            have e2 : m - (s + 1) + 1 = m - s := by omega
            rw [e1, e2]
          · have hmin : min (Nat.fib (m - s) + d) (Nat.fib (m - s + 1)) =
                Nat.fib (m - s + 1) := by omega
            rw [hmin]
            have hfk : seqA (Nat.fib (m - s + 1)) = Nat.fib (m - s) := by
              have h := seqA_slope (m - s) 0 (by omega) (Nat.zero_le _)
              simpa only [add_zero] using h
            rw [hfk]
            have e1 : m - (s + 1) = m - s - 1 := by omega
            have e2 : m - s - 1 + 1 = m - s := by omega
            rw [e1, e2]
            have hs0 : Nat.fib (m - s) = Nat.fib (m - s - 2) + Nat.fib (m - s - 1) :=
              fib_step_sub (m - s) (by omega)
            have hmo : Nat.fib (m - s - 2) ≤ Nat.fib (m - s - 1) := Nat.fib_mono (by omega)
            exact (min_eq_right (by omega)).symm
        · have hmeq : m = s + 2 := by omega
          simp only [hsm1, ↓reduceIte]
          have e2 : m - s = 2 := by omega
          rw [e2, Nat.fib_two, fib_small.2.2.2.1]
          by_cases hd0 : d = 0
          · subst hd0; exact seqA_one
          · have hmin : min (1 + d) 2 = 2 := by omega
            rw [hmin]; exact seqA_init.1
      · have hsm1 : ¬ s + 1 + 2 ≤ m := by omega
        simp only [hsm, hsm1, ↓reduceIte, seqA_one]

/-- Slowness of every iterate `a^[r]` (`r >= 1`): consecutive values differ by `0` or `1`. -/
theorem iterA_slow (r n : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n) :
    iterA r (n + 1) = iterA r n ∨ iterA r (n + 1) = iterA r n + 1 := by
  induction r with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0; exact seqA_slow n hn
    · have hpos : ∀ k : ℕ, 1 ≤ iterA k n := by
        intro k
        induction k with
        | zero => exact hn
        | succ j ihj => exact (seqA_pos_le ihj).1
      rcases ih (by omega) with heq | hsucc
      · left; simp only [iterA, heq]
      · simp only [iterA, hsucc]
        exact seqA_slow (iterA s n) (hpos s)

private lemma iterA_mono (r : ℕ) {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    iterA r x ≤ iterA r y := by
  induction r with
  | zero => exact hxy
  | succ s ih =>
    have hpos : 1 ≤ iterA s x := by
      clear ih hxy
      induction s with
      | zero => exact hx
      | succ j ihj => exact (seqA_pos_le ihj).1
    exact seqA_mono hpos ih

/-- Initial plateau of `a^[r]`: for `r >= 1` and `x >= 1`, `a^[r](x) = 1` iff `x <= F_{r+2}`. -/
theorem iterA_initial_plateau_iff (r x : ℕ) (hr : 1 ≤ r) (hx : 1 ≤ x) :
    iterA r x = 1 ↔ x ≤ Nat.fib (r + 2) := by
  have hat : iterA r (Nat.fib (r + 2)) = 1 := by
    have hp : 1 ≤ Nat.fib (r + 1) := fib_pos_of_pos (by omega)
    have h := iterA_fib_add r (r + 2) 0 hr (by omega) hp
    simp only [add_zero, le_rfl, ↓reduceIte] at h
    rw [h, Nat.add_sub_cancel_left]
    rfl
  have hnext : 2 ≤ r → iterA r (Nat.fib (r + 2) + 1) = 2 := by
    intro hr2
    have h2 : 2 ≤ Nat.fib (r + 1) := fib_ge_two (by omega)
    have h := iterA_fib_add r (r + 2) 1 hr (by omega) h2
    simp only [le_rfl, ↓reduceIte, Nat.add_sub_cancel_left] at h
    exact h
  constructor
  · intro h1
    by_contra hgt
    by_cases hr1 : r = 1
    · subst hr1
      have hge3 : 3 ≤ x := by change ¬ x ≤ 2 at hgt; omega
      have hle := seqA_mono (by omega) hge3
      rw [iterA_one] at h1
      have ha3 := seqA_init.2.1
      omega
    · have h2 := hnext (by omega)
      have hle := iterA_mono r (by omega) (show Nat.fib (r + 2) + 1 ≤ x by omega)
      omega
  · intro hle
    have hge1 : 1 ≤ iterA r x := by
      have h := iterA_mono r (by omega) hx
      rwa [iterA_fixed_one] at h
    have hle1 : iterA r x ≤ 1 := by
      have h := iterA_mono r hx hle
      omega
    omega

/-- Unit-slope ramps of `a^[r]`: for `r >= 1`, `k >= 2`, and `0 <= j <= F_{k-1}`,
`a^[r](F_{k+r} + j) = F_k + j`. -/
theorem iterA_slope (r k j : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) (hj : j ≤ Nat.fib (k - 1)) :
    iterA r (Nat.fib (k + r) + j) = Nat.fib k + j := by
  by_cases hlt : j < Nat.fib (k + r - 1)
  · have h := iterA_fib_add r (k + r) j hr (by omega) hlt
    have hcond : r + 2 ≤ k + r := by omega
    have hstep : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := fib_add_one_eq k (by omega)
    simp only [hcond, ↓reduceIte, Nat.add_sub_cancel_right] at h
    rw [h]
    exact min_eq_left (by omega)
  · -- Only possible when k = 2, r = 1, j = 1: F_3 + 1 = 3, a(3) = 2 = F_2 + 1.
    have hkr : k = 2 ∧ r = 1 ∧ j = 1 := by
      by_contra hne
      have hlt' : Nat.fib (k - 1) < Nat.fib (k + r - 1) := by
        by_cases hk2 : k = 2
        · subst hk2
          have hr2 : 2 ≤ r := by
            by_contra hr1
            have hre : r = 1 := by omega
            subst hre
            change j ≤ 1 at hj
            change ¬ j < 1 at hlt
            omega
          have hge : 2 ≤ Nat.fib (2 + r - 1) := fib_ge_two (by omega)
          change 1 < Nat.fib (2 + r - 1)
          omega
        · exact fib_strict_mono (by omega) (by omega)
      omega
    rcases hkr with ⟨rfl, rfl, rfl⟩
    rw [iterA_one, fib_small.2.2.2.1, Nat.fib_two, seqA_init.2.1]

/-- Exact Fibonacci level sets (plateaus) of every iterate `a^[r]`: for `r >= 1`, `k >= 3`, and
`x >= 1`, `a^[r](x) = F_k` iff `F_{k+r-1} + F_{k-2} <= x <= F_{k+r}` (giving `[L_{k-1}, F_{k+1}]`
at `r = 1`, `[2 F_k, F_{k+2}]` at `r = 2`, and `[3 F_k, F_{k+3}]` at `r = 3`). -/
theorem iterA_plateau_iff (r k x : ℕ) (hr : 1 ≤ r) (hk : 3 ≤ k) (hx : 1 ≤ x) :
    iterA r x = Nat.fib k ↔
      Nat.fib (k + r - 1) + Nat.fib (k - 2) ≤ x ∧ x ≤ Nat.fib (k + r) := by
  set lo := Nat.fib (k + r - 1) + Nat.fib (k - 2)
  set hi := Nat.fib (k + r)
  have hlo_pos : 1 ≤ lo := by
    have := fib_pos_of_pos (n := k + r - 1) (by omega)
    omega
  have hle_ends : lo ≤ hi := by
    have hstep : Nat.fib (k + r) = Nat.fib (k + r - 2) + Nat.fib (k + r - 1) :=
      fib_step_sub (k + r) (by omega)
    have hfm : Nat.fib (k - 2) ≤ Nat.fib (k + r - 2) := Nat.fib_mono (by omega)
    omega
  have hat_lo : iterA r lo = Nat.fib k := by
    have h := iterA_slope r (k - 1) (Nat.fib (k - 2)) hr (by omega) (by
      have e : k - 1 - 1 = k - 2 := by omega
      rw [e])
    have e1 : k - 1 + r = k + r - 1 := by omega
    rw [e1] at h
    have hstep : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := fib_step_sub k (by omega)
    change iterA r (Nat.fib (k + r - 1) + Nat.fib (k - 2)) = Nat.fib k
    rw [h]; omega
  have hat_hi : iterA r hi = Nat.fib k := by
    have h := iterA_slope r k 0 hr (by omega) (Nat.zero_le _)
    simpa only [add_zero] using h
  have hbelow : iterA r (lo - 1) = Nat.fib k - 1 := by
    have hp : 1 ≤ Nat.fib (k - 2) := fib_pos_of_pos (by omega)
    have hrw : lo - 1 = Nat.fib (k + r - 1) + (Nat.fib (k - 2) - 1) := by omega
    rw [hrw]
    have h := iterA_slope r (k - 1) (Nat.fib (k - 2) - 1) hr (by omega) (by
      have e : k - 1 - 1 = k - 2 := by omega
      rw [e]; omega)
    have e1 : k - 1 + r = k + r - 1 := by omega
    rw [e1] at h
    have hstep : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := fib_step_sub k (by omega)
    rw [h]; omega
  have habove : iterA r (hi + 1) = Nat.fib k + 1 := by
    have hp : 1 ≤ Nat.fib (k - 1) := fib_pos_of_pos (by omega)
    exact iterA_slope r k 1 hr (by omega) hp
  constructor
  · intro heq
    constructor
    · by_contra hlt
      have hm := iterA_mono r hx (show x ≤ lo - 1 by omega)
      have hfk : 2 ≤ Nat.fib k := fib_ge_two hk
      omega
    · by_contra hgt
      have hm := iterA_mono r (by omega) (show hi + 1 ≤ x by omega)
      omega
  · rintro ⟨h1, h2⟩
    have hm1 := iterA_mono r hlo_pos h1
    have hm2 := iterA_mono r hx h2
    omega

/-- All five Fibonacci-multiple evaluations `a(c * F_n)` (`c = 1, 2, 3, 4, 5`) recorded by Bala
on OEIS A356988. -/
theorem seqA_fib_multiples (n : ℕ) :
    (2 ≤ n → seqA (Nat.fib n) = Nat.fib (n - 1)) ∧
      (2 ≤ n → seqA (2 * Nat.fib n) = lucas (n - 1)) ∧
      (1 ≤ n → seqA (3 * Nat.fib n) = 2 * Nat.fib n) ∧
      (2 ≤ n → seqA (4 * Nat.fib n) = Nat.fib (n + 2)) ∧
      (2 ≤ n → seqA (5 * Nat.fib n) = 4 * Nat.fib n - Nat.fib (n - 1)) := by
  obtain ⟨_, hf1, hf2, hf3, hf4, hf5, hf6, _⟩ := fib_small
  obtain ⟨ha2, ha3, ha4, ha5, ha6, _⟩ := seqA_init
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hn
    by_cases hn2 : n = 2
    · subst hn2; rfl
    · have h := seqA_slope (n - 1) 0 (by omega) (Nat.zero_le _)
      have e : n - 1 + 1 = n := by omega
      rw [e, add_zero, add_zero] at h
      exact h
  · intro hn
    by_cases hn2 : n = 2
    · subst hn2; rfl
    · -- 2 * F_n = F_{n+1} + F_{n-2}, with F_{n-2} <= F_{n-1}.
      have hs1 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := fib_add_one_eq (n) (by omega)
      have hs0 : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := fib_step_sub n (by omega)
      have hle : Nat.fib (n - 2) ≤ Nat.fib (n - 1) := Nat.fib_mono (by omega)
      have hrw : 2 * Nat.fib n = Nat.fib (n + 1) + Nat.fib (n - 2) := by omega
      have hl : lucas (n - 1) = Nat.fib (n - 2) + Nat.fib n := by
        have h := lucas_eq_fib (n - 1) (by omega)
        have e1 : n - 1 - 1 = n - 2 := by omega
        have e2 : n - 1 + 1 = n := by omega
        rwa [e1, e2] at h
      rw [hrw, seqA_slope n (Nat.fib (n - 2)) (by omega) hle, hl]
      omega
  · intro hn
    by_cases hn1 : n = 1
    · subst hn1; rfl
    · by_cases hn2 : n = 2
      · subst hn2; rfl
      · -- 3 * F_n = F_{n+2} + F_{n-2}, with F_{n-2} <= F_n.
        have hs2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
        have hs1 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := fib_add_one_eq (n) (by omega)
        have hs0 : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := fib_step_sub n (by omega)
        have hle : Nat.fib (n - 2) ≤ Nat.fib n := Nat.fib_mono (by omega)
        have hrw : 3 * Nat.fib n = Nat.fib (n + 2) + Nat.fib (n - 2) := by omega
        rw [hrw, seqA_slope (n + 1) (Nat.fib (n - 2)) (by omega) hle]
        omega
  · intro hn
    by_cases hn2 : n = 2
    · subst hn2; rfl
    · -- 4 * F_n = L_{n+1} + F_{n-3}, plateau of height F_{n+2}.
      have hl : lucas (n + 1) = Nat.fib n + Nat.fib (n + 2) := lucas_add_one_eq n
      have hs2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have hs1 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := fib_add_one_eq (n) (by omega)
      have hs0 : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := fib_step_sub n (by omega)
      have hrw : 4 * Nat.fib n = lucas (n + 1) + Nat.fib (n - 2) := by omega
      have h := seqA_plateau (n + 2) (Nat.fib (n - 2)) (by omega) (by
        have e : n + 2 - 3 = n - 1 := by omega
        rw [e]; exact Nat.fib_mono (by omega))
      rw [hrw]
      exact h
  · intro hn
    by_cases hn2 : n = 2
    · subst hn2; rfl
    · -- 5 * F_n = F_{n+3} + (2 * F_n - F_{n+1}) = F_{n+3} + F_{n-2}, slope of F_{n+2} + F_{n-2}.
      have hs3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
      have hs2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have hs1 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := fib_add_one_eq (n) (by omega)
      have hs0 : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := fib_step_sub n (by omega)
      have hle2 : 2 * Nat.fib (n - 2) ≤ Nat.fib (n + 1) := by
        have := Nat.fib_mono (show n - 2 ≤ n - 1 by omega); omega
      have hrw : 5 * Nat.fib n = Nat.fib (n + 3) + 2 * Nat.fib (n - 2) := by omega
      rw [hrw, seqA_slope (n + 2) (2 * Nat.fib (n - 2)) (by omega) hle2]
      omega

/-- All five Lucas-multiple evaluations `a(c * L_n)` (`c = 1, 2, 3, 4, 5`) recorded by Bala on
OEIS A356988 (with `n >= 1` for `2 * L_n` so `F_{n-1}` is nonnegatively indexed). -/
theorem seqA_lucas_multiples (n : ℕ) :
    seqA (lucas n) = Nat.fib (n + 1) ∧
      (1 ≤ n → seqA (2 * lucas n) = Nat.fib n + 3 * Nat.fib (n - 1)) ∧
      (3 ≤ n → seqA (3 * lucas n) = Nat.fib (n + 3)) ∧
      (3 ≤ n → seqA (4 * lucas n) = Nat.fib (n + 4) - lucas (n - 3)) ∧
      (4 ≤ n → seqA (5 * lucas n) = 11 * Nat.fib (n - 1) + Nat.fib (n - 4)) := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩ := fib_small
  obtain ⟨ha2, _, ha4, _, ha6, _⟩ := seqA_init
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases hn0 : n = 0
    · subst hn0; rfl
    · by_cases hn1 : n = 1
      · subst hn1; rfl
      · have h := seqA_plateau (n + 1) 0 (by omega) (Nat.zero_le _)
        simpa only [Nat.add_sub_cancel, add_zero] using h
  · intro hn
    by_cases hn1 : n = 1
    · subst hn1; rfl
    · by_cases hn2 : n = 2
      · subst hn2; rfl
      · -- 2 * L_n = F_{n+3} + F_{n-3}, slope gives F_{n+2} + F_{n-3} = F_n + 3 * F_{n-1}.
        have hl : lucas n = Nat.fib (n - 1) + Nat.fib (n + 1) := lucas_eq_fib n hn
        have hs3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
          Nat.fib_add_two (n := n + 1)
        have hs2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
        have hs1 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := fib_add_one_eq (n) (by omega)
        have hs0 : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := fib_step_sub n (by omega)
        have hs_1 : Nat.fib (n - 1) = Nat.fib (n - 3) + Nat.fib (n - 2) :=
          fib_sub_step n 1 (by omega)
        have hrw : 2 * lucas n = Nat.fib (n + 3) + Nat.fib (n - 3) := by omega
        rw [hrw, seqA_slope (n + 2) (Nat.fib (n - 3)) (by omega) (Nat.fib_mono (by omega))]
        omega
  · intro hn
    -- 3 * L_n = L_{n+2} + 2 * F_{n-3}, with 2 * F_{n-3} <= F_n for n >= 3 (plateau F_{n+3}).
    have hl : lucas n = Nat.fib (n - 1) + Nat.fib (n + 1) := lucas_eq_fib n (by omega)
    have hl2 : lucas (n + 2) = Nat.fib (n + 1) + Nat.fib (n + 3) :=
      lucas_add_two_eq n
    have hs3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
    have hs2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hs1 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := fib_add_one_eq (n) (by omega)
    have hs0 : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := fib_step_sub n (by omega)
    have hs_1 : Nat.fib (n - 1) = Nat.fib (n - 3) + Nat.fib (n - 2) :=
      fib_sub_step n 1 (by omega)
    have hrw : 3 * lucas n = lucas (n + 2) + (Nat.fib (n - 1) + Nat.fib (n - 3)) := by omega
    have hle3 : Nat.fib (n - 1) + Nat.fib (n - 3) ≤ Nat.fib (n + 3 - 3) := by
      simp only [Nat.add_sub_cancel]
      have := Nat.fib_mono (show n - 3 ≤ n - 2 by omega); omega
    rw [hrw]
    exact seqA_plateau (n + 3) (Nat.fib (n - 1) + Nat.fib (n - 3)) (by omega) hle3
  · intro hn
    -- 4 * L_n = F_{n+4} + (F_{n+2} - L_{n-3}), lying on the slope-1 ramp at F_{n+4}.
    have hl : lucas n = Nat.fib (n - 1) + Nat.fib (n + 1) := lucas_eq_fib n (by omega)
    have hs4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two (n := n + 2)
    have hs3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
    have hs2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hs1 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := fib_add_one_eq (n) (by omega)
    have hs0 : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := fib_step_sub n (by omega)
    have hs_1 : Nat.fib (n - 1) = Nat.fib (n - 3) + Nat.fib (n - 2) :=
      fib_sub_step n 1 (by omega)
    have hlm3 : lucas (n - 3) + Nat.fib (n - 3) = 2 * Nat.fib (n - 2) := by
      by_cases hn3 : n = 3
      · subst hn3; rfl
      · have h := lucas_eq_fib (n - 3) (by omega)
        have e1 : n - 3 - 1 = n - 4 := by omega
        have e2 : n - 3 + 1 = n - 2 := by omega
        rw [e1, e2] at h
        have hs_2 : Nat.fib (n - 2) = Nat.fib (n - 4) + Nat.fib (n - 3) :=
          fib_sub_step n 2 (by omega)
        omega
    have hpos : lucas (n - 3) ≤ Nat.fib (n + 2) := by omega
    have hrw : 4 * lucas n = Nat.fib (n + 4) + (Nat.fib (n + 2) - lucas (n - 3)) := by omega
    have hjle : Nat.fib (n + 2) - lucas (n - 3) ≤ Nat.fib (n + 3 - 1) := Nat.sub_le _ _
    rw [hrw, seqA_slope (n + 3) (Nat.fib (n + 2) - lucas (n - 3)) (by omega) hjle]
    omega
  · intro hn
    -- 5 * L_n = F_{n+5} + (F_{n+1} + F_{n-4}), lying on the slope-1 ramp at F_{n+5}.
    have hl : lucas n = Nat.fib (n - 1) + Nat.fib (n + 1) := lucas_eq_fib n (by omega)
    have hs5 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two (n := n + 3)
    have hs4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two (n := n + 2)
    have hs3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two (n := n + 1)
    have hs2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hs1 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := fib_add_one_eq (n) (by omega)
    have hs0 : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := fib_step_sub n (by omega)
    have hs_1 : Nat.fib (n - 1) = Nat.fib (n - 3) + Nat.fib (n - 2) :=
      fib_sub_step n 1 (by omega)
    have hs_2 : Nat.fib (n - 2) = Nat.fib (n - 4) + Nat.fib (n - 3) :=
      fib_sub_step n 2 (by omega)
    by_cases hn4 : n = 4
    · subst hn4
      have h35 : seqA 35 = 22 := seqA_slope 8 1 (by omega) (by change 1 ≤ 13; omega)
      exact h35
    · have hs_3 : Nat.fib (n - 3) = Nat.fib (n - 5) + Nat.fib (n - 4) :=
        fib_sub_step n 3 (by omega)
      have hle : Nat.fib (n - 5) ≤ Nat.fib (n + 4 - 1) := Nat.fib_mono (by omega)
      have hrw : 5 * lucas n = Nat.fib (n + 5) + Nat.fib (n - 5) := by omega
      rw [hrw, seqA_slope (n + 4) (Nat.fib (n - 5)) (by omega) hle]
      omega

/-- Bala's Lucas-Fibonacci sum and difference identities: for all `n >= 2`,
`a(L_n) + a(F_n) = L_n` and `a(L_n) - a(F_n) = F_n`. -/
theorem seqA_lucas_fib_sum_diff (n : ℕ) (hn : 2 ≤ n) :
    seqA (lucas n) + seqA (Nat.fib n) = lucas n ∧
      seqA (lucas n) - seqA (Nat.fib n) = Nat.fib n := by
  rw [(seqA_lucas_multiples n).1, (seqA_fib_multiples n).1 hn]
  have hl : lucas n = Nat.fib (n - 1) + Nat.fib (n + 1) := lucas_eq_fib n (by omega)
  have hs : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := fib_add_one_eq (n) (by omega)
  omega

/-- Sharp global linear ratio bounds for `n >= 3`: `3 / 5 <= a(n) / n <= 3 / 4` (attained at
`n = 5` with `a(5) = 3` and at `n = 4` with `a(4) = 3`, respectively). -/
theorem seqA_ratio_bounds (n : ℕ) (hn : 3 ≤ n) :
    3 * n ≤ 5 * seqA n ∧ 4 * seqA n ≤ 3 * n := by
  have fib_ratio : ∀ m : ℕ, 4 ≤ m →
      3 * Nat.fib m ≤ 5 * Nat.fib (m - 1) ∧ 4 * Nat.fib m ≤ 3 * (Nat.fib m + Nat.fib (m - 2)) := by
    intro m hm4
    have hs0 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_step_sub m (by omega)
    have hs1 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) :=
      fib_sub_step m 1 (by omega)
    have hle : Nat.fib (m - 3) ≤ Nat.fib (m - 2) := by
      by_cases hm4e : m = 4
      · subst hm4e; exact le_rfl
      · exact Nat.fib_mono (by omega)
    have hle2 : Nat.fib (m - 2) ≤ 2 * Nat.fib (m - 3) := by
      by_cases hm4e : m = 4
      · subst hm4e; change 1 ≤ 2 * 1; omega
      · have hs2 : Nat.fib (m - 2) = Nat.fib (m - 4) + Nat.fib (m - 3) :=
          fib_sub_step m 2 (by omega)
        have h := Nat.fib_mono (show m - 4 ≤ m - 3 by omega)
        omega
    omega
  obtain ⟨m, hm3, hlo, hhi⟩ := exists_fib_band n (by omega)
  have hm4 : 4 ≤ m := by
    by_contra h
    have : m = 3 := by omega
    subst this
    change n < 3 at hhi
    omega
  obtain ⟨hr1, hr2⟩ := fib_ratio m hm4
  set d := n - Nat.fib m
  have hstep1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := fib_add_one_eq (m) (by omega)
  have hstep0 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_step_sub m (by omega)
  have ha : seqA n = min (Nat.fib (m - 1) + d) (Nat.fib m) := by
    have hrw : n = Nat.fib m + d := by omega
    rw [hrw]
    exact seqA_fib_add m d hm3 (by omega)
  have hr1_next : 3 * Nat.fib (m + 1) ≤ 5 * Nat.fib m := (fib_ratio (m + 1) (by omega)).1
  omega

private lemma fib_cassini (m : ℕ) (hm : 1 ≤ m) :
    (Nat.fib (m - 1) : ℤ) ^ 2 + (Nat.fib (m - 1) : ℤ) * (Nat.fib m : ℤ) - (Nat.fib m : ℤ) ^ 2 =
      (-1 : ℤ) ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; rfl
    · have ihk := ih (by omega)
      have hs : (Nat.fib (k + 1) : ℤ) = (Nat.fib (k - 1) : ℤ) + (Nat.fib k : ℤ) := by
        exact_mod_cast fib_add_one_eq (k) (by omega)
      simp only [Nat.add_sub_cancel]
      rw [hs, pow_succ (-1 : ℤ) k, mul_neg_one, ← ihk]
      ring

private lemma lucas_fib_cassini (m : ℕ) :
    5 * (Nat.fib (m + 1) : ℤ) ^ 2 - 5 * (Nat.fib (m + 1) : ℤ) * (lucas m : ℤ) +
      (lucas m : ℤ) ^ 2 = -(-1 : ℤ) ^ m := by
  by_cases hm0 : m = 0
  · subst hm0; rfl
  · have hc := fib_cassini (m + 1) (by omega)
    have hl : (lucas m : ℤ) = (Nat.fib (m - 1) : ℤ) + (Nat.fib (m + 1) : ℤ) := by
      exact_mod_cast lucas_eq_fib m (by omega)
    have hs : (Nat.fib (m + 1) : ℤ) = (Nat.fib (m - 1) : ℤ) + (Nat.fib m : ℤ) := by
      exact_mod_cast fib_add_one_eq (m) (by omega)
    have heq : (Nat.fib (m - 1) : ℤ) = (Nat.fib (m + 1) : ℤ) - (Nat.fib m : ℤ) := by linarith
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub] at hc
    rw [hl, heq]
    have hpow : -(-1 : ℤ) ^ m = (-1 : ℤ) ^ (m + 1) := by rw [pow_succ]; ring
    rw [hpow, ← hc]
    ring

/-- Along the Fibonacci subsequence `F_m`, the ratio `a(F_m) / F_m` converges to the inverse
golden ratio `(sqrt 5 - 1) / 2 = 0.6180339...`. -/
theorem seqA_fib_ratio_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      |(seqA (Nat.fib m) : ℝ) / (Nat.fib m : ℝ) - (Real.sqrt 5 - 1) / 2| < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  refine ⟨max 5 (K + 1), fun m hm => ?_⟩
  have hm5 : 5 ≤ m := le_trans (le_max_left _ _) hm
  have hmK : K + 1 ≤ m := le_trans (le_max_right _ _) hm
  rw [(seqA_fib_multiples m).1 (by omega)]
  have hfm_ge : m ≤ Nat.fib m := fib_ge_self hm5
  have hfm_pos : (0 : ℝ) < (Nat.fib m : ℝ) := by exact_mod_cast (show 0 < Nat.fib m by omega)
  set r : ℝ := (Nat.fib (m - 1) : ℝ) / (Nat.fib m : ℝ)
  set α : ℝ := (Real.sqrt 5 - 1) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hα_pos : 0 < α := by
    have : (1 : ℝ) < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
    simp only [α]; linarith
  have hr_nonneg : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) (le_of_lt hfm_pos)
  have hcass : (Nat.fib (m - 1) : ℝ) ^ 2 + (Nat.fib (m - 1) : ℝ) * (Nat.fib m : ℝ) -
      (Nat.fib m : ℝ) ^ 2 = (-1 : ℝ) ^ m := by
    exact_mod_cast fib_cassini m (by omega)
  have hprod : (r - α) * (r + α + 1) = (-1 : ℝ) ^ m / (Nat.fib m : ℝ) ^ 2 := by
    have hα_eq : α ^ 2 + α = 1 := by simp only [α]; nlinarith [hsq5]
    have hrr : r ^ 2 + r - 1 = (-1 : ℝ) ^ m / (Nat.fib m : ℝ) ^ 2 := by
      have hne : (Nat.fib m : ℝ) ≠ 0 := ne_of_gt hfm_pos
      simp only [r]
      field_simp [hne]
      linarith
    nlinarith
  have habs_prod : |r - α| * (r + α + 1) = 1 / (Nat.fib m : ℝ) ^ 2 := by
    have hpos : 0 < r + α + 1 := by linarith
    calc |r - α| * (r + α + 1)
        = |(r - α) * (r + α + 1)| := by rw [abs_mul, abs_of_pos hpos]
      _ = |(-1 : ℝ) ^ m / (Nat.fib m : ℝ) ^ 2| := by rw [hprod]
      _ = 1 / (Nat.fib m : ℝ) ^ 2 := by
          rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (sq_pos_of_pos hfm_pos)]
  have hle1 : |r - α| ≤ 1 / (Nat.fib m : ℝ) ^ 2 := by nlinarith [abs_nonneg (r - α)]
  have hlt_inv : 1 / (Nat.fib m : ℝ) ^ 2 < ε := by
    have h1 : (1 : ℝ) / ε < (m : ℝ) := by
      have hKm : (K : ℝ) < (m : ℝ) := by exact_mod_cast (show K < m by omega)
      linarith
    have h2 : (m : ℝ) ≤ (Nat.fib m : ℝ) ^ 2 := by
      have hmf : (m : ℝ) ≤ (Nat.fib m : ℝ) := by exact_mod_cast hfm_ge
      have h1f : (1 : ℝ) ≤ (Nat.fib m : ℝ) := by exact_mod_cast (show 1 ≤ Nat.fib m by omega)
      nlinarith
    have h3 : (1 : ℝ) < ε * (Nat.fib m : ℝ) ^ 2 := by
      have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le h1 h2)
      linarith
    exact (div_lt_iff₀ (sq_pos_of_pos hfm_pos)).mpr (by linarith)
  exact lt_of_le_of_lt hle1 hlt_inv

/-- Along the Lucas subsequence `L_m`, the ratio `a(L_m) / L_m` converges to the strictly larger
limit `(5 + sqrt 5) / 10 = phi / sqrt 5 = 0.7236067...`. -/
theorem seqA_lucas_ratio_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      |(seqA (lucas m) : ℝ) / (lucas m : ℝ) - (5 + Real.sqrt 5) / 10| < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  refine ⟨max 5 (K + 1), fun m hm => ?_⟩
  have hm5 : 5 ≤ m := le_trans (le_max_left _ _) hm
  have hmK : K + 1 ≤ m := le_trans (le_max_right _ _) hm
  rw [(seqA_lucas_multiples m).1]
  have hlm_ge : m ≤ lucas m :=
    le_trans (by omega) (le_trans (fib_ge_self (n := m + 1) (by omega)) (lucas_ge_fib_succ m))
  have hlm_pos : (0 : ℝ) < (lucas m : ℝ) := by exact_mod_cast (show 0 < lucas m by omega)
  set s : ℝ := (Nat.fib (m + 1) : ℝ) / (lucas m : ℝ)
  set β : ℝ := (5 + Real.sqrt 5) / 10
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_ge : (3 : ℝ) / 5 ≤ s := by
    have hrb := (seqA_ratio_bounds (lucas m) (by omega)).1
    rw [(seqA_lucas_multiples m).1] at hrb
    have hrb' : (3 : ℝ) * (lucas m : ℝ) ≤ 5 * (Nat.fib (m + 1) : ℝ) := by exact_mod_cast hrb
    exact (div_le_div_iff₀ (by norm_num) hlm_pos).mpr (by linarith)
  have hfactor_ge : (1 : ℝ) ≤ 5 * (s - (1 - β)) := by
    have hsqrt_gt : (2 : ℝ) < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
    simp only [β]
    linarith
  have hcass : 5 * (Nat.fib (m + 1) : ℝ) ^ 2 - 5 * (Nat.fib (m + 1) : ℝ) * (lucas m : ℝ) +
      (lucas m : ℝ) ^ 2 = -(-1 : ℝ) ^ m := by
    exact_mod_cast lucas_fib_cassini m
  have hprod : (s - β) * (5 * (s - (1 - β))) = -(-1 : ℝ) ^ m / (lucas m : ℝ) ^ 2 := by
    have hβ_eq : 5 * β ^ 2 - 5 * β + 1 = 0 := by simp only [β]; nlinarith [hsq5]
    have hss : 5 * s ^ 2 - 5 * s + 1 = -(-1 : ℝ) ^ m / (lucas m : ℝ) ^ 2 := by
      have hne : (lucas m : ℝ) ≠ 0 := ne_of_gt hlm_pos
      simp only [s]
      field_simp [hne]
      linarith
    nlinarith
  have habs_prod : |s - β| * (5 * (s - (1 - β))) = 1 / (lucas m : ℝ) ^ 2 := by
    have hpos : 0 < 5 * (s - (1 - β)) := by linarith
    calc |s - β| * (5 * (s - (1 - β)))
        = |(s - β) * (5 * (s - (1 - β)))| := by rw [abs_mul, abs_of_pos hpos]
      _ = |-(-1 : ℝ) ^ m / (lucas m : ℝ) ^ 2| := by rw [hprod]
      _ = 1 / (lucas m : ℝ) ^ 2 := by
          rw [abs_div, abs_neg, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos (sq_pos_of_pos hlm_pos)]
  have hle1 : |s - β| ≤ 1 / (lucas m : ℝ) ^ 2 := by nlinarith [abs_nonneg (s - β)]
  have hlt_inv : 1 / (lucas m : ℝ) ^ 2 < ε := by
    have h1 : (1 : ℝ) / ε < (m : ℝ) := by
      have hKm : (K : ℝ) < (m : ℝ) := by exact_mod_cast (show K < m by omega)
      linarith
    have h2 : (m : ℝ) ≤ (lucas m : ℝ) ^ 2 := by
      have hml : (m : ℝ) ≤ (lucas m : ℝ) := by exact_mod_cast hlm_ge
      have h1l : (1 : ℝ) ≤ (lucas m : ℝ) := by exact_mod_cast (show 1 ≤ lucas m by omega)
      nlinarith
    have h3 : (1 : ℝ) < ε * (lucas m : ℝ) ^ 2 := by
      have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le h1 h2)
      linarith
    exact (div_lt_iff₀ (sq_pos_of_pos hlm_pos)).mpr (by linarith)
  exact lt_of_le_of_lt hle1 hlt_inv

/-- Non-convergence of `a(n) / n`: the asymptotic quotient oscillates persistently between
`(sqrt 5 - 1) / 2` and `(5 + sqrt 5) / 10` and possesses no single limit as `n -> infinity`. -/
theorem seqA_ratio_nonconvergent :
    ¬ ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(seqA n : ℝ) / (n : ℝ) - c| < ε := by
  rintro ⟨c, hc⟩
  set α : ℝ := (Real.sqrt 5 - 1) / 2
  set β : ℝ := (5 + Real.sqrt 5) / 10
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgap : 0 < (β - α) / 4 := by
    have : Real.sqrt 5 < (5 : ℝ) / 2 := by nlinarith [Real.sqrt_nonneg 5]
    simp only [α, β]
    linarith
  obtain ⟨N, hN⟩ := hc ((β - α) / 4) hgap
  obtain ⟨M1, hM1⟩ := seqA_fib_ratio_limit ((β - α) / 4) hgap
  obtain ⟨M2, hM2⟩ := seqA_lucas_ratio_limit ((β - α) / 4) hgap
  set m := max (max 5 N) (max M1 M2)
  have hm5 : 5 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hmN : N ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm1 : M1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm2 : M2 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hfN : N ≤ Nat.fib m := le_trans hmN (fib_ge_self hm5)
  have hlN : N ≤ lucas m :=
    le_trans hmN (le_trans (by omega)
      (le_trans (fib_ge_self (n := m + 1) (by omega)) (lucas_ge_fib_succ m)))
  have a1 := abs_lt.mp (hN (Nat.fib m) hfN)
  have a2 := abs_lt.mp (hM1 m hm1)
  have b1 := abs_lt.mp (hN (lucas m) hlN)
  have b2 := abs_lt.mp (hM2 m hm2)
  change -((β - α) / 4) < (seqA (Nat.fib m) : ℝ) / (Nat.fib m : ℝ) - α ∧
    (seqA (Nat.fib m) : ℝ) / (Nat.fib m : ℝ) - α < (β - α) / 4 at a2
  change -((β - α) / 4) < (seqA (lucas m) : ℝ) / (lucas m : ℝ) - β ∧
    (seqA (lucas m) : ℝ) / (lucas m : ℝ) - β < (β - α) / 4 at b2
  linarith

/-! ### Section 3: Proof of Peter Bala's Conjecture 1 and full reflection-orbit dynamics -/

/-- Unconditional proof of Conjecture (1) of Peter Bala on OEIS A356988:
`a(n) + a(a(n - a(a(n - a(a(n)))))) = n` for every `n >= 2`. -/
theorem bala_conjecture_one (n : ℕ) (hn : 2 ≤ n) :
    seqA n + seqA (seqA (n - seqA (seqA (n - seqA (seqA n))))) = n := by
  obtain ⟨_, hf1, hf2, hf3, hf4, hf5, _, _⟩ := fib_small
  obtain ⟨ha2, ha3, ha4, ha5, ha6, ha7⟩ := seqA_init
  obtain ⟨m, hm3, hlo, hhi⟩ := exists_fib_band n hn
  by_cases hm5 : m ≤ 5
  · have hn7 : n ≤ 7 := by
      have hle : Nat.fib (m + 1) ≤ Nat.fib 6 := Nat.fib_mono (by omega)
      have hf6 := fib_small.2.2.2.2.2.2.1
      omega
    rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hm6 : 6 ≤ m := by omega
    set d := n - Nat.fib m
    have hs1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := fib_add_one_eq (m) (by omega)
    have hs0 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_step_sub m (by omega)
    have hs_1 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) :=
      fib_sub_step m 1 (by omega)
    have hs_2 : Nat.fib (m - 2) = Nat.fib (m - 4) + Nat.fib (m - 3) :=
      fib_sub_step m 2 (by omega)
    have hs_3 : Nat.fib (m - 3) = Nat.fib (m - 5) + Nat.fib (m - 4) :=
      fib_sub_step m 3 (by omega)
    have hn_eq : n = Nat.fib m + d := by omega
    have hd_lt : d < Nat.fib (m - 1) := by omega
    have han : seqA n = min (Nat.fib (m - 1) + d) (Nat.fib m) := by
      rw [hn_eq]; exact seqA_fib_add m d hm3 hd_lt
    have ha2n : seqA (seqA n) = min (Nat.fib (m - 2) + d) (Nat.fib (m - 1)) := by
      rw [← iterA_two, hn_eq, iterA_fib_add 2 m d (by omega) hm3 hd_lt]
      have hc : 2 + 2 ≤ m := by omega
      have e : m - 2 + 1 = m - 1 := by omega
      simp only [hc, ↓reduceIte, e]
    -- n - a^[2](n) = F_{m-1} + (d - F_{m-3}), with d - F_{m-3} < F_{m-2}.
    set e := d - Nat.fib (m - 3)
    have ht1 : n - seqA (seqA n) = Nat.fib (m - 1) + e := by omega
    have ha2_t1 : seqA (seqA (n - seqA (seqA n))) =
        min (Nat.fib (m - 3) + e) (Nat.fib (m - 2)) := by
      have e0 : m - 1 - 1 = m - 2 := by omega
      rw [ht1, ← iterA_two, iterA_fib_add 2 (m - 1) e (by omega) (by omega) (by rw [e0]; omega)]
      have hc : 2 + 2 ≤ m - 1 := by omega
      have e1 : m - 1 - 2 = m - 3 := by omega
      simp only [hc, ↓reduceIte, e1]
      have e2 : m - 3 + 1 = m - 2 := by omega
      rw [e2]
    set t2 := n - seqA (seqA (n - seqA (seqA n)))
    by_cases hslope : d ≤ Nat.fib (m - 2)
    · -- Slope regime: t2 in [2 * F_{m-2}, F_m] gives a^[2](t2) = F_{m-2}.
      have ht2_bounds : Nat.fib (m - 2 + 2 - 1) + Nat.fib (m - 2 - 2) ≤ t2 ∧
          t2 ≤ Nat.fib (m - 2 + 2) := by
        have e1 : m - 2 + 2 - 1 = m - 1 := by omega
        have e2 : m - 2 - 2 = m - 4 := by omega
        have e3 : m - 2 + 2 = m := by omega
        rw [e1, e2, e3]
        omega
      have ha2_t2 : seqA (seqA t2) = Nat.fib (m - 2) := by
        rw [← iterA_two]
        exact (iterA_plateau_iff 2 (m - 2) t2 (by omega) (by omega) (by omega)).mpr ht2_bounds
      rw [ha2_t2]
      omega
    · -- Plateau regime: t2 = F_m + (d - F_{m-2}) lies on the second-iterate unit-slope ramp,
      -- so a^[2](t2) = F_{m-2} + (d - F_{m-2}) = d = n - F_m = n - a(n).
      have ht2_eq : t2 = Nat.fib (m - 2 + 2) + (d - Nat.fib (m - 2)) := by
        have e1 : m - 2 + 2 = m := by omega
        rw [e1]
        omega
      have ha2_t2 : seqA (seqA t2) = Nat.fib (m - 2) + (d - Nat.fib (m - 2)) := by
        rw [← iterA_two, ht2_eq]
        exact iterA_slope 2 (m - 2) (d - Nat.fib (m - 2)) (by omega) (by omega) (by
          have e1 : m - 2 - 1 = m - 3 := by omega
          rw [e1]; omega)
      rw [ha2_t2]
      omega

/-- Same-index autonomous functional equation: for every `n >= 2`,
`a(n) = n - a(a(n - a(a(a(n)))))`, eliminating the predecessor shift in the definition of `a`. -/
theorem seqA_autonomous_rec (n : ℕ) (hn : 2 ≤ n) :
    seqA n = n - seqA (seqA (n - seqA (seqA (seqA n)))) := by
  obtain ⟨ha2, ha3, ha4, ha5, ha6, ha7⟩ := seqA_init
  obtain ⟨m, hm3, hlo, hhi⟩ := exists_fib_band n hn
  by_cases hm5 : m ≤ 5
  · have hn7 : n ≤ 7 := by
      have hle : Nat.fib (m + 1) ≤ Nat.fib 6 := Nat.fib_mono (by omega)
      have hf6 := fib_small.2.2.2.2.2.2.1
      omega
    rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hm6 : 6 ≤ m := by omega
    set d := n - Nat.fib m
    have hs1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := fib_add_one_eq (m) (by omega)
    have hs0 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_step_sub m (by omega)
    have hs_1 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) :=
      fib_sub_step m 1 (by omega)
    have hs_2 : Nat.fib (m - 2) = Nat.fib (m - 4) + Nat.fib (m - 3) :=
      fib_sub_step m 2 (by omega)
    have hn_eq : n = Nat.fib m + d := by omega
    have hd_lt : d < Nat.fib (m - 1) := by omega
    have han : seqA n = min (Nat.fib (m - 1) + d) (Nat.fib m) := by
      rw [hn_eq]; exact seqA_fib_add m d hm3 hd_lt
    have ha3n : seqA (seqA (seqA n)) = min (Nat.fib (m - 3) + d) (Nat.fib (m - 2)) := by
      rw [← iterA_three, hn_eq, iterA_fib_add 3 m d (by omega) hm3 hd_lt]
      have hc : 3 + 2 ≤ m := by omega
      have e : m - 3 + 1 = m - 2 := by omega
      simp only [hc, ↓reduceIte, e]
    set u := n - seqA (seqA (seqA n))
    by_cases hslope : d ≤ Nat.fib (m - 2)
    · have hu_bounds : Nat.fib (m - 2 + 2 - 1) + Nat.fib (m - 2 - 2) ≤ u ∧
          u ≤ Nat.fib (m - 2 + 2) := by
        have e1 : m - 2 + 2 - 1 = m - 1 := by omega
        have e2 : m - 2 - 2 = m - 4 := by omega
        have e3 : m - 2 + 2 = m := by omega
        rw [e1, e2, e3]
        omega
      have ha2u : seqA (seqA u) = Nat.fib (m - 2) := by
        rw [← iterA_two]
        exact (iterA_plateau_iff 2 (m - 2) u (by omega) (by omega) (by omega)).mpr hu_bounds
      rw [ha2u]
      omega
    · have hu_eq : u = Nat.fib (m - 2 + 2) + (d - Nat.fib (m - 2)) := by
        have e1 : m - 2 + 2 = m := by omega
        rw [e1]
        omega
      have ha2u : seqA (seqA u) = Nat.fib (m - 2) + (d - Nat.fib (m - 2)) := by
        rw [← iterA_two, hu_eq]
        exact iterA_slope 2 (m - 2) (d - Nat.fib (m - 2)) (by omega) (by omega) (by
          have e1 : m - 2 - 1 = m - 3 := by omega
          rw [e1]; omega)
      rw [ha2u]
      omega

/-- Universal period-2 attractor of the reflection map `T_n(x) = n - a(a(x))`: for every `n >= 2`
and every `j >= 1`, `T_n^(2j + 1)(n) = a(n)` and `T_n^(2j + 2)(n) = n - a^[3](n)`. -/
theorem reflectOrbit_two_cycle (n j : ℕ) (hn : 2 ≤ n) (hj : 1 ≤ j) :
    reflectOrbit n (2 * j + 1) = seqA n ∧ reflectOrbit n (2 * j + 2) = n - iterA 3 n := by
  induction j with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0
      have h3 : reflectOrbit n 3 = seqA n := by
        simp only [reflectOrbit, reflectStep]
        have h := bala_conjecture_one n hn
        omega
      refine ⟨h3, ?_⟩
      change reflectStep n (reflectOrbit n 3) = n - iterA 3 n
      rw [h3, reflectStep, iterA_three]
    · obtain ⟨_, h2⟩ := ih (by omega)
      have hodd : reflectOrbit n (2 * (i + 1) + 1) = seqA n := by
        have hrw : 2 * (i + 1) + 1 = (2 * i + 2) + 1 := by omega
        rw [hrw, reflectOrbit, h2, reflectStep, iterA_three, ← seqA_autonomous_rec n hn]
      refine ⟨hodd, ?_⟩
      have hrw : 2 * (i + 1) + 2 = (2 * (i + 1) + 1) + 1 := by omega
      rw [hrw, reflectOrbit, hodd, reflectStep, iterA_three]

/-- Infinite even-depth generalization of Peter Bala's Conjecture (1): for every `n >= 2` and every
`j >= 1`, `a(n) + a^[2](T_n^(2j)(n)) = n` (with `j = 1` recovering Conjecture (1)). -/
theorem bala_conjecture_one_even_depth (n j : ℕ) (hn : 2 ≤ n) (hj : 1 ≤ j) :
    seqA n + iterA 2 (reflectOrbit n (2 * j)) = n := by
  have hodd := (reflectOrbit_two_cycle n j hn hj).1
  rw [reflectOrbit, reflectStep] at hodd
  rw [iterA_two]
  have hb : seqA (seqA (reflectOrbit n (2 * j))) ≤ n := by
    by_cases h0 : reflectOrbit n (2 * j) = 0
    · rw [h0, seqA_zero, seqA_zero]; omega
    · have b1 := seqA_pos_le (n := reflectOrbit n (2 * j)) (by omega)
      have b2 := seqA_pos_le (n := seqA (reflectOrbit n (2 * j))) b1.1
      have hle : reflectOrbit n (2 * j) ≤ n := by
        cases hq : 2 * j with
        | zero => omega
        | succ q => rw [reflectOrbit, reflectStep]; omega
      omega
  omega

/-- Exact transient discrepancy before entering the 2-cycle: for `m >= 6` and `0 <= d < F_{m-1}`,
`T_n^2(n) - T_n^4(n) = min(d, F_{m-4}) - min(d - F_{m-3}, F_{m-4})` (in truncated subtraction),
so `T_n^2(n) = T_n^4(n)` iff `d = 0` or `d >= F_{m-2}`. -/
theorem reflectOrbit_transient_gap (m d : ℕ) (hm : 6 ≤ m) (hd : d < Nat.fib (m - 1)) :
    reflectOrbit (Nat.fib m + d) 2 =
      reflectOrbit (Nat.fib m + d) 4 +
        (min d (Nat.fib (m - 4)) - min (d - Nat.fib (m - 3)) (Nat.fib (m - 4))) := by
  set n := Nat.fib m + d
  have hs0 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_step_sub m (by omega)
  have hs_1 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) :=
    fib_sub_step m 1 (by omega)
  have hs_2 : Nat.fib (m - 2) = Nat.fib (m - 4) + Nat.fib (m - 3) :=
    fib_sub_step m 2 (by omega)
  have hp4 : 1 ≤ Nat.fib (m - 4) := fib_pos_of_pos (by omega)
  have ht4 : reflectOrbit n 4 = n - iterA 3 n :=
    (reflectOrbit_two_cycle n 1 (by omega) le_rfl).2
  have ha3 : iterA 3 n = min (Nat.fib (m - 3) + d) (Nat.fib (m - 2)) := by
    rw [iterA_fib_add 3 m d (by omega) (by omega) hd]
    have hc : 3 + 2 ≤ m := by omega
    have e : m - 3 + 1 = m - 2 := by omega
    simp only [hc, ↓reduceIte, e]
  have ha2 : seqA (seqA n) = min (Nat.fib (m - 2) + d) (Nat.fib (m - 1)) := by
    rw [← iterA_two, iterA_fib_add 2 m d (by omega) (by omega) hd]
    have hc : 2 + 2 ≤ m := by omega
    have e : m - 2 + 1 = m - 1 := by omega
    simp only [hc, ↓reduceIte, e]
  have ht1 : n - seqA (seqA n) = Nat.fib (m - 1) + (d - Nat.fib (m - 3)) := by omega
  have ha2_t1 : seqA (seqA (n - seqA (seqA n))) =
      min (Nat.fib (m - 3) + (d - Nat.fib (m - 3))) (Nat.fib (m - 2)) := by
    have e0 : m - 1 - 1 = m - 2 := by omega
    rw [ht1, ← iterA_two,
      iterA_fib_add 2 (m - 1) (d - Nat.fib (m - 3)) (by omega) (by omega) (by rw [e0]; omega)]
    have hc : 2 + 2 ≤ m - 1 := by omega
    have e1 : m - 1 - 2 = m - 3 := by omega
    simp only [hc, ↓reduceIte, e1]
    have e2 : m - 3 + 1 = m - 2 := by omega
    rw [e2]
  have ht2 : reflectOrbit n 2 = n - seqA (seqA (n - seqA (seqA n))) := rfl
  rw [ht2, ht4, ha2_t1, ha3]
  omega

/-- Complete classification of `a(n) + a^[2](T_n^q(n)) = n` at the remaining depths `q = 0`,
`q = 1`, and `q = 2j + 1` (`j >= 1`): Fibonacci numbers at `q = 0`, Lucas numbers at `q = 1`, and
`{2} union U_{m >= 4} [F_m + F_{m-4}, L_{m-1}]` at every odd depth `2j + 1 >= 3`. -/
theorem reflectOrbit_all_depths_iff (n : ℕ) (hn : 2 ≤ n) :
    (seqA n + iterA 2 (reflectOrbit n 0) = n ↔ ∃ m : ℕ, 3 ≤ m ∧ n = Nat.fib m) ∧
      (seqA n + iterA 2 (reflectOrbit n 1) = n ↔ ∃ k : ℕ, k ≠ 1 ∧ n = lucas k) ∧
      (∀ j : ℕ, 1 ≤ j →
        (seqA n + iterA 2 (reflectOrbit n (2 * j + 1)) = n ↔
          n = 2 ∨ ∃ m : ℕ, 4 ≤ m ∧ Nat.fib m + Nat.fib (m - 4) ≤ n ∧ n ≤ lucas (m - 1))) := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, _, _⟩ := fib_small
  obtain ⟨ha2, ha3, ha4, ha5, _, _⟩ := seqA_init
  obtain ⟨m, hm3, hlo, hhi⟩ := exists_fib_band n hn
  set d := n - Nat.fib m
  have hs1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := fib_add_one_eq (m) (by omega)
  have hs0 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_step_sub m (by omega)
  have hn_eq : n = Nat.fib m + d := by omega
  have hd_lt : d < Nat.fib (m - 1) := by omega
  have han : seqA n = min (Nat.fib (m - 1) + d) (Nat.fib m) := by
    rw [hn_eq]; exact seqA_fib_add m d hm3 hd_lt
  have ha2n : iterA 2 n =
      if 4 ≤ m then min (Nat.fib (m - 2) + d) (Nat.fib (m - 1)) else 1 := by
    rw [hn_eq, iterA_fib_add 2 m d (by omega) hm3 hd_lt]
    have e : m - 2 + 1 = m - 1 := by omega
    simp only [e]
  refine ⟨?_, ?_, ?_⟩
  · -- Depth q = 0: iff d = 0, i.e. n = F_m (m >= 3).
    simp only [reflectOrbit]
    rw [han, ha2n]
    constructor
    · intro heq
      refine ⟨m, hm3, ?_⟩
      by_cases hm4 : 4 ≤ m
      · have hs1 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) :=
          fib_sub_step m 1 (by omega)
        have hp : 1 ≤ Nat.fib (m - 3) := fib_pos_of_pos (by omega)
        have hp2 : 1 ≤ Nat.fib (m - 2) := fib_pos_of_pos (by omega)
        simp only [hm4, ↓reduceIte] at heq
        have hd0 : d = 0 := by
          by_contra hpos
          have h1 : Nat.fib (m - 1) + 1 ≤ min (Nat.fib (m - 1) + d) (Nat.fib m) :=
            le_min (by omega) (by omega)
          have h2 : Nat.fib (m - 2) + 1 ≤ min (Nat.fib (m - 2) + d) (Nat.fib (m - 1)) :=
            le_min (by omega) (by omega)
          omega
        omega
      · have hm3e : m = 3 := by omega
        subst hm3e
        change 2 ≤ n at hlo; change n < 3 at hhi
        change n = 2; omega
    · rintro ⟨k, hk3, hnk⟩
      have hkm : k = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := fib_strict_mono (by omega) hlt; omega
        · have := Nat.fib_mono (show m + 1 ≤ k by omega); omega
      have hmk : m = k := hkm.symm
      subst hmk
      have hd0 : d = 0 := by omega
      by_cases hm4 : 4 ≤ m
      · simp only [hm4, ↓reduceIte]
        rw [hd0, add_zero, add_zero, min_eq_left (by omega), min_eq_left (Nat.fib_mono (by omega))]
        omega
      · have hm3e : m = 3 := by omega
        subst hm3e
        simp only [show ¬ 4 ≤ 3 by omega, ↓reduceIte]
        rw [hd0, add_zero]
        change min 1 2 + 1 = n
        change n = 2 at hnk
        omega
  · -- Depth q = 1: iff n = 2 = L_0 or d = F_{m-2}, i.e. n = L_{m-1} (m >= 3).
    have hl_band : ∀ k : ℕ, 2 ≤ k → lucas k = Nat.fib (k + 1) + Nat.fib (k - 1) := by
      intro k hk2
      have h := lucas_eq_fib k (by omega)
      omega
    have hiff_d : seqA n + iterA 2 (reflectOrbit n 1) = n ↔
        m = 3 ∨ n = 3 ∨ (4 ≤ m ∧ d = Nat.fib (m - 2)) := by
      by_cases hm3e : m = 3
      · subst hm3e
        change 2 ≤ n at hlo; change n < 3 at hhi
        have hn2 : n = 2 := by omega
        rw [hn2]
        simp only [reflectOrbit, reflectStep, iterA_two, seqA_init.1, true_or]
        rw [seqA_one]; exact iff_of_true rfl trivial
      · by_cases hm4e : m = 4
        · subst hm4e
          change 3 ≤ n at hlo; change n < 5 at hhi
          by_cases hn3 : n = 3
          · rw [hn3]
            change seqA 3 + seqA (seqA (3 - seqA (seqA 3))) = 3 ↔ _
            rw [seqA_init.2.1, seqA_init.1]
            have h32 : seqA (seqA (3 - 1)) = 1 := by
              change seqA (seqA 2) = 1; rw [seqA_init.1]; rfl
            rw [h32]
            exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => rfl⟩
          · have hn4 : n = 4 := by omega
            have hd1 : d = 1 := by change n - 3 = 1; omega
            rw [hn4, hd1]
            change seqA 4 + seqA (seqA (4 - seqA (seqA 4))) = 4 ↔ _
            rw [seqA_init.2.2.1, seqA_init.2.1, seqA_init.1, seqA_one]
            have hf2' : Nat.fib (4 - 2) = 1 := rfl
            rw [hf2']
            exact ⟨fun _ => Or.inr (Or.inr ⟨le_rfl, rfl⟩), fun _ => rfl⟩
        · have hm5 : 5 ≤ m := by omega
          have hs_1 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) :=
            fib_sub_step m 1 (by omega)
          have hs_2 : Nat.fib (m - 2) = Nat.fib (m - 4) + Nat.fib (m - 3) :=
            fib_sub_step m 2 (by omega)
          have hp4 : 1 ≤ Nat.fib (m - 4) := fib_pos_of_pos (by omega)
          have hm4 : 4 ≤ m := by omega
          simp only [hm4, ↓reduceIte] at ha2n
          have ht1 : reflectOrbit n 1 = Nat.fib (m - 1) + (d - Nat.fib (m - 3)) := by
            simp only [reflectOrbit, reflectStep, ← iterA_two, ha2n]; omega
          have ha2_t1 : iterA 2 (reflectOrbit n 1) =
              min (Nat.fib (m - 3) + (d - Nat.fib (m - 3))) (Nat.fib (m - 2)) := by
            have e0 : m - 1 - 1 = m - 2 := by omega
            rw [ht1, iterA_fib_add 2 (m - 1) (d - Nat.fib (m - 3)) (by omega) (by omega)
              (by rw [e0]; omega)]
            have hc : 2 + 2 ≤ m - 1 := by omega
            have e1 : m - 1 - 2 = m - 3 := by omega
            simp only [hc, ↓reduceIte, e1]
            have e2 : m - 3 + 1 = m - 2 := by omega
            rw [e2]
          have hn_ne3 : n ≠ 3 := by
            have : 5 ≤ Nat.fib m := le_trans (show 5 ≤ Nat.fib 5 from le_rfl) (Nat.fib_mono hm5)
            omega
          simp only [show m ≠ 3 by omega, hn_ne3, show 4 ≤ m by omega, true_and, false_or]
          rw [han, ha2_t1]
          omega
    rw [hiff_d]
    constructor
    · rintro (rfl | rfl | ⟨hm4, hdeq⟩)
      · change 2 ≤ n at hlo; change n < 3 at hhi
        exact ⟨0, by omega, by change n = 2; omega⟩
      · exact ⟨2, by omega, rfl⟩
      · refine ⟨m - 1, by omega, ?_⟩
        have hl := hl_band (m - 1) (by omega)
        have e1 : m - 1 + 1 = m := by omega
        have e2 : m - 1 - 1 = m - 2 := by omega
        rw [e1, e2] at hl
        omega
    · rintro ⟨k, hk1, hnk⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hn2 : n = 2 := hnk
        left
        by_contra hne
        have : 3 ≤ Nat.fib m :=
          le_trans (show 3 ≤ Nat.fib 4 from le_rfl) (Nat.fib_mono (show 4 ≤ m by omega))
        omega
      · by_cases hk2e : k = 2
        · subst hk2e
          have hn3 : n = 3 := hnk
          exact Or.inr (Or.inl hn3)
        · have hl := hl_band k (by omega)
          have hlt_k : Nat.fib (k - 1) < Nat.fib k := fib_strict_mono (by omega) (by omega)
          have hs_k : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
          have hkm : m = k + 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := Nat.fib_mono (show m + 1 ≤ k + 1 by omega); omega
            · have := Nat.fib_mono (show k + 2 ≤ m by omega); omega
          subst hkm
          refine Or.inr (Or.inr ⟨by omega, ?_⟩)
          have e : k + 1 - 2 = k - 1 := by omega
          rw [e]; omega
  · -- Odd depths q = 2j + 1 (j >= 1): T_n^(2j+1)(n) = a(n), so a(n) + a^[3](n) = n.
    intro j hj
    rw [(reflectOrbit_two_cycle n j hn hj).1]
    have hit3 : iterA 2 (seqA n) = iterA 3 n := rfl
    rw [hit3]
    have ha3 : iterA 3 n =
        if 5 ≤ m then min (Nat.fib (m - 3) + d) (Nat.fib (m - 2)) else 1 := by
      rw [hn_eq, iterA_fib_add 3 m d (by omega) hm3 hd_lt]
      have e : m - 3 + 1 = m - 2 := by omega
      simp only [e]
    have hiff_d : seqA n + iterA 3 n = n ↔
        n = 2 ∨ (4 ≤ m ∧ Nat.fib (m - 4) ≤ d ∧ d ≤ Nat.fib (m - 2)) := by
      rw [han, ha3]
      by_cases hm4 : m ≤ 4
      · simp only [show ¬ 5 ≤ m by omega, ↓reduceIte]
        by_cases hm3e : m = 3
        · subst hm3e
          change 2 ≤ n at hlo; change n < 3 at hhi
          change min (1 + d) 2 + 1 = n ↔ _
          omega
        · have hm4e : m = 4 := by omega
          subst hm4e
          change 3 ≤ n at hlo; change n < 5 at hhi
          change min (2 + d) 3 + 1 = n ↔ n = 2 ∨ 4 ≤ 4 ∧ 0 ≤ d ∧ d ≤ 1
          omega
      · have hm5 : 5 ≤ m := by omega
        have hs_1 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) :=
          fib_sub_step m 1 (by omega)
        have hs_2 : Nat.fib (m - 2) = Nat.fib (m - 4) + Nat.fib (m - 3) :=
          fib_sub_step m 2 (by omega)
        have hfm5 : 5 ≤ Nat.fib m := by
          have := Nat.fib_mono hm5; omega
        simp only [hm5, ↓reduceIte]
        omega
    rw [hiff_d]
    constructor
    · rintro (h2 | ⟨hm4, hd1, hd2⟩)
      · exact Or.inl h2
      · right
        refine ⟨m, hm4, by omega, ?_⟩
        have hl := lucas_eq_fib (m - 1) (by omega)
        have e1 : m - 1 - 1 = m - 2 := by omega
        have e2 : m - 1 + 1 = m := by omega
        rw [e1, e2] at hl
        omega
    · rintro (h2 | ⟨k, hk4, hk1, hk2⟩)
      · exact Or.inl h2
      · have hlk : lucas (k - 1) = Nat.fib (k - 2) + Nat.fib k := by
          have h := lucas_eq_fib (k - 1) (by omega)
          have e1 : k - 1 - 1 = k - 2 := by omega
          have e2 : k - 1 + 1 = k := by omega
          rwa [e1, e2] at h
        have hlt_k : lucas (k - 1) < Nat.fib (k + 1) := by
          have hs : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k :=
            fib_add_one_eq (k) (by omega)
          have hf : Nat.fib (k - 2) < Nat.fib (k - 1) := fib_strict_mono (by omega) (by omega)
          omega
        have hkm : k = m := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := Nat.fib_mono (show k + 1 ≤ m by omega); omega
          · have := Nat.fib_mono (show m + 1 ≤ k by omega); omega
        subst hkm
        exact Or.inr ⟨hk4, by omega, by omega⟩

/-! ### Section 4: Exact trichotomy of the mirror operator `R_M(y) = a(M - a(M - y))` -/

private lemma coA_level_iff (s u : ℕ) (hs : 4 ≤ s) (hu : 1 ≤ u) :
    u - seqA u = Nat.fib (s - 1) ↔ Nat.fib (s + 1) ≤ u ∧ u ≤ lucas s := by
  have hl : lucas s = Nat.fib (s - 1) + Nat.fib (s + 1) := lucas_eq_fib s (by omega)
  have hs1 : Nat.fib (s + 1) = Nat.fib (s - 1) + Nat.fib s := fib_add_one_eq (s) (by omega)
  have hat_lo : Nat.fib (s + 1) - seqA (Nat.fib (s + 1)) = Nat.fib (s - 1) := by
    have h := seqA_slope s 0 (by omega) (Nat.zero_le _)
    simp only [add_zero] at h
    omega
  have hat_hi : lucas s - seqA (lucas s) = Nat.fib (s - 1) := by
    rw [(seqA_lucas_multiples s).1]
    omega
  have hbelow : (Nat.fib (s + 1) - 1) - seqA (Nat.fib (s + 1) - 1) < Nat.fib (s - 1) := by
    have hl1 : lucas (s - 1) = Nat.fib (s - 2) + Nat.fib s := by
      have h := lucas_eq_fib (s - 1) (by omega)
      have e1 : s - 1 - 1 = s - 2 := by omega
      have e2 : s - 1 + 1 = s := by omega
      rwa [e1, e2] at h
    have hs_1 : Nat.fib (s - 1) = Nat.fib (s - 3) + Nat.fib (s - 2) :=
      fib_sub_step s 1 (by omega)
    have hp : 1 ≤ Nat.fib (s - 3) := fib_pos_of_pos (by omega)
    have hrw : Nat.fib (s + 1) - 1 = lucas (s - 1) + (Nat.fib (s - 3) - 1) := by omega
    have ha : seqA (Nat.fib (s + 1) - 1) = Nat.fib s := by
      rw [hrw]
      exact seqA_plateau s (Nat.fib (s - 3) - 1) (by omega) (by omega)
    omega
  have habove : Nat.fib (s - 1) < (lucas s + 1) - seqA (lucas s + 1) := by
    have hp : 1 ≤ Nat.fib (s - 2) := fib_pos_of_pos (by omega)
    have ha : seqA (lucas s + 1) = Nat.fib (s + 1) := by
      have h := seqA_plateau (s + 1) 1 (by omega) (by
        have e : s + 1 - 3 = s - 2 := by omega
        rw [e]; omega)
      simpa only [Nat.add_sub_cancel] using h
    omega
  constructor
  · intro heq
    constructor
    · by_contra hlt
      have hpos : 1 ≤ Nat.fib (s + 1) - 1 := by
        have := fib_ge_two (n := s + 1) (by omega); omega
      have hm := coA_mono hu (show u ≤ Nat.fib (s + 1) - 1 by omega)
      omega
    · by_contra hgt
      have hm := coA_mono (by omega) (show lucas s + 1 ≤ u by omega)
      omega
  · rintro ⟨h1, h2⟩
    have hpos : 1 ≤ Nat.fib (s + 1) := fib_pos_of_pos (by omega)
    have hm1 := coA_mono hpos h1
    have hm2 := coA_mono hu h2
    omega

private lemma seqA_interior_trichotomy (t y w : ℕ) (ht : 4 ≤ t)
    (hlo : Nat.fib t < y) (hhi : y < Nat.fib (t + 1)) (hw : 1 ≤ w) :
    (seqA w < y ↔ w < y + Nat.fib (t - 1)) ∧
      (seqA w = y ↔ w = y + Nat.fib (t - 1)) ∧
      (y < seqA w ↔ y + Nat.fib (t - 1) < w) := by
  have hs1 : Nat.fib (t + 1) = Nat.fib (t - 1) + Nat.fib t := fib_add_one_eq (t) (by omega)
  set w0 := y + Nat.fib (t - 1)
  have hat : seqA w0 = y := by
    have hrw : w0 = Nat.fib (t + 1) + (y - Nat.fib t) := by omega
    rw [hrw, seqA_slope t (y - Nat.fib t) (by omega) (by omega)]
    omega
  have hbelow : seqA (w0 - 1) = y - 1 := by
    have hrw : w0 - 1 = Nat.fib (t + 1) + (y - Nat.fib t - 1) := by omega
    rw [hrw, seqA_slope t (y - Nat.fib t - 1) (by omega) (by omega)]
    omega
  have habove : seqA (w0 + 1) = y + 1 := by
    have hrw : w0 + 1 = Nat.fib (t + 1) + (y - Nat.fib t + 1) := by omega
    rw [hrw, seqA_slope t (y - Nat.fib t + 1) (by omega) (by omega)]
    omega
  have hlt_w : ∀ z : ℕ, 1 ≤ z → z < w0 → seqA z < y := by
    intro z hz hzw
    have := seqA_mono hz (show z ≤ w0 - 1 by omega)
    omega
  have hgt_w : ∀ z : ℕ, w0 < z → y < seqA z := by
    intro z hzw
    have := seqA_mono (by omega) (show w0 + 1 ≤ z by omega)
    omega
  refine ⟨⟨fun h => ?_, hlt_w w hw⟩, ⟨fun h => ?_, fun h => h ▸ hat⟩, ⟨fun h => ?_, hgt_w w⟩⟩
  · by_contra hge
    rcases eq_or_lt_of_le (show w0 ≤ w by omega) with rfl | hgt
    · omega
    · have := hgt_w w hgt; omega
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hlt_w w hw hlt; omega
    · have := hgt_w w hgt; omega
  · by_contra hle
    rcases eq_or_lt_of_le (show w ≤ w0 by omega) with rfl | hlt
    · omega
    · have := hlt_w w hw hlt; omega

/-- Exact trichotomy of `R_M(y) = a(M - a(M - y))` at the initial values `y = 1, 2, 3`. -/
theorem mirrorMap_small (M : ℕ) :
    (2 ≤ M → (mirrorMap M 1 = 1 ↔ M ≤ 5) ∧ (5 < M → 1 < mirrorMap M 1)) ∧
      (3 ≤ M → (mirrorMap M 2 < 2 ↔ M = 3) ∧
        (mirrorMap M 2 = 2 ↔ 4 ≤ M ∧ M ≤ 6) ∧ (6 < M → 2 < mirrorMap M 2)) ∧
      (4 ≤ M → (mirrorMap M 3 < 3 ↔ M = 4) ∧
        (mirrorMap M 3 = 3 ↔ 5 ≤ M ∧ M ≤ 10) ∧ (10 < M → 3 < mirrorMap M 3)) := by
  obtain ⟨ha2, ha3, ha4, ha5, ha6, ha7⟩ := seqA_init
  have ha8 : seqA 8 = 5 := seqA_slope 5 0 (by omega) (Nat.zero_le _)
  have co_le1 : ∀ u : ℕ, 1 ≤ u → (u - seqA u ≤ 1 ↔ u ≤ 4) := by
    intro u hu
    constructor
    · intro hle
      by_contra hgt
      have hm := coA_mono (by omega) (show 5 ≤ u by omega)
      omega
    · intro hle
      have hm := coA_mono hu hle
      omega
  have co_le2 : ∀ u : ℕ, 1 ≤ u → (u - seqA u ≤ 2 ↔ u ≤ 7) := by
    intro u hu
    constructor
    · intro hle
      by_contra hgt
      have hm := coA_mono (by omega) (show 8 ≤ u by omega)
      omega
    · intro hle
      have hm := coA_mono hu hle
      omega
  have eq_id : ∀ y : ℕ, y < M → M - seqA (M - y) = y + ((M - y) - seqA (M - y)) := by
    intro y hy
    have hb := seqA_pos_le (n := M - y) (by omega)
    omega
  have w_pos : ∀ y : ℕ, 1 ≤ y → y < M → 1 ≤ M - seqA (M - y) := by
    intro y hy1 hy
    have hb := seqA_pos_le (n := M - y) (by omega)
    omega
  have a_eq1 : ∀ w : ℕ, 1 ≤ w → (seqA w = 1 ↔ w ≤ 2) := by
    intro w hw
    have h := iterA_initial_plateau_iff 1 w le_rfl hw
    simpa only [iterA_one, fib_small.2.2.2.1] using h
  have a_eq2 : ∀ w : ℕ, 1 ≤ w → (seqA w = 2 ↔ w = 3) := by
    intro w hw
    have h := iterA_plateau_iff 1 3 w le_rfl le_rfl hw
    change seqA w = 2 ↔ 2 + 1 ≤ w ∧ w ≤ 3 at h
    omega
  have a_eq3 : ∀ w : ℕ, 1 ≤ w → (seqA w = 3 ↔ 4 ≤ w ∧ w ≤ 5) := by
    intro w hw
    have h := iterA_plateau_iff 1 4 w le_rfl (by omega) hw
    change seqA w = 3 ↔ 3 + 1 ≤ w ∧ w ≤ 5 at h
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hM
    have hiff : mirrorMap M 1 = 1 ↔ M ≤ 5 := by
      rw [mirrorMap, a_eq1 _ (w_pos 1 (by omega) (by omega)), eq_id 1 (by omega)]
      have hc := co_le1 (M - 1) (by omega)
      omega
    refine ⟨hiff, fun hgt => ?_⟩
    have hge1 := (seqA_pos_le (w_pos 1 (by omega) (by omega))).1
    change 1 ≤ mirrorMap M 1 at hge1
    have hne : mirrorMap M 1 ≠ 1 := fun h => by have := hiff.mp h; omega
    omega
  · intro hM
    have hlt : mirrorMap M 2 < 2 ↔ M = 3 := by
      have hge1 := (seqA_pos_le (w_pos 2 (by omega) (by omega))).1
      change 1 ≤ mirrorMap M 2 at hge1
      have h1 : mirrorMap M 2 = 1 ↔ M - seqA (M - 2) ≤ 2 := a_eq1 _ (w_pos 2 (by omega) (by omega))
      rw [eq_id 2 (by omega)] at h1
      constructor
      · intro h
        have hc : (M - 2) - seqA (M - 2) = 0 := by omega
        by_contra hne
        have hm := coA_mono (by omega) (show 2 ≤ M - 2 by omega)
        rw [ha2] at hm; omega
      · rintro rfl; change seqA (3 - seqA 1) < 2; rw [seqA_one, ha2]; omega
    have heq : mirrorMap M 2 = 2 ↔ 4 ≤ M ∧ M ≤ 6 := by
      rw [mirrorMap, a_eq2 _ (w_pos 2 (by omega) (by omega)), eq_id 2 (by omega)]
      have hc := co_le1 (M - 2) (by omega)
      constructor
      · intro h
        have hne3 : M ≠ 3 := by
          rintro rfl
          have h32 : 3 - 2 = 1 := rfl
          rw [h32, seqA_one] at h
          omega
        omega
      · rintro ⟨h1, h2⟩
        have hm := coA_mono (by omega) (show 2 ≤ M - 2 by omega)
        omega
    refine ⟨hlt, heq, fun hgt => by omega⟩
  · intro hM
    have hlt : mirrorMap M 3 < 3 ↔ M = 4 := by
      have hge1 := (seqA_pos_le (w_pos 3 (by omega) (by omega))).1
      change 1 ≤ mirrorMap M 3 at hge1
      have h1 := a_eq1 _ (w_pos 3 (by omega) (by omega))
      have h2 := a_eq2 _ (w_pos 3 (by omega) (by omega))
      have hid := eq_id 3 (by omega)
      constructor
      · intro h
        change seqA (M - seqA (M - 3)) < 3 at h
        have hpos_r := (seqA_pos_le (n := M - seqA (M - 3)) (w_pos 3 (by omega) (by omega))).1
        have hle3 : M - seqA (M - 3) ≤ 3 := by
          rcases (show seqA (M - seqA (M - 3)) = 1 ∨ seqA (M - seqA (M - 3)) = 2 by omega) with
            hr1 | hr2
          · have := h1.mp hr1; omega
          · have := h2.mp hr2; omega
        have hc : (M - 3) - seqA (M - 3) = 0 := by omega
        by_contra hne
        have hm := coA_mono (by omega) (show 2 ≤ M - 3 by omega)
        rw [ha2] at hm; omega
      · rintro rfl; change seqA (4 - seqA 1) < 3; rw [seqA_one, ha3]; omega
    have heq : mirrorMap M 3 = 3 ↔ 5 ≤ M ∧ M ≤ 10 := by
      rw [mirrorMap, a_eq3 _ (w_pos 3 (by omega) (by omega)), eq_id 3 (by omega)]
      have hc := co_le2 (M - 3) (by omega)
      constructor
      · intro h
        have hm : M ≠ 4 := by
          rintro rfl; have : 4 - 3 = 1 := rfl; rw [this, seqA_one] at h; omega
        omega
      · rintro ⟨h1, h2⟩
        have hm := coA_mono (by omega) (show 2 ≤ M - 3 by omega)
        omega
    refine ⟨hlt, heq, fun hgt => by omega⟩

/-- Exact trichotomy of `R_M(F_{t+1})` at every Fibonacci value `F_{t+1}` (`t >= 4`):
`R_M(F_{t+1}) = F_{t+1}` iff `2 * F_{t+1} <= M <= 2 * F_{t+2}`, with `<` below and `>` above. -/
theorem mirrorMap_fib_trichotomy (M t : ℕ) (ht : 4 ≤ t) (hM : Nat.fib (t + 1) < M) :
    (mirrorMap M (Nat.fib (t + 1)) < Nat.fib (t + 1) ↔ M < 2 * Nat.fib (t + 1)) ∧
      (mirrorMap M (Nat.fib (t + 1)) = Nat.fib (t + 1) ↔
        2 * Nat.fib (t + 1) ≤ M ∧ M ≤ 2 * Nat.fib (t + 2)) ∧
      (Nat.fib (t + 1) < mirrorMap M (Nat.fib (t + 1)) ↔ 2 * Nat.fib (t + 2) < M) := by
  set y := Nat.fib (t + 1)
  set u := M - y
  have hu : 1 ≤ u := by omega
  have hbu := seqA_pos_le hu
  set w := M - seqA u
  have hy_pos : 1 ≤ y := fib_pos_of_pos (by omega)
  have hw_eq : w = y + (u - seqA u) := by omega
  have hw : 1 ≤ w := by omega
  have hplat : seqA w = y ↔
      Nat.fib (t + 1) + Nat.fib (t - 1) ≤ w ∧ w ≤ Nat.fib (t + 2) := by
    have h := iterA_plateau_iff 1 (t + 1) w le_rfl (by omega) hw
    have e1 : t + 1 + 1 - 1 = t + 1 := by omega
    have e2 : t + 1 - 2 = t - 1 := by omega
    have e3 : t + 1 + 1 = t + 2 := by omega
    simpa only [iterA_one, e1, e2, e3] using h
  have hs2 : Nat.fib (t + 2) = Nat.fib t + Nat.fib (t + 1) := Nat.fib_add_two
  have hlt1 : u - seqA u < Nat.fib (t - 1) ↔ u < Nat.fib (t + 1) := by
    have hc := coA_level_iff t (Nat.fib (t + 1)) (by omega) (fib_pos_of_pos (by omega))
    have hlo_eq : Nat.fib (t + 1) - seqA (Nat.fib (t + 1)) = Nat.fib (t - 1) :=
      hc.mpr ⟨le_rfl, lucas_ge_fib_succ t⟩
    constructor
    · intro h
      by_contra hge
      have hm := coA_mono (fib_pos_of_pos (by omega)) (show Nat.fib (t + 1) ≤ u by omega)
      omega
    · intro h
      by_contra hge
      have hle := coA_mono hu (show u ≤ Nat.fib (t + 1) by omega)
      have heq : u - seqA u = Nat.fib (t - 1) := by omega
      have := (coA_level_iff t u (by omega) hu).mp heq
      omega
  have hgt2 : Nat.fib t < u - seqA u ↔ lucas (t + 1) < u := by
    have hl_pos : 1 ≤ lucas (t + 1) := by
      exact le_trans (fib_pos_of_pos (n := t + 2) (by omega)) (lucas_ge_fib_succ (t + 1))
    have hc := coA_level_iff (t + 1) (lucas (t + 1)) (by omega) hl_pos
    have hhi_eq : lucas (t + 1) - seqA (lucas (t + 1)) = Nat.fib t :=
      hc.mpr ⟨lucas_ge_fib_succ (t + 1), le_rfl⟩
    constructor
    · intro h
      by_contra hle
      have hm := coA_mono hu (show u ≤ lucas (t + 1) by omega)
      omega
    · intro h
      by_contra hle
      have hge := coA_mono hl_pos (show lucas (t + 1) ≤ u by omega)
      have heq : u - seqA u = Nat.fib t := by omega
      have := (coA_level_iff (t + 1) u (by omega) hu).mp heq
      omega
  have hl_t1 : lucas (t + 1) = Nat.fib t + Nat.fib (t + 2) := lucas_add_one_eq t
  have h2f : y + lucas (t + 1) = 2 * Nat.fib (t + 2) := by omega
  have hlt_iff : mirrorMap M y < y ↔ M < 2 * y := by
    change seqA w < y ↔ M < 2 * y
    constructor
    · intro h
      have hnw : w < Nat.fib (t + 1) + Nat.fib (t - 1) := by
        by_contra hge
        have hm := seqA_mono (by omega) (show Nat.fib (t + 1) + Nat.fib (t - 1) ≤ w by omega)
        have hat : seqA (Nat.fib (t + 1) + Nat.fib (t - 1)) = y := by
          have := (iterA_plateau_iff 1 (t + 1) (Nat.fib (t + 1) + Nat.fib (t - 1))
            le_rfl (by omega) (by omega)).mpr
          have e1 : t + 1 + 1 - 1 = t + 1 := by omega
          have e2 : t + 1 - 2 = t - 1 := by omega
          have e3 : t + 1 + 1 = t + 2 := by omega
          simp only [iterA_one, e1, e2, e3] at this
          exact this ⟨le_rfl, by have := Nat.fib_mono (show t - 1 ≤ t by omega); omega⟩
        omega
      have : u < Nat.fib (t + 1) := hlt1.mp (by omega)
      omega
    · intro h
      have hu_lt : u - seqA u < Nat.fib (t - 1) := hlt1.mpr (by omega)
      have hw_lt : w < Nat.fib (t + 1) + Nat.fib (t - 1) := by omega
      by_contra hge
      have hm := seqA_mono hw (show w ≤ Nat.fib (t + 2) by
        have := Nat.fib_mono (show t - 1 ≤ t by omega); omega)
      have hat : seqA (Nat.fib (t + 2)) = y := (seqA_fib_multiples (t + 2)).1 (by omega)
      have heq : seqA w = y := by omega
      have := hplat.mp heq
      omega
  have heq_iff : mirrorMap M y = y ↔ 2 * y ≤ M ∧ M ≤ 2 * Nat.fib (t + 2) := by
    change seqA w = y ↔ 2 * y ≤ M ∧ M ≤ 2 * Nat.fib (t + 2)
    rw [hplat]
    omega
  exact ⟨hlt_iff, heq_iff, by omega⟩

/-- Exact trichotomy of `R_M(y)` for every non-Fibonacci value `F_t < y < F_{t+1}` (`t >= 4`):
`R_M(y) = y` iff `y + F_{t+1} <= M <= y + L_t`, with strict `<` below and `>` above. -/
theorem mirrorMap_interior_trichotomy (M t y : ℕ) (ht : 4 ≤ t)
    (hlo : Nat.fib t < y) (hhi : y < Nat.fib (t + 1)) (hM : y < M) :
    (mirrorMap M y < y ↔ M < y + Nat.fib (t + 1)) ∧
      (mirrorMap M y = y ↔ y + Nat.fib (t + 1) ≤ M ∧ M ≤ y + lucas t) ∧
      (y < mirrorMap M y ↔ y + lucas t < M) := by
  set u := M - y
  have hu : 1 ≤ u := by omega
  have hbu := seqA_pos_le hu
  set w := M - seqA u
  have hw_eq : w = y + (u - seqA u) := by omega
  have hw : 1 ≤ w := by omega
  obtain ⟨tw1, tw2, tw3⟩ := seqA_interior_trichotomy t y w ht hlo hhi hw
  have hlev := coA_level_iff t u (by omega) hu
  have hat_lo : Nat.fib (t + 1) - seqA (Nat.fib (t + 1)) = Nat.fib (t - 1) :=
    (coA_level_iff t (Nat.fib (t + 1)) (by omega) (fib_pos_of_pos (by omega))).mpr
      ⟨le_rfl, lucas_ge_fib_succ t⟩
  have hlt_u : u - seqA u < Nat.fib (t - 1) ↔ u < Nat.fib (t + 1) := by
    constructor
    · intro h
      by_contra hge
      have hm := coA_mono (fib_pos_of_pos (by omega)) (show Nat.fib (t + 1) ≤ u by omega)
      omega
    · intro h
      have hle := coA_mono hu (show u ≤ Nat.fib (t + 1) by omega)
      omega
  have heq_iff : mirrorMap M y = y ↔ y + Nat.fib (t + 1) ≤ M ∧ M ≤ y + lucas t := by
    change seqA w = y ↔ _
    rw [tw2]
    omega
  have hlt_iff : mirrorMap M y < y ↔ M < y + Nat.fib (t + 1) := by
    change seqA w < y ↔ _
    rw [tw1]
    omega
  refine ⟨hlt_iff, heq_iff, ?_⟩
  change y < seqA w ↔ _
  have hfl : Nat.fib (t + 1) ≤ lucas t := lucas_ge_fib_succ t
  rw [tw3]; omega

/-! ### Section 5: Cassini quadratic invariants and the two-parameter golden-ratio dichotomy -/

/-- First Cassini-type quadratic invariant: for every `t >= 1`,
`L_{t-1}^2 - 10 * L_{t-1} * F_{t+2} + 5 * F_{t+2}^2 = 16 * (-1)^t`. -/
theorem lowerQuad_lucas_fib (t : ℕ) (ht : 1 ≤ t) :
    lowerQuad (lucas (t - 1)) (Nat.fib (t + 2)) = 16 * (-1 : ℤ) ^ t := by
  unfold lowerQuad
  have hc := fib_cassini (t + 1) (by omega)
  have hsub : t + 1 - 1 = t := by omega
  rw [hsub] at hc
  have hs2 : (Nat.fib (t + 2) : ℤ) = (Nat.fib t : ℤ) + (Nat.fib (t + 1) : ℤ) := by
    exact_mod_cast Nat.fib_add_two (n := t)
  have hl : (lucas (t - 1) : ℤ) = 3 * (Nat.fib t : ℤ) - (Nat.fib (t + 1) : ℤ) := by
    by_cases ht1 : t = 1
    · subst ht1; rfl
    · have h1 : (lucas (t - 1) : ℤ) = (Nat.fib (t - 2) : ℤ) + (Nat.fib t : ℤ) := by
        have h := lucas_eq_fib (t - 1) (by omega)
        have e1 : t - 1 - 1 = t - 2 := by omega
        have e2 : t - 1 + 1 = t := by omega
        rw [e1, e2] at h
        exact_mod_cast h
      have h2 : (Nat.fib (t + 1) : ℤ) = (Nat.fib (t - 1) : ℤ) + (Nat.fib t : ℤ) := by
        exact_mod_cast fib_add_one_eq (t) (by omega)
      have h3 : (Nat.fib t : ℤ) = (Nat.fib (t - 2) : ℤ) + (Nat.fib (t - 1) : ℤ) := by
        exact_mod_cast fib_step_sub t (by omega)
      linarith
  have hpow : 16 * (-1 : ℤ) ^ t = -16 * (-1 : ℤ) ^ (t + 1) := by rw [pow_succ]; ring
  rw [hl, hs2, hpow, ← hc]
  ring

/-- Second Cassini-type quadratic invariant: for every `t >= 0`, with `D_t = L_t + F_{t+1}`,
`11 * F_{t+2}^2 - 6 * F_{t+2} * D_t - D_t^2 = -16 * (-1)^t`. -/
theorem upperQuad_fib_denom (t : ℕ) :
    upperQuad (Nat.fib (t + 2)) (lucas t + Nat.fib (t + 1)) = -16 * (-1 : ℤ) ^ t := by
  unfold upperQuad
  push_cast
  have hc := fib_cassini (t + 1) (by omega)
  have hsub : t + 1 - 1 = t := by omega
  rw [hsub] at hc
  have hs2 : (Nat.fib (t + 2) : ℤ) = (Nat.fib t : ℤ) + (Nat.fib (t + 1) : ℤ) := by
    exact_mod_cast Nat.fib_add_two (n := t)
  have hl : (lucas t : ℤ) = 2 * (Nat.fib (t + 1) : ℤ) - (Nat.fib t : ℤ) := by
    by_cases ht0 : t = 0
    · subst ht0; rfl
    · have h1 : (lucas t : ℤ) = (Nat.fib (t - 1) : ℤ) + (Nat.fib (t + 1) : ℤ) := by
        exact_mod_cast lucas_eq_fib t (by omega)
      have h2 : (Nat.fib (t + 1) : ℤ) = (Nat.fib (t - 1) : ℤ) + (Nat.fib t : ℤ) := by
        exact_mod_cast fib_add_one_eq (t) (by omega)
      linarith
  have hpow : -16 * (-1 : ℤ) ^ t = 16 * (-1 : ℤ) ^ (t + 1) := by rw [pow_succ]; ring
  rw [hl, hs2, hpow, ← hc]
  ring

private lemma no_int_sq_eq_five_mul_sq (x y : ℤ) (hy : y ≠ 0) : x ^ 2 ≠ 5 * y ^ 2 := by
  have hnat : ∀ b a : ℕ, 1 ≤ b → a ^ 2 ≠ 5 * b ^ 2 := by
    intro b
    induction b using Nat.strong_induction_on with
    | h m ih =>
      intro a hm heq
      have h5a2 : (a ^ 2) % 5 = 0 := by omega
      have h5a : a % 5 = 0 := by
        have hsq : (a ^ 2) % 5 = ((a % 5) * (a % 5)) % 5 := by rw [sq, Nat.mul_mod]
        rcases (show a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4
          by omega) with h | h | h | h | h <;> rw [h] at hsq <;> omega
      set a' := a / 5
      have ha : a = 5 * a' := by omega
      have heq' : m ^ 2 = 5 * a' ^ 2 := by nlinarith
      have h5m2 : (m ^ 2) % 5 = 0 := by omega
      have h5m : m % 5 = 0 := by
        have hsq : (m ^ 2) % 5 = ((m % 5) * (m % 5)) % 5 := by rw [sq, Nat.mul_mod]
        rcases (show m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4
          by omega) with h | h | h | h | h <;> rw [h] at hsq <;> omega
      set m' := m / 5
      have hm_eq : m = 5 * m' := by omega
      have heq'' : a' ^ 2 = 5 * m' ^ 2 := by nlinarith
      exact ih m' (by omega) a' (by omega) heq''
  intro heq
  have habs : x.natAbs ^ 2 = 5 * y.natAbs ^ 2 := by
    have hx : (x.natAbs : ℤ) ^ 2 = x ^ 2 := Int.natAbs_sq x
    have hy2 : (y.natAbs : ℤ) ^ 2 = y ^ 2 := Int.natAbs_sq y
    exact_mod_cast (by linarith : (x.natAbs : ℤ) ^ 2 = 5 * (y.natAbs : ℤ) ^ 2)
  exact hnat y.natAbs x.natAbs (by omega) habs

/-- Non-vanishing of both boundary quadratic forms for every `m >= 1` (by irrationality of
`sqrt 5`). -/
theorem lowerQuad_upperQuad_ne_zero (k m : ℕ) (hm : 1 ≤ m) :
    lowerQuad k m ≠ 0 ∧ upperQuad k m ≠ 0 := by
  have hm0 : (2 * (m : ℤ)) ≠ 0 := by omega
  constructor
  · intro h
    unfold lowerQuad at h
    exact no_int_sq_eq_five_mul_sq (5 * (m : ℤ) - (k : ℤ)) (2 * (m : ℤ)) hm0 (by linarith)
  · intro h
    unfold upperQuad at h
    exact no_int_sq_eq_five_mul_sq (11 * (k : ℤ) - 3 * (m : ℤ)) (2 * (m : ℤ)) hm0 (by linarith)

private lemma neg_one_pow_bounds (t : ℕ) : (-1 : ℤ) ≤ (-1 : ℤ) ^ t ∧ (-1 : ℤ) ^ t ≤ 1 := by
  induction t with
  | zero => simp only [pow_zero]; omega
  | succ k ih => rw [pow_succ]; omega

private lemma lowerQuad_shifted_pos (t : ℕ) (ht : 4 ≤ t) :
    0 < lowerQuad (lucas (t - 1) - 1) (Nat.fib (t + 2)) := by
  have hbase := lowerQuad_lucas_fib t (by omega)
  have hl_pos : 1 ≤ lucas (t - 1) :=
    le_trans (fib_pos_of_pos (n := t - 1 + 1) (by omega)) (lucas_ge_fib_succ (t - 1))
  have hl_lt : lucas (t - 1) < Nat.fib (t + 2) := by
    have hl := lucas_eq_fib (t - 1) (by omega)
    have e1 : t - 1 - 1 = t - 2 := by omega
    have e2 : t - 1 + 1 = t := by omega
    rw [e1, e2] at hl
    have hs2 : Nat.fib (t + 2) = Nat.fib t + Nat.fib (t + 1) := Nat.fib_add_two
    have hf : Nat.fib (t - 2) < Nat.fib (t + 1) := fib_strict_mono (by omega) (by omega)
    omega
  have hf_ge : 8 ≤ Nat.fib (t + 2) := by
    have := Nat.fib_mono (show 6 ≤ t + 2 by omega)
    have hf6 := fib_small.2.2.2.2.2.2.1
    omega
  have hcast : ((lucas (t - 1) - 1 : ℕ) : ℤ) = (lucas (t - 1) : ℤ) - 1 := by omega
  have hpow : (-1 : ℤ) ≤ (-1 : ℤ) ^ t := by
    have := neg_one_pow_bounds t; omega
  unfold lowerQuad at hbase ⊢
  rw [hcast]
  have h1 : (lucas (t - 1) : ℤ) < (Nat.fib (t + 2) : ℤ) := by exact_mod_cast hl_lt
  have h2 : (8 : ℤ) ≤ (Nat.fib (t + 2) : ℤ) := by exact_mod_cast hf_ge
  linarith

private lemma upperQuad_shifted_pos (t : ℕ) (ht : 4 ≤ t) :
    0 < upperQuad (Nat.fib (t + 2) + 1) (lucas t + Nat.fib (t + 1)) := by
  have hbase := upperQuad_fib_denom t
  have hl : lucas t = Nat.fib (t - 1) + Nat.fib (t + 1) := lucas_eq_fib t (by omega)
  have hs2 : Nat.fib (t + 2) = Nat.fib t + Nat.fib (t + 1) := Nat.fib_add_two
  have hs1 : Nat.fib (t + 1) = Nat.fib (t - 1) + Nat.fib t := fib_add_one_eq (t) (by omega)
  have hft : 3 ≤ Nat.fib t := by
    have := Nat.fib_mono ht
    have hf4 := fib_small.2.2.2.2.1
    omega
  have hgap : 6 * (lucas t + Nat.fib (t + 1)) + 90 ≤ 22 * Nat.fib (t + 2) := by omega
  have hpow : (-1 : ℤ) ^ t ≤ 1 := by
    have := neg_one_pow_bounds t; omega
  unfold upperQuad at hbase ⊢
  push_cast at hbase ⊢
  have hgap' : 6 * ((lucas t : ℤ) + (Nat.fib (t + 1) : ℤ)) + 90 ≤
      22 * (Nat.fib (t + 2) : ℤ) := by exact_mod_cast hgap
  linarith

private lemma lowerQuad_slope_lt {k m u v : ℕ} (hkm : k < m) (huv : u < 5 * v)
    (hk : lowerQuad k m < 0) (hu : 0 < lowerQuad u v) :
    u * m < k * v := by
  unfold lowerQuad at hk hu
  have h1 : (5 * (m : ℤ) - (k : ℤ)) ^ 2 < 20 * (m : ℤ) ^ 2 := by linarith
  have h2 : 20 * (v : ℤ) ^ 2 < (5 * (v : ℤ) - (u : ℤ)) ^ 2 := by linarith
  have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
  have hv_pos : (0 : ℤ) < (v : ℤ) := by omega
  have hsq : ((5 * (m : ℤ) - (k : ℤ)) * (v : ℤ)) ^ 2 <
      ((5 * (v : ℤ) - (u : ℤ)) * (m : ℤ)) ^ 2 := by
    have a1 : (5 * (m : ℤ) - (k : ℤ)) ^ 2 * (v : ℤ) ^ 2 < 20 * (m : ℤ) ^ 2 * (v : ℤ) ^ 2 :=
      mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hv_pos)
    have a2 : 20 * (m : ℤ) ^ 2 * (v : ℤ) ^ 2 < (5 * (v : ℤ) - (u : ℤ)) ^ 2 * (m : ℤ) ^ 2 := by
      have := mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hm_pos)
      linarith
    nlinarith
  have hpos2 : 0 < (5 * (v : ℤ) - (u : ℤ)) * (m : ℤ) := by
    have : (0 : ℤ) < 5 * (v : ℤ) - (u : ℤ) := by omega
    exact mul_pos this hm_pos
  have hlin : (5 * (m : ℤ) - (k : ℤ)) * (v : ℤ) < (5 * (v : ℤ) - (u : ℤ)) * (m : ℤ) := by
    nlinarith
  have hout : (u : ℤ) * (m : ℤ) < (k : ℤ) * (v : ℤ) := by linarith
  exact_mod_cast hout

private lemma upperQuad_slope_lt {k m p d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hpd : 3 * d < 11 * p)
    (hk : upperQuad k m < 0) (hp : 0 < upperQuad p d) :
    k * d < p * m := by
  by_cases hkm3 : 11 * k ≤ 3 * m
  · have h1 : 11 * (k * d) ≤ 3 * m * d := by nlinarith
    have h2 : 3 * m * d < 11 * (p * m) := by nlinarith
    omega
  · unfold upperQuad at hk hp
    have h1 : (11 * (k : ℤ) - 3 * (m : ℤ)) ^ 2 < 20 * (m : ℤ) ^ 2 := by linarith
    have h2 : 20 * (d : ℤ) ^ 2 < (11 * (p : ℤ) - 3 * (d : ℤ)) ^ 2 := by linarith
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
    have hsq : ((11 * (k : ℤ) - 3 * (m : ℤ)) * (d : ℤ)) ^ 2 <
        ((11 * (p : ℤ) - 3 * (d : ℤ)) * (m : ℤ)) ^ 2 := by
      have a1 : (11 * (k : ℤ) - 3 * (m : ℤ)) ^ 2 * (d : ℤ) ^ 2 <
          20 * (m : ℤ) ^ 2 * (d : ℤ) ^ 2 :=
        mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hd_pos)
      have a2 : 20 * (m : ℤ) ^ 2 * (d : ℤ) ^ 2 <
          (11 * (p : ℤ) - 3 * (d : ℤ)) ^ 2 * (m : ℤ) ^ 2 := by
        have := mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hm_pos)
        linarith
      nlinarith
    have hpos2 : 0 < (11 * (p : ℤ) - 3 * (d : ℤ)) * (m : ℤ) := by
      have : (0 : ℤ) < 11 * (p : ℤ) - 3 * (d : ℤ) := by omega
      exact mul_pos this hm_pos
    have hlin : (11 * (k : ℤ) - 3 * (m : ℤ)) * (d : ℤ) <
        (11 * (p : ℤ) - 3 * (d : ℤ)) * (m : ℤ) := by nlinarith
    have hout : (k : ℤ) * (d : ℤ) < (p : ℤ) * (m : ℤ) := by linarith
    exact_mod_cast hout

/-- Universal lower one-sided inequality: whenever `1 <= k < m` and `lowerQuad k m < 0`
(i.e. `k / m > 5 - 2 * sqrt 5`), `balaLhs k m n <= balaRhs k m n` for all `n >= 1`. -/
private lemma balaLhs_le_of_lowerQuad_neg {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (hlq : lowerQuad k m < 0) (n : ℕ) (hn : 1 ≤ n) :
    balaLhs k m n ≤ balaRhs k m n := by
  -- Note 13 / 25 < 5 - 2 * sqrt 5, so 13 * m < 25 * k (and in particular m >= 3).
  have h13 : 13 * m < 25 * k := by
    have := lowerQuad_slope_lt hkm (u := 13) (v := 25) (by omega) hlq
      (by unfold lowerQuad; norm_num)
    omega
  set M := m * n
  set K := k * n
  have hKM : K < M := Nat.mul_lt_mul_of_pos_right hkm (by omega)
  have hK1 : 1 ≤ K := Nat.mul_pos (by omega) (by omega)
  have hbK := seqA_pos_le hK1
  set w := M - seqA K
  have hw1 : 1 ≤ w := by omega
  set y := seqA w
  have hby := seqA_pos_le hw1
  have hyM : y < M := by omega
  change y ≤ mirrorMap M y
  by_cases hy1 : y = 1
  · rw [hy1]
    exact (seqA_pos_le (n := M - seqA (M - 1)) (by
      have := seqA_pos_le (n := M - 1) (by omega); omega)).1
  · by_cases hy2 : y = 2
    · rw [hy2]
      by_contra hlt
      have hM3 : M = 3 := ((mirrorMap_small M).2.1 (by omega)).1.mp (by omega)
      have hK2 : K = 2 := by
        have h13M : 13 * M < 25 * K :=
          calc 13 * M = (13 * m) * n := by simp only [M]; ring
            _ < (25 * k) * n := Nat.mul_lt_mul_of_pos_right h13 (by omega)
            _ = 25 * K := by simp only [K]; ring
        omega
      have hw2 : w = 2 := by simp only [w, hM3, hK2, seqA_init.1]
      have : y = 1 := by simp only [y, hw2, seqA_init.1]
      omega
    · by_cases hy3 : y = 3
      · rw [hy3]
        by_contra hlt
        have hM4 : M = 4 := ((mirrorMap_small M).2.2 (by omega)).1.mp (by omega)
        have hw4 : 4 ≤ w := by
          by_contra hw3
          have := seqA_mono hw1 (show w ≤ 3 by omega)
          have := seqA_init.2.1
          omega
        omega
      · obtain ⟨t, ht4, hlo, hhi⟩ := exists_fib_half_open y (by omega)
        have hlt_slope : (lucas (t - 1) - 1) * m < k * Nat.fib (t + 2) := by
          have hl := lucas_eq_fib (t - 1) (by omega)
          have e1 : t - 1 - 1 = t - 2 := by omega
          have e2 : t - 1 + 1 = t := by omega
          rw [e1, e2] at hl
          have hf := Nat.fib_mono (show t ≤ t + 2 by omega)
          have hf2 := Nat.fib_mono (show t - 2 ≤ t + 2 by omega)
          have hfpos := fib_pos_of_pos (n := t + 2) (by omega)
          exact lowerQuad_slope_lt hkm (by omega) hlq (lowerQuad_shifted_pos t ht4)
        have hl_t1 : lucas (t - 1) = Nat.fib (t - 2) + Nat.fib t := by
          have h := lucas_eq_fib (t - 1) (by omega)
          have e1 : t - 1 - 1 = t - 2 := by omega
          have e2 : t - 1 + 1 = t := by omega
          rwa [e1, e2] at h
        have hs2 : Nat.fib (t + 2) = Nat.fib t + Nat.fib (t + 1) := Nat.fib_add_two
        have hs1 : Nat.fib (t + 1) = Nat.fib (t - 1) + Nat.fib t := fib_add_one_eq (t) (by omega)
        have hs0 : Nat.fib t = Nat.fib (t - 2) + Nat.fib (t - 1) := fib_step_sub t (by omega)
        by_cases hyeq : y = Nat.fib (t + 1)
        · rw [hyeq]
          by_contra hlt
          have hM_lt : M < 2 * Nat.fib (t + 1) :=
            ((mirrorMap_fib_trichotomy M t ht4 (by omega)).1).mp (by omega)
          have hw_ge : lucas t ≤ w := by
            have h := (iterA_plateau_iff 1 (t + 1) w le_rfl (by omega) hw1).mp hyeq
            have hl_t := lucas_eq_fib t (by omega)
            have e1 : t + 1 + 1 - 1 = t + 1 := by omega
            have e2 : t + 1 - 2 = t - 1 := by omega
            rw [e1, e2] at h
            omega
          have hl_t := lucas_eq_fib t (by omega)
          have haK_lt : seqA K < Nat.fib t := by omega
          have hK_le : K ≤ lucas (t - 1) - 1 := by
            by_contra hgt
            have hm := seqA_mono (by omega) (show lucas (t - 1) ≤ K by omega)
            have hat := (seqA_lucas_multiples (t - 1)).1
            have e : t - 1 + 1 = t := by omega
            rw [e] at hat
            omega
          have hco : K - seqA K ≤ Nat.fib (t - 2) := by
            have hm := coA_mono hK1 (show K ≤ lucas (t - 1) by omega)
            have hat := (seqA_lucas_multiples (t - 1)).1
            have e : t - 1 + 1 = t := by omega
            rw [e] at hat
            omega
          have hft1 : 2 ≤ Nat.fib (t - 1) := fib_ge_two (by omega)
          have hMK : K + (2 * Nat.fib (t - 1) + 1) ≤ M := by omega
          have hid : Nat.fib (t + 2) = (lucas (t - 1) - 1) + (2 * Nat.fib (t - 1) + 1) := by omega
          have hmul : K * Nat.fib (t + 2) ≤ (lucas (t - 1) - 1) * M :=
            calc K * Nat.fib (t + 2)
                = K * (lucas (t - 1) - 1) + K * (2 * Nat.fib (t - 1) + 1) := by
                  rw [hid, Nat.mul_add]
              _ ≤ K * (lucas (t - 1) - 1) + (lucas (t - 1) - 1) * (M - K) :=
                  Nat.add_le_add_left (Nat.mul_le_mul hK_le (by omega)) _
              _ = (lucas (t - 1) - 1) * (K + (M - K)) := by ring
              _ = (lucas (t - 1) - 1) * M := by rw [Nat.add_sub_of_le (by omega)]
          have hmul' : k * Nat.fib (t + 2) ≤ (lucas (t - 1) - 1) * m := by
            have hmn : (k * Nat.fib (t + 2)) * n ≤ ((lucas (t - 1) - 1) * m) * n :=
              calc (k * Nat.fib (t + 2)) * n = K * Nat.fib (t + 2) := by simp only [K]; ring
                _ ≤ (lucas (t - 1) - 1) * M := hmul
                _ = ((lucas (t - 1) - 1) * m) * n := by simp only [M]; ring
            exact Nat.le_of_mul_le_mul_right hmn (by omega)
          omega
        · have hy_lt : y < Nat.fib (t + 1) := by omega
          by_contra hlt
          have hM_lt : M < y + Nat.fib (t + 1) :=
            ((mirrorMap_interior_trichotomy M t y ht4 hlo hy_lt hyM).1).mp (by omega)
          have hw_eq : w = y + Nat.fib (t - 1) :=
            ((seqA_interior_trichotomy t y w ht4 hlo hy_lt hw1).2.1).mp rfl
          have haK_le : seqA K ≤ Nat.fib t - 1 := by omega
          have hK_le : K ≤ lucas (t - 1) - 1 := by
            by_contra hgt
            have hm := seqA_mono (by omega) (show lucas (t - 1) ≤ K by omega)
            have hat := (seqA_lucas_multiples (t - 1)).1
            have e : t - 1 + 1 = t := by omega
            rw [e] at hat
            omega
          have hco : K - seqA K ≤ Nat.fib (t - 2) := by
            have hm := coA_mono hK1 (show K ≤ lucas (t - 1) by omega)
            have hat := (seqA_lucas_multiples (t - 1)).1
            have e : t - 1 + 1 = t := by omega
            rw [e] at hat
            omega
          have hMK : K + (2 * Nat.fib (t - 1) + 1) ≤ M := by omega
          have hid : Nat.fib (t + 2) = (lucas (t - 1) - 1) + (2 * Nat.fib (t - 1) + 1) := by omega
          have hmul : K * Nat.fib (t + 2) ≤ (lucas (t - 1) - 1) * M :=
            calc K * Nat.fib (t + 2)
                = K * (lucas (t - 1) - 1) + K * (2 * Nat.fib (t - 1) + 1) := by
                  rw [hid, Nat.mul_add]
              _ ≤ K * (lucas (t - 1) - 1) + (lucas (t - 1) - 1) * (M - K) :=
                  Nat.add_le_add_left (Nat.mul_le_mul hK_le (by omega)) _
              _ = (lucas (t - 1) - 1) * (K + (M - K)) := by ring
              _ = (lucas (t - 1) - 1) * M := by rw [Nat.add_sub_of_le (by omega)]
          have hmul' : k * Nat.fib (t + 2) ≤ (lucas (t - 1) - 1) * m := by
            have hmn : (k * Nat.fib (t + 2)) * n ≤ ((lucas (t - 1) - 1) * m) * n :=
              calc (k * Nat.fib (t + 2)) * n = K * Nat.fib (t + 2) := by simp only [K]; ring
                _ ≤ (lucas (t - 1) - 1) * M := hmul
                _ = ((lucas (t - 1) - 1) * m) * n := by simp only [M]; ring
            exact Nat.le_of_mul_le_mul_right hmn (by omega)
          omega

/-- Universal upper one-sided inequality: whenever `1 <= k < m` and `upperQuad k m < 0`
(i.e. `k / m < (3 + 2 * sqrt 5) / 11`), `balaRhs k m n <= balaLhs k m n` for all `n >= 1`. -/
private lemma balaRhs_le_of_upperQuad_neg {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (huq : upperQuad k m < 0) (n : ℕ) (hn : 1 ≤ n) :
    balaRhs k m n ≤ balaLhs k m n := by
  -- Note (3 + 2 * sqrt 5) / 11 < 17 / 25, so 25 * k < 17 * m.
  have h17 : 25 * k < 17 * m := by
    have := upperQuad_slope_lt (m := m) (p := 17) (d := 25) (by omega) (by omega) (by omega) huq
      (by unfold upperQuad; norm_num)
    omega
  set M := m * n
  set K := k * n
  have hKM : K < M := Nat.mul_lt_mul_of_pos_right hkm (by omega)
  have hK1 : 1 ≤ K := Nat.mul_pos (by omega) (by omega)
  have hbK := seqA_pos_le hK1
  have haK_bound : 4 * seqA K ≤ 3 * K + 1 := by
    by_cases hK1e : K = 1
    · rw [hK1e, seqA_one]
    · by_cases hK2e : K = 2
      · rw [hK2e, seqA_init.1]; omega
      · have := (seqA_ratio_bounds K (by omega)).2; omega
  have h17M : 25 * K < 17 * M :=
    calc 25 * K = (25 * k) * n := by simp only [K]; ring
      _ < (17 * m) * n := Nat.mul_lt_mul_of_pos_right h17 (by omega)
      _ = 17 * M := by simp only [M]; ring
  have hw_lower : 49 * M ≤ 100 * (M - seqA K) + 25 := by omega
  set w := M - seqA K
  have hw1 : 1 ≤ w := by omega
  set y := seqA w
  have hby := seqA_pos_le hw1
  have hyM : y < M := by omega
  change mirrorMap M y ≤ y
  by_cases hy1 : y = 1
  · rw [hy1]
    have hw2 : w ≤ 2 := by
      have h := (iterA_initial_plateau_iff 1 w le_rfl hw1).mp hy1
      change w ≤ 2 at h; exact h
    have hM5 : M ≤ 5 := by omega
    rw [((mirrorMap_small M).1 (by omega)).1.mpr hM5]
  · by_cases hy2 : y = 2
    · rw [hy2]
      have hw3 : w = 3 := by
        have h := (iterA_plateau_iff 1 3 w le_rfl le_rfl hw1).mp hy2
        change 2 + 1 ≤ w ∧ w ≤ 3 at h; omega
      have hM6 : M ≤ 6 := by omega
      by_contra hgt
      rcases eq_or_lt_of_le (show 3 ≤ M by omega) with hM3 | hM4
      · have := ((mirrorMap_small M).2.1 (by omega)).1.mpr hM3.symm; omega
      · have := ((mirrorMap_small M).2.1 (by omega)).2.1.mpr ⟨hM4, hM6⟩; omega
    · by_cases hy3 : y = 3
      · rw [hy3]
        have hw5 : w ≤ 5 := by
          have h := (iterA_plateau_iff 1 4 w le_rfl (by omega) hw1).mp hy3
          change 3 + 1 ≤ w ∧ w ≤ 5 at h; omega
        have hM10 : M ≤ 10 := by omega
        by_contra hgt
        rcases eq_or_lt_of_le (show 4 ≤ M by omega) with hM4 | hM5
        · have := ((mirrorMap_small M).2.2 (by omega)).1.mpr hM4.symm; omega
        · have := ((mirrorMap_small M).2.2 (by omega)).2.1.mpr ⟨hM5, hM10⟩; omega
      · obtain ⟨t, ht4, hlo, hhi⟩ := exists_fib_half_open y (by omega)
        have hl_t : lucas t = Nat.fib (t - 1) + Nat.fib (t + 1) := lucas_eq_fib t (by omega)
        have hs2 : Nat.fib (t + 2) = Nat.fib t + Nat.fib (t + 1) := Nat.fib_add_two
        have hs1 : Nat.fib (t + 1) = Nat.fib (t - 1) + Nat.fib t := fib_add_one_eq (t) (by omega)
        by_cases hyeq : y = Nat.fib (t + 1)
        · rw [hyeq]
          by_contra hgt
          have hM_gt : 2 * Nat.fib (t + 2) < M :=
            ((mirrorMap_fib_trichotomy M t ht4 (by omega)).2.2).mp (by omega)
          have hw_le : w ≤ Nat.fib (t + 2) :=
            ((iterA_plateau_iff 1 (t + 1) w le_rfl (by omega) hw1).mp hyeq).2
          have haK_ge : Nat.fib (t + 2) + 1 ≤ seqA K := by omega
          have hK_ge : Nat.fib (t + 3) + 1 ≤ K := by
            by_contra hlt
            have hm := seqA_mono hK1 (show K ≤ Nat.fib (t + 3) by omega)
            have hat : seqA (Nat.fib (t + 3)) = Nat.fib (t + 2) :=
              (seqA_fib_multiples (t + 3)).1 (by omega)
            omega
          have hs3 : Nat.fib (t + 3) = Nat.fib (t + 1) + Nat.fib (t + 2) :=
            Nat.fib_add_two (n := t + 1)
          have hco : Nat.fib (t + 1) ≤ K - seqA K := by
            have hm := coA_mono (by omega) hK_ge
            have hat : seqA (Nat.fib (t + 3) + 1) = Nat.fib (t + 2) + 1 :=
              seqA_slope (t + 2) 1 (by omega) (fib_pos_of_pos (by omega))
            omega
          have hKM_lb : M ≤ K + Nat.fib t := by omega
          omega
        · have hy_lt : y < Nat.fib (t + 1) := by omega
          by_contra hgt
          have hM_gt : y + lucas t < M :=
            ((mirrorMap_interior_trichotomy M t y ht4 hlo hy_lt hyM).2.2).mp (by omega)
          have hw_eq : w = y + Nat.fib (t - 1) :=
            ((seqA_interior_trichotomy t y w ht4 hlo hy_lt hw1).2.1).mp rfl
          have haK_ge : Nat.fib (t + 1) + 1 ≤ seqA K := by omega
          have hK_ge : Nat.fib (t + 2) + 1 ≤ K := by
            by_contra hlt
            have hm := seqA_mono hK1 (show K ≤ Nat.fib (t + 2) by omega)
            have hat : seqA (Nat.fib (t + 2)) = Nat.fib (t + 1) :=
              (seqA_fib_multiples (t + 2)).1 (by omega)
            omega
          have hco : Nat.fib t ≤ K - seqA K := by
            have hm := coA_mono (by omega) hK_ge
            have hat : seqA (Nat.fib (t + 2) + 1) = Nat.fib (t + 1) + 1 :=
              seqA_slope (t + 1) 1 (by omega) (fib_pos_of_pos (by omega))
            omega
          have hw_le : w ≤ lucas t - 1 := by omega
          have hMK : M ≤ K + (2 * Nat.fib (t - 1) - 1) := by
            have hp : 1 ≤ Nat.fib (t - 1) := fib_pos_of_pos (by omega)
            omega
          set D := lucas t + Nat.fib (t + 1)
          have hlt_slope : k * D < (Nat.fib (t + 2) + 1) * m := by
            have hp : 1 ≤ Nat.fib (t - 1) := fib_pos_of_pos (by omega)
            exact upperQuad_slope_lt (by omega) (by omega) (by omega) huq
              (upperQuad_shifted_pos t ht4)
          have hid : D = (Nat.fib (t + 2) + 1) + (2 * Nat.fib (t - 1) - 1) := by
            have hp : 1 ≤ Nat.fib (t - 1) := fib_pos_of_pos (by omega)
            omega
          have hmul : (Nat.fib (t + 2) + 1) * M ≤ K * D :=
            calc (Nat.fib (t + 2) + 1) * M
                = (Nat.fib (t + 2) + 1) * K + (Nat.fib (t + 2) + 1) * (M - K) := by
                  rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
              _ ≤ (Nat.fib (t + 2) + 1) * K + K * (2 * Nat.fib (t - 1) - 1) :=
                  Nat.add_le_add_left (Nat.mul_le_mul hK_ge (by omega)) _
              _ = K * ((Nat.fib (t + 2) + 1) + (2 * Nat.fib (t - 1) - 1)) := by ring
              _ = K * D := by rw [← hid]
          have hmul' : (Nat.fib (t + 2) + 1) * m ≤ k * D := by
            have hmn : ((Nat.fib (t + 2) + 1) * m) * n ≤ (k * D) * n :=
              calc ((Nat.fib (t + 2) + 1) * m) * n = (Nat.fib (t + 2) + 1) * M := by
                    simp only [M]; ring
                _ ≤ K * D := hmul
                _ = (k * D) * n := by simp only [K]; ring
            exact Nat.le_of_mul_le_mul_right hmn (by omega)
          omega

/-- Unbounded excess construction in the subcritical regime `lowerQuad k m >= 0`. -/
private lemma subcritical_unbounded {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (hq : 0 ≤ lowerQuad k m) (N B : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ balaRhs k m n + B ≤ balaLhs k m n := by
  have hq_ne := (lowerQuad_upperQuad_ne_zero k m (by omega)).1
  have hq_pos : 1 ≤ lowerQuad k m := by omega
  set C := m + B + 1
  -- Pick t >= 8 large enough that F_{t+2} > 10 * m^2 * C + 16 * m^2 and F_{t-3} > m * N + m + C.
  obtain ⟨T, hT1, hT2, hT3⟩ : ∃ T : ℕ, 8 ≤ T ∧
      10 * m ^ 2 * C + 16 * m ^ 2 + 1 ≤ T ∧ m * (N + 1) + m + C + 5 ≤ T :=
    ⟨max 8 (max (10 * m ^ 2 * C + 16 * m ^ 2 + 1) (m * (N + 1) + m + C + 5)),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have ht3_ge : T - 3 ≤ Nat.fib (T - 3) := fib_ge_self (by omega)
  have hf_ge : T ≤ Nat.fib (T + 2) := le_trans (by omega) (fib_ge_self (n := T + 2) (by omega))
  have hgap : k * Nat.fib (T + 2) + m * C ≤ m * lucas (T - 1) := by
    have h1 : 20 * (m : ℤ) ^ 2 + 1 ≤ (5 * (m : ℤ) - (k : ℤ)) ^ 2 := by
      unfold lowerQuad at hq_pos; linarith
    have h2 : (5 * (Nat.fib (T + 2) : ℤ) - (lucas (T - 1) : ℤ)) ^ 2 ≤
        20 * (Nat.fib (T + 2) : ℤ) ^ 2 + 16 := by
      have hc := lowerQuad_lucas_fib T (by omega)
      have hp : (-1 : ℤ) ^ T ≤ 1 := (neg_one_pow_bounds T).2
      unfold lowerQuad at hc; linarith
    have hUV_nat : 0 < lucas (T - 1) ∧ lucas (T - 1) < Nat.fib (T + 2) := by
      have hl := lucas_eq_fib (T - 1) (by omega)
      have e1 : T - 1 - 1 = T - 2 := by omega
      have e2 : T - 1 + 1 = T := by omega
      rw [e1, e2] at hl
      have hs2 : Nat.fib (T + 2) = Nat.fib T + Nat.fib (T + 1) := Nat.fib_add_two
      have hf := fib_strict_mono (a := T - 2) (b := T + 1) (by omega) (by omega)
      have hp := fib_pos_of_pos (n := T) (by omega)
      omega
    have hV_lb : 10 * (m : ℤ) ^ 2 * (C : ℤ) + 16 * (m : ℤ) ^ 2 < (Nat.fib (T + 2) : ℤ) := by
      exact_mod_cast (show 10 * m ^ 2 * C + 16 * m ^ 2 < Nat.fib (T + 2) by omega)
    have hU_pos : (0 : ℤ) < (lucas (T - 1) : ℤ) := by exact_mod_cast hUV_nat.1
    have hU_lt : (lucas (T - 1) : ℤ) < (Nat.fib (T + 2) : ℤ) := by exact_mod_cast hUV_nat.2
    set V : ℤ := (Nat.fib (T + 2) : ℤ)
    set U : ℤ := (lucas (T - 1) : ℤ)
    set X : ℤ := (5 * (m : ℤ) - (k : ℤ)) * V
    set Y : ℤ := (5 * V - U) * (m : ℤ)
    have hdiff_sq : V ^ 2 - 16 * (m : ℤ) ^ 2 ≤ X ^ 2 - Y ^ 2 := by
      have a1 : (20 * (m : ℤ) ^ 2 + 1) * V ^ 2 ≤ X ^ 2 :=
        by simpa only [X, mul_pow] using mul_le_mul_of_nonneg_right h1 (sq_nonneg V)
      have a2 : Y ^ 2 ≤ (20 * V ^ 2 + 16) * (m : ℤ) ^ 2 :=
        by simpa only [Y, mul_pow] using mul_le_mul_of_nonneg_right h2 (sq_nonneg (m : ℤ))
      linarith
    have hkm' : (0 : ℤ) < (k : ℤ) ∧ (k : ℤ) < (m : ℤ) := ⟨by omega, by omega⟩
    have hmC_nn : (0 : ℤ) ≤ (m : ℤ) * (C : ℤ) := by positivity
    have hV_pos : (0 : ℤ) < V := lt_trans hU_pos hU_lt
    have hXY_pos : 0 < X + Y := by
      have hX : 0 < X := mul_pos (by linarith) hV_pos
      have hY : 0 < Y := mul_pos (by linarith) (by linarith)
      linarith
    have hXY_hi : X + Y ≤ 10 * (m : ℤ) * V := by
      have : 10 * (m : ℤ) * V - (X + Y) = (k : ℤ) * V + (m : ℤ) * U := by simp only [X, Y]; ring
      have hkV : 0 ≤ (k : ℤ) * V := mul_nonneg (by linarith) (le_of_lt hV_pos)
      have hmU : 0 ≤ (m : ℤ) * U := mul_nonneg (by linarith) (le_of_lt hU_pos)
      linarith
    have hprod : ((m : ℤ) * (C : ℤ)) * (X + Y) ≤ (X - Y) * (X + Y) :=
      calc ((m : ℤ) * (C : ℤ)) * (X + Y)
          ≤ ((m : ℤ) * (C : ℤ)) * (10 * (m : ℤ) * V) := mul_le_mul_of_nonneg_left hXY_hi hmC_nn
        _ = (10 * (m : ℤ) ^ 2 * (C : ℤ)) * V := by ring
        _ ≤ (V - 16 * (m : ℤ) ^ 2) * V :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hV_pos)
        _ ≤ V ^ 2 - 16 * (m : ℤ) ^ 2 := by
            have : (1 : ℤ) ≤ V := by linarith
            have : 16 * (m : ℤ) ^ 2 * 1 ≤ 16 * (m : ℤ) ^ 2 * V :=
              mul_le_mul_of_nonneg_left this (by positivity)
            linarith
        _ ≤ X ^ 2 - Y ^ 2 := hdiff_sq
        _ = (X - Y) * (X + Y) := by ring
    have hXY : (m : ℤ) * (C : ℤ) ≤ X - Y := le_of_mul_le_mul_right hprod hXY_pos
    have hXY_eq : X - Y = (m : ℤ) * U - (k : ℤ) * V := by simp only [X, Y]; ring
    have hout : (k : ℤ) * (Nat.fib (T + 2) : ℤ) + (m : ℤ) * (C : ℤ) ≤
        (m : ℤ) * (lucas (T - 1) : ℤ) := by linarith
    exact_mod_cast hout
  set n := Nat.fib (T + 2) / m
  have hn_ge : N ≤ n ∧ 1 ≤ n := by
    have hmul : m * (N + 1) ≤ Nat.fib (T + 2) := by omega
    have hdiv : N + 1 ≤ n := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    omega
  refine ⟨n, hn_ge.1, ?_⟩
  set M := m * n
  set K := k * n
  have hM_hi : M ≤ Nat.fib (T + 2) := Nat.mul_div_le (Nat.fib (T + 2)) m
  have hM_lo : Nat.fib (T + 2) < M + m := by
    have h1 : M + Nat.fib (T + 2) % m = Nat.fib (T + 2) := Nat.div_add_mod (Nat.fib (T + 2)) m
    have h2 := Nat.mod_lt (Nat.fib (T + 2)) (show 0 < m by omega)
    omega
  have hl_T1 : lucas (T - 1) = Nat.fib (T - 2) + Nat.fib T := by
    have h := lucas_eq_fib (T - 1) (by omega)
    have e1 : T - 1 - 1 = T - 2 := by omega
    have e2 : T - 1 + 1 = T := by omega
    rwa [e1, e2] at h
  have hs2 : Nat.fib (T + 2) = Nat.fib T + Nat.fib (T + 1) := Nat.fib_add_two
  have hs1 : Nat.fib (T + 1) = Nat.fib (T - 1) + Nat.fib T := fib_add_one_eq (T) (by omega)
  have hs0 : Nat.fib T = Nat.fib (T - 2) + Nat.fib (T - 1) := fib_step_sub T (by omega)
  have hs_1 : Nat.fib (T - 1) = Nat.fib (T - 3) + Nat.fib (T - 2) :=
    fib_sub_step T 1 (by omega)
  have hC_lt : C < Nat.fib (T - 3) := by omega
  have hmo32 : Nat.fib (T - 3) ≤ Nat.fib (T - 2) := Nat.fib_mono (by omega)
  have hK_le : K ≤ lucas (T - 1) - C := by
    have h1 : m * K ≤ k * Nat.fib (T + 2) :=
      calc m * K = k * M := by simp only [K, M]; ring
        _ ≤ k * Nat.fib (T + 2) := Nat.mul_le_mul_left k hM_hi
    have h2 : m * K ≤ m * (lucas (T - 1) - C) := by
      have hsub : m * (lucas (T - 1) - C) = m * lucas (T - 1) - m * C := Nat.mul_sub m _ _
      omega
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have haK_le : seqA K ≤ Nat.fib T - C := by
    have hm := seqA_mono (Nat.mul_pos (by omega) hn_ge.2) hK_le
    have hrw : lucas (T - 1) - C = Nat.fib T + (Nat.fib (T - 2) - C) := by omega
    have hat : seqA (lucas (T - 1) - C) = Nat.fib (T - 1) + (Nat.fib (T - 2) - C) := by
      rw [hrw]
      have e1 : T - 1 + 1 = T := by omega
      have h := seqA_slope (T - 1) (Nat.fib (T - 2) - C) (by omega) (by
        have e : T - 1 - 1 = T - 2 := by omega
        rw [e]; omega)
      rwa [e1] at h
    have hCle : C ≤ Nat.fib (T - 2) := le_trans (le_of_lt hC_lt) hmo32
    have hsum : Nat.fib (T - 1) + (Nat.fib (T - 2) - C) = Nat.fib T - C := by omega
    rw [hat, hsum] at hm; exact hm
  set w := M - seqA K
  have hw_lo : Nat.fib (T + 1) + (B + 1) ≤ w := by
    have : m + B + 1 = C := rfl; omega
  have hy_lo : Nat.fib T + B + 1 ≤ seqA w := by
    have hm := seqA_mono (by omega) hw_lo
    have hat : seqA (Nat.fib (T + 1) + (B + 1)) = Nat.fib T + (B + 1) :=
      seqA_slope T (B + 1) (by omega) (by have : m + B + 1 = C := rfl; omega)
    rw [hat] at hm; omega
  have hy_hi : seqA w ≤ Nat.fib (T + 1) := by
    have hm := seqA_mono (by omega) (show w ≤ Nat.fib (T + 2) by omega)
    have hat : seqA (Nat.fib (T + 2)) = Nat.fib (T + 1) :=
      (seqA_fib_multiples (T + 2)).1 (by omega)
    omega
  set y := seqA w
  change seqA (M - seqA (M - y)) + B ≤ y
  by_cases hplat : lucas (T - 1) ≤ M - y
  · have ha_my : seqA (M - y) = Nat.fib T := by
      have hrw : M - y = lucas (T - 1) + (M - y - lucas (T - 1)) := by omega
      rw [hrw]
      exact seqA_plateau T (M - y - lucas (T - 1)) (by omega) (by omega)
    rw [ha_my]
    have hrhs : seqA (M - Nat.fib T) ≤ Nat.fib T := by
      have hm := seqA_mono (by omega) (show M - Nat.fib T ≤ Nat.fib (T + 1) by omega)
      have hat : seqA (Nat.fib (T + 1)) = Nat.fib T :=
        (seqA_fib_multiples (T + 1)).1 (by omega)
      omega
    omega
  · -- Here M - y < L_{T-1}, so (M - y) - a(M - y) <= F_{T-2} and M - a(M - y) <= y + F_{T-2}.
    have hco : (M - y) - seqA (M - y) ≤ Nat.fib (T - 2) := by
      have hm := coA_mono (by omega) (show M - y ≤ lucas (T - 1) by omega)
      have hat := (seqA_lucas_multiples (T - 1)).1
      have e : T - 1 + 1 = T := by omega
      rw [e] at hat
      omega
    have hbu := seqA_pos_le (n := M - y) (by omega)
    have hv_le : M - seqA (M - y) ≤ y + Nat.fib (T - 2) := by omega
    by_cases hge_f : Nat.fib (T + 1) ≤ y + Nat.fib (T - 2)
    · have hm := seqA_mono (by omega) hv_le
      set j := y + Nat.fib (T - 2) - Nat.fib (T + 1)
      have hrw : y + Nat.fib (T - 2) = Nat.fib (T + 1) + j := by omega
      have hat : seqA (y + Nat.fib (T - 2)) = Nat.fib T + j := by
        rw [hrw]
        exact seqA_slope T j (by omega) (by omega)
      rw [hat] at hm
      have : m + B + 1 = C := rfl
      omega
    · have hm := seqA_mono (by omega) (show M - seqA (M - y) ≤ Nat.fib (T + 1) by omega)
      have hat : seqA (Nat.fib (T + 1)) = Nat.fib T :=
        (seqA_fib_multiples (T + 1)).1 (by omega)
      omega

/-- Unbounded deficit construction in the supercritical regime `upperQuad k m >= 0`. -/
private lemma supercritical_unbounded {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (hq : 0 ≤ upperQuad k m) (N B : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ balaLhs k m n + B ≤ balaRhs k m n := by
  have hq_ne := (lowerQuad_upperQuad_ne_zero k m (by omega)).2
  have hq_pos : 1 ≤ upperQuad k m := by omega
  have h311 : 3 * m < 11 * k := by
    by_contra hle
    have : upperQuad k m < 0 := by
      unfold upperQuad
      have h1 : 11 * (k : ℤ) ≤ 3 * (m : ℤ) := by omega
      have h2 : (1 : ℤ) ≤ (m : ℤ) := by omega
      have h3 : (0 : ℤ) ≤ (k : ℤ) := by omega
      nlinarith
    omega
  set C := m + B + 1
  obtain ⟨T, hT1, hT2, hT3⟩ : ∃ T : ℕ, 8 ≤ T ∧
      22 * m ^ 2 * C + 176 * m ^ 2 + 1 ≤ T ∧ m * (N + 1) + m + C + 5 ≤ T :=
    ⟨max 8 (max (22 * m ^ 2 * C + 176 * m ^ 2 + 1) (m * (N + 1) + m + C + 5)),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have ht3_ge : T - 3 ≤ Nat.fib (T - 3) := fib_ge_self (by omega)
  set D := lucas T + Nat.fib (T + 1)
  have hl_T : lucas T = Nat.fib (T - 1) + Nat.fib (T + 1) := lucas_eq_fib T (by omega)
  have hs2 : Nat.fib (T + 2) = Nat.fib T + Nat.fib (T + 1) := Nat.fib_add_two
  have hs1 : Nat.fib (T + 1) = Nat.fib (T - 1) + Nat.fib T := fib_add_one_eq (T) (by omega)
  have hs0 : Nat.fib T = Nat.fib (T - 2) + Nat.fib (T - 1) := fib_step_sub T (by omega)
  have hs_1 : Nat.fib (T - 1) = Nat.fib (T - 3) + Nat.fib (T - 2) :=
    fib_sub_step T 1 (by omega)
  have hD_ge : T ≤ D := by
    have := fib_ge_self (n := T + 1) (by omega); omega
  have hgap : m * Nat.fib (T + 2) + m * C ≤ k * D := by
    have h1 : 20 * (m : ℤ) ^ 2 + 11 ≤ (11 * (k : ℤ) - 3 * (m : ℤ)) ^ 2 := by
      unfold upperQuad at hq_pos; linarith
    have h2 : (11 * (Nat.fib (T + 2) : ℤ) - 3 * (D : ℤ)) ^ 2 ≤ 20 * (D : ℤ) ^ 2 + 176 := by
      have hc := upperQuad_fib_denom T
      have hp : (-1 : ℤ) ≤ (-1 : ℤ) ^ T := (neg_one_pow_bounds T).1
      unfold upperQuad at hc
      have hd_eq : ((lucas T + Nat.fib (T + 1) : ℕ) : ℤ) = (D : ℤ) := rfl
      rw [hd_eq] at hc
      linarith
    have hD_lb : 22 * (m : ℤ) ^ 2 * (C : ℤ) + 176 * (m : ℤ) ^ 2 < (D : ℤ) := by
      exact_mod_cast (show 22 * m ^ 2 * C + 176 * m ^ 2 < D by omega)
    have hPD1 : 3 * (D : ℤ) < 11 * (Nat.fib (T + 2) : ℤ) := by
      exact_mod_cast (show 3 * D < 11 * Nat.fib (T + 2) by omega)
    have hPD2 : (Nat.fib (T + 2) : ℤ) < (D : ℤ) := by
      exact_mod_cast (show Nat.fib (T + 2) < D by omega)
    have hP_pos : (0 : ℤ) < (Nat.fib (T + 2) : ℤ) := by
      exact_mod_cast fib_pos_of_pos (n := T + 2) (by omega)
    set P : ℤ := (Nat.fib (T + 2) : ℤ)
    set Dz : ℤ := (D : ℤ)
    set X : ℤ := (11 * (k : ℤ) - 3 * (m : ℤ)) * Dz
    set Y : ℤ := (11 * P - 3 * Dz) * (m : ℤ)
    have hdiff_sq : 11 * Dz ^ 2 - 176 * (m : ℤ) ^ 2 ≤ X ^ 2 - Y ^ 2 := by
      have a1 : (20 * (m : ℤ) ^ 2 + 11) * Dz ^ 2 ≤ X ^ 2 :=
        by simpa only [X, mul_pow] using mul_le_mul_of_nonneg_right h1 (sq_nonneg Dz)
      have a2 : Y ^ 2 ≤ (20 * Dz ^ 2 + 176) * (m : ℤ) ^ 2 :=
        by simpa only [Y, mul_pow] using mul_le_mul_of_nonneg_right h2 (sq_nonneg (m : ℤ))
      linarith
    have hkm' : 3 * (m : ℤ) < 11 * (k : ℤ) ∧ (k : ℤ) < (m : ℤ) := ⟨by omega, by omega⟩
    have hD_pos : (0 : ℤ) < Dz := lt_trans hP_pos hPD2
    have hXY_pos : 0 < X + Y := by
      have hX : 0 < X := mul_pos (by linarith) hD_pos
      have hY : 0 < Y := mul_pos (by linarith) (by omega)
      linarith
    have hXY_hi : X + Y ≤ 22 * (m : ℤ) * Dz := by
      have : 22 * (m : ℤ) * Dz - (X + Y) =
          11 * ((m : ℤ) - (k : ℤ)) * Dz + 11 * (Dz - P) * (m : ℤ) + 6 * (m : ℤ) * Dz := by
        simp only [X, Y]; ring
      have t1 : 0 ≤ 11 * ((m : ℤ) - (k : ℤ)) * Dz :=
        mul_nonneg (by linarith) (le_of_lt hD_pos)
      have t2 : 0 ≤ 11 * (Dz - P) * (m : ℤ) := mul_nonneg (by linarith) (by omega)
      have t3 : 0 ≤ 6 * (m : ℤ) * Dz := mul_nonneg (by omega) (le_of_lt hD_pos)
      linarith
    have hmC_nn : (0 : ℤ) ≤ 11 * (m : ℤ) * (C : ℤ) := by positivity
    have hprod : (11 * (m : ℤ) * (C : ℤ)) * (X + Y) ≤ (X - Y) * (X + Y) :=
      calc (11 * (m : ℤ) * (C : ℤ)) * (X + Y)
          ≤ (11 * (m : ℤ) * (C : ℤ)) * (22 * (m : ℤ) * Dz) :=
            mul_le_mul_of_nonneg_left hXY_hi hmC_nn
        _ = 11 * (22 * (m : ℤ) ^ 2 * (C : ℤ)) * Dz := by ring
        _ ≤ 11 * (Dz - 176 * (m : ℤ) ^ 2) * Dz :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hD_pos)
        _ ≤ 11 * Dz ^ 2 - 176 * (m : ℤ) ^ 2 := by
            have hD1 : (1 : ℤ) ≤ Dz := by linarith
            have : 176 * (m : ℤ) ^ 2 * 1 ≤ 11 * (176 * (m : ℤ) ^ 2) * Dz :=
              calc 176 * (m : ℤ) ^ 2 * 1 ≤ 176 * (m : ℤ) ^ 2 * Dz :=
                    mul_le_mul_of_nonneg_left hD1 (by positivity)
                _ ≤ 11 * (176 * (m : ℤ) ^ 2) * Dz := by
                    have : (0 : ℤ) ≤ (m : ℤ) ^ 2 * Dz :=
                      mul_nonneg (sq_nonneg _) (le_of_lt hD_pos)
                    linarith
            linarith
        _ ≤ X ^ 2 - Y ^ 2 := hdiff_sq
        _ = (X - Y) * (X + Y) := by ring
    have hXY : 11 * (m : ℤ) * (C : ℤ) ≤ X - Y := le_of_mul_le_mul_right hprod hXY_pos
    have hXY_eq : X - Y = 11 * ((k : ℤ) * Dz - (m : ℤ) * P) := by simp only [X, Y]; ring
    have hout : (m : ℤ) * (Nat.fib (T + 2) : ℤ) + (m : ℤ) * (C : ℤ) ≤ (k : ℤ) * (D : ℤ) := by
      linarith
    exact_mod_cast hout
  set n := (D + m - 1) / m
  have hM_lo : D ≤ m * n := by
    have h1 : m * n + (D + m - 1) % m = D + m - 1 := Nat.div_add_mod (D + m - 1) m
    have h2 := Nat.mod_lt (D + m - 1) (show 0 < m by omega)
    omega
  have hM_hi : m * n < D + m := by
    have h1 : m * n ≤ D + m - 1 := Nat.mul_div_le (D + m - 1) m
    omega
  have hn_ge : N ≤ n ∧ 1 ≤ n := by
    have : m * N < m * n := by have hmn1 : m * (N + 1) = m * N + m := Nat.mul_succ m N; omega
    have hN : N < n := Nat.lt_of_mul_lt_mul_left this
    omega
  refine ⟨n, hn_ge.1, ?_⟩
  set M := m * n
  set K := k * n
  have hC_lt : C < Nat.fib (T - 3) := by omega
  have hK_ge : Nat.fib (T + 2) + C ≤ K := by
    have h1 : k * D ≤ m * K :=
      calc k * D ≤ k * (m * n) := Nat.mul_le_mul_left k hM_lo
        _ = m * K := by simp only [K]; ring
    have h2 : m * (Nat.fib (T + 2) + C) ≤ m * K := by linarith
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have haK_ge : Nat.fib (T + 1) + C ≤ seqA K := by
    have hm := seqA_mono (by omega) hK_ge
    have hmo : Nat.fib (T - 3) ≤ Nat.fib T := Nat.fib_mono (by omega)
    have hat : seqA (Nat.fib (T + 2) + C) = Nat.fib (T + 1) + C :=
      seqA_slope (T + 1) C (by omega) (by simp only [Nat.add_sub_cancel]; omega)
    omega
  have haK_lt : seqA K < M := by
    have hb := seqA_pos_le (n := K) (by omega)
    have : K < M := Nat.mul_lt_mul_of_pos_right hkm hn_ge.2
    omega
  set w := M - seqA K
  have hC_def : C = m + B + 1 := rfl
  have hw_hi : w ≤ lucas T - (B + 1) := by omega
  set y := seqA w
  have hy_pos : 1 ≤ y := (seqA_pos_le (n := w) (by omega)).1
  have hy_hi : y ≤ Nat.fib (T + 1) - (B + 1) := by
    have hm := seqA_mono (by omega) hw_hi
    have hrw : lucas T - (B + 1) = Nat.fib (T + 1) + (Nat.fib (T - 1) - (B + 1)) := by omega
    have hat : seqA (lucas T - (B + 1)) = Nat.fib T + (Nat.fib (T - 1) - (B + 1)) := by
      rw [hrw]
      exact seqA_slope T (Nat.fib (T - 1) - (B + 1)) (by omega) (by omega)
    rw [hat] at hm; omega
  change y + B ≤ seqA (M - seqA (M - y))
  by_cases hplat : M - y ≤ Nat.fib (T + 2)
  · have ha_my : seqA (M - y) = Nat.fib (T + 1) := by
      have hrw : M - y = lucas T + (M - y - lucas T) := by omega
      rw [hrw]
      have h := seqA_plateau (T + 1) (M - y - lucas T) (by omega) (by
        have e : T + 1 - 3 = T - 2 := by omega
        rw [e]; omega)
      simpa only [Nat.add_sub_cancel] using h
    rw [ha_my]
    have hrhs : Nat.fib (T + 1) ≤ seqA (M - Nat.fib (T + 1)) := by
      have hm := seqA_mono (by omega) (show lucas T ≤ M - Nat.fib (T + 1) by omega)
      rw [(seqA_lucas_multiples T).1] at hm
      exact hm
    omega
  · -- Here M - y > F_{T+2}, so (M - y) - a(M - y) >= F_T and M - a(M - y) >= y + F_T.
    have hco : Nat.fib T ≤ (M - y) - seqA (M - y) := by
      have hm := coA_mono (by omega) (show Nat.fib (T + 2) ≤ M - y by omega)
      have hat : seqA (Nat.fib (T + 2)) = Nat.fib (T + 1) :=
        (seqA_fib_multiples (T + 2)).1 (by omega)
      rw [hat] at hm
      omega
    have hbu := seqA_pos_le (n := M - y) (by omega)
    have hv_ge : y + Nat.fib T ≤ M - seqA (M - y) := by omega
    by_cases hv_luc : lucas T ≤ y + Nat.fib T
    · have hm := seqA_mono (by omega) (le_trans hv_luc hv_ge)
      rw [(seqA_lucas_multiples T).1] at hm
      omega
    · have hm := seqA_mono (by omega) hv_ge
      have hB_lt3 : B < Nat.fib (T - 3) := by omega
      have hmo32 : Nat.fib (T - 3) ≤ Nat.fib (T - 2) := Nat.fib_mono (by omega)
      by_cases hge_f : Nat.fib (T + 1) ≤ y + Nat.fib T
      · set j := y + Nat.fib T - Nat.fib (T + 1)
        have hrw : y + Nat.fib T = Nat.fib (T + 1) + j := by omega
        have hat : seqA (y + Nat.fib T) = Nat.fib T + j := by
          rw [hrw]
          exact seqA_slope T j (by omega) (by omega)
        have hstep : y + B ≤ Nat.fib T + j := by omega
        exact le_trans hstep (hat ▸ hm)
      · have hat2 : seqA (y + Nat.fib T) = min (Nat.fib (T - 1) + y) (Nat.fib T) := by
          rw [Nat.add_comm y (Nat.fib T)]
          exact seqA_fib_add T y (by omega) (by omega)
        have hstep : y + B ≤ min (Nat.fib (T - 1) + y) (Nat.fib T) :=
          le_min (by omega) (by omega)
        exact le_trans hstep (hat2 ▸ hm)

/-- Complete subcritical regime theorem (`k^2 - 10 * k * m + 5 * m^2 >= 0`, i.e.
`k / m < 5 - 2 * sqrt 5`): `RHS <= LHS` holds universally for all `n >= 1`, and `LHS - RHS` exceeds
every prescribed bound `B` along infinitely many `n`. -/
theorem two_param_subcritical_regime (k m : ℕ) (hk : 1 ≤ k) (hkm : k < m)
    (hq : 0 ≤ lowerQuad k m) :
    (∀ n : ℕ, 1 ≤ n → balaRhs k m n ≤ balaLhs k m n) ∧
      (∀ N B : ℕ, ∃ n : ℕ, N ≤ n ∧ balaRhs k m n + B ≤ balaLhs k m n) := by
  have huq : upperQuad k m < 0 := by
    -- If upperQuad k m >= 0 then 3 * m < 11 * k and k / m > (3 + 2 sqrt 5)/11 > 3/5,
    -- whereas lowerQuad k m >= 0 with k < m forces k / m < 3/5.
    have h35 : 5 * k < 3 * m := by
      by_contra hge
      have : lowerQuad k m < 0 := by
        unfold lowerQuad
        have a : 3 * (m : ℤ) ≤ 5 * (k : ℤ) := by omega
        have b : (k : ℤ) < (m : ℤ) := by omega
        nlinarith
      omega
    unfold upperQuad
    have a : 5 * (k : ℤ) < 3 * (m : ℤ) := by omega
    have b : (0 : ℤ) < (k : ℤ) := by omega
    nlinarith
  exact ⟨balaRhs_le_of_upperQuad_neg hk hkm huq, subcritical_unbounded hk hkm hq⟩

/-- Complete supercritical regime theorem (`11 * k^2 - 6 * k * m - m^2 >= 0`, i.e.
`k / m > (3 + 2 * sqrt 5) / 11`): `LHS <= RHS` holds universally for all `n >= 1`, and `RHS - LHS`
exceeds every prescribed bound `B` along infinitely many `n`. -/
theorem two_param_supercritical_regime (k m : ℕ) (hk : 1 ≤ k) (hkm : k < m)
    (hq : 0 ≤ upperQuad k m) :
    (∀ n : ℕ, 1 ≤ n → balaLhs k m n ≤ balaRhs k m n) ∧
      (∀ N B : ℕ, ∃ n : ℕ, N ≤ n ∧ balaLhs k m n + B ≤ balaRhs k m n) := by
  have hlq : lowerQuad k m < 0 := by
    have h35 : 3 * m < 5 * k := by
      by_contra hle
      have : upperQuad k m < 0 := by
        unfold upperQuad
        have a : 5 * (k : ℤ) ≤ 3 * (m : ℤ) := by omega
        have b : (0 : ℤ) < (m : ℤ) := by omega
        have c : (0 : ℤ) ≤ (k : ℤ) := by omega
        nlinarith
      omega
    unfold lowerQuad
    have a : 3 * (m : ℤ) < 5 * (k : ℤ) := by omega
    have b : (k : ℤ) < (m : ℤ) := by omega
    nlinarith
  exact ⟨balaLhs_le_of_lowerQuad_neg hk hkm hlq, supercritical_unbounded hk hkm hq⟩

/-- Zero-exception two-parameter golden-ratio dichotomy: for all positive integers `1 <= k < m`,
`a(m * n - a(k * n)) = a(m * n - a(m * n - a(m * n - a(k * n))))` holds for every `n >= 1` if and
only if `k^2 - 10 * k * m + 5 * m^2 < 0` and `11 * k^2 - 6 * k * m - m^2 < 0`. -/
theorem two_param_golden_dichotomy (k m : ℕ) (hk : 1 ≤ k) (hkm : k < m) :
    (∀ n : ℕ, 1 ≤ n → balaLhs k m n = balaRhs k m n) ↔ InGoldenWindow k m := by
  constructor
  · intro hall
    unfold InGoldenWindow
    constructor
    · by_contra hge
      obtain ⟨n, hn, hstrict⟩ := subcritical_unbounded hk hkm (by omega) 1 1
      have heq := hall n hn
      omega
    · by_contra hge
      obtain ⟨n, hn, hstrict⟩ := supercritical_unbounded hk hkm (by omega) 1 1
      have heq := hall n hn
      omega
  · rintro ⟨hlq, huq⟩ n hn
    exact le_antisymm (balaLhs_le_of_lowerQuad_neg hk hkm hlq n hn)
      (balaRhs_le_of_upperQuad_neg hk hkm huq n hn)

/-- Real irrational-slope criterion: for `1 <= k < m`, `InGoldenWindow k m`
holds iff `5 - 2 * sqrt 5 < k / m < (3 + 2 * sqrt 5) / 11`. -/
theorem inGoldenWindow_real_iff (k m : ℕ) (hk : 1 ≤ k) (hkm : k < m) :
    InGoldenWindow k m ↔
      5 - 2 * Real.sqrt 5 < (k : ℝ) / (m : ℝ) ∧
        (k : ℝ) / (m : ℝ) < (3 + 2 * Real.sqrt 5) / 11 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hkm_r : (k : ℝ) < (m : ℝ) := by exact_mod_cast hkm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : lowerQuad k m < 0 ↔ 5 - 2 * Real.sqrt 5 < (k : ℝ) / (m : ℝ) := by
    rw [lt_div_iff₀ hm_pos]
    have hq : lowerQuad k m < 0 ↔
        ((5 * (m : ℝ) - (k : ℝ)) ^ 2 < (2 * Real.sqrt 5 * (m : ℝ)) ^ 2) := by
      have heq : (2 * Real.sqrt 5 * (m : ℝ)) ^ 2 = 20 * (m : ℝ) ^ 2 := by nlinarith [hsq5]
      rw [heq]
      unfold lowerQuad
      constructor
      · intro h
        have hr : (k : ℝ) ^ 2 - 10 * (k : ℝ) * (m : ℝ) + 5 * (m : ℝ) ^ 2 < 0 := by
          exact_mod_cast h
        linarith
      · intro h
        have hr : (k : ℝ) ^ 2 - 10 * (k : ℝ) * (m : ℝ) + 5 * (m : ℝ) ^ 2 < 0 := by linarith
        exact_mod_cast hr
    rw [hq]
    have hp1 : 0 < 5 * (m : ℝ) - (k : ℝ) := by linarith
    have hp2 : 0 < 2 * Real.sqrt 5 * (m : ℝ) := by positivity
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have h2 : upperQuad k m < 0 ↔ (k : ℝ) / (m : ℝ) < (3 + 2 * Real.sqrt 5) / 11 := by
    rw [div_lt_div_iff₀ hm_pos (by norm_num)]
    have hq : upperQuad k m < 0 ↔
        (11 * (k : ℝ) - 3 * (m : ℝ)) ^ 2 < (2 * Real.sqrt 5 * (m : ℝ)) ^ 2 := by
      have heq : (2 * Real.sqrt 5 * (m : ℝ)) ^ 2 = 20 * (m : ℝ) ^ 2 := by nlinarith [hsq5]
      rw [heq]
      unfold upperQuad
      constructor
      · intro h
        have hr : 11 * (k : ℝ) ^ 2 - 6 * (k : ℝ) * (m : ℝ) - (m : ℝ) ^ 2 < 0 := by
          exact_mod_cast h
        linarith
      · intro h
        have hr : 11 * (k : ℝ) ^ 2 - 6 * (k : ℝ) * (m : ℝ) - (m : ℝ) ^ 2 < 0 := by linarith
        exact_mod_cast hr
    rw [hq]
    have hp2 : 0 < 2 * Real.sqrt 5 * (m : ℝ) := by positivity
    constructor
    · intro h; nlinarith
    · intro h
      have hlo : -(2 * Real.sqrt 5 * (m : ℝ)) < 11 * (k : ℝ) - 3 * (m : ℝ) := by
        have : (3 : ℝ) < 2 * Real.sqrt 5 := by nlinarith [hsq5]
        nlinarith
      nlinarith
  exact and_congr h1 h2

/-! ### Section 6: Disproof and sharp `k <= 9` classification of Peter Bala's Conjecture 2 -/

private lemma fib_table_16 :
    Nat.fib 8 = 21 ∧ Nat.fib 9 = 34 ∧ Nat.fib 10 = 55 ∧ Nat.fib 11 = 89 ∧
      Nat.fib 12 = 144 ∧ Nat.fib 13 = 233 ∧ Nat.fib 14 = 377 ∧ Nat.fib 15 = 610 ∧
      Nat.fib 16 = 987 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit minimal-`k` counterexample `(k, n) = (10, 52)` (`m = 19`, `m * n = 988`) to
Conjecture (2) of Peter Bala: `a(988 - a(520)) = 379`, whereas
`a(988 - a(988 - a(988 - a(520)))) = 378`. -/
theorem bala_counterexample_k10_n52 :
    balaLhs 10 19 52 = 379 ∧ balaRhs 10 19 52 = 378 := by
  obtain ⟨_, _, _, _, hf12, hf13, hf14, hf15, _⟩ := fib_table_16
  have ha520 : seqA 520 = 376 := by
    have h := seqA_slope 13 143 (by omega) (by rw [hf12]; omega)
    rw [hf14, hf13] at h
    simpa only using h
  have ha612 : seqA 612 = 379 := by
    have h := seqA_slope 14 2 (by omega) (by rw [hf13]; omega)
    rw [hf15, hf14] at h
    simpa only using h
  have ha609 : seqA 609 = 377 := by
    have hl13 : lucas 13 = 521 := by rw [lucas_eq_fib 13 (by omega), hf12, hf14]
    have h := seqA_plateau 14 88 (by omega) (by change 88 ≤ 89; omega)
    rw [hl13, hf14] at h
    simpa only using h
  have ha611 : seqA 611 = 378 := by
    have h := seqA_slope 14 1 (by omega) (by rw [hf13]; omega)
    rw [hf15, hf14] at h
    simpa only using h
  unfold balaLhs balaRhs
  have e1 : 10 * 52 = 520 := by norm_num
  have e2 : 19 * 52 = 988 := by norm_num
  rw [e1, e2, ha520]
  have e3 : 988 - 376 = 612 := by norm_num
  rw [e3, ha612]
  have e4 : 988 - 379 = 609 := by norm_num
  rw [e4, ha609]
  have e5 : 988 - 377 = 611 := by norm_num
  rw [e5, ha611]
  exact ⟨rfl, rfl⟩

/-- Explicit global minimal-`n` and minimal-product counterexample `(k, n) = (28, 1)`
(`m = 55 = F_10`) to Conjecture (2) of Peter Bala: `a(55 - a(28)) = 22`, whereas
`a(55 - a(55 - a(55 - a(28)))) = 21`. -/
theorem bala_counterexample_k28_n1 :
    balaLhs 28 55 1 = 22 ∧ balaRhs 28 55 1 = 21 := by
  obtain ⟨hf8, hf9, _, _, _, _, _, _, _⟩ := fib_table_16
  obtain ⟨_, _, _, _, hf5, hf6, hf7⟩ := fib_small.2
  have ha28 : seqA 28 = 20 := by
    have h := seqA_slope 7 7 (by omega) (by rw [hf6]; omega)
    rw [hf8, hf7] at h
    simpa only using h
  have ha35 : seqA 35 = 22 := by
    have h := seqA_slope 8 1 (by omega) (by rw [hf7]; omega)
    rw [hf9, hf8] at h
    simpa only using h
  have ha33 : seqA 33 = 21 := by
    have hl7 : lucas 7 = 29 := by rw [lucas_eq_fib 7 (by omega), hf6, hf8]
    have h := seqA_plateau 8 4 (by omega) (by rw [hf5]; omega)
    rw [hl7, hf8] at h
    simpa only using h
  have ha34 : seqA 34 = 21 := by
    have h := seqA_slope 8 0 (by omega) (Nat.zero_le _)
    rw [hf9, hf8] at h
    simpa only using h
  unfold balaLhs balaRhs
  simp only [mul_one, ha28, show 55 - 20 = 35 by omega, ha35,
    show 55 - 22 = 33 by omega, ha33, show 55 - 21 = 34 by omega, ha34, and_self]

/-- Unconditional disproof of Conjecture (2) of Peter Bala on OEIS A356988. -/
theorem not_bala_conjecture_two :
    ¬ ∀ k n : ℕ, 2 ≤ k → 1 ≤ n →
      seqA ((2 * k - 1) * n - seqA (k * n)) =
        seqA ((2 * k - 1) * n - seqA ((2 * k - 1) * n -
          seqA ((2 * k - 1) * n - seqA (k * n)))) := by
  intro hall
  have h := hall 10 52 (by omega) (by omega)
  obtain ⟨hl, hr⟩ := bala_counterexample_k10_n52
  have em : 2 * 10 - 1 = 19 := rfl
  rw [em] at h
  dsimp only [balaLhs, balaRhs] at hl hr
  omega

/-- Universal one-sided inequality along Bala's ray `m = 2 * k - 1`: for all `k >= 2` and `n >= 1`,
the right-hand side of Conjecture (2) never exceeds the left-hand side. -/
theorem bala_conjecture_two_ge (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    balaRhs k (2 * k - 1) n ≤ balaLhs k (2 * k - 1) n := by
  have huq : upperQuad k (2 * k - 1) < 0 := by
    unfold upperQuad
    have hcast : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
    rw [hcast]
    have hk' : (2 : ℤ) ≤ (k : ℤ) := by omega
    nlinarith
  exact balaRhs_le_of_upperQuad_neg (by omega) (by omega) huq n hn

/-- Sharp threshold classification of Conjecture (2) of Peter Bala: for a fixed `k >= 2` and
`m = 2 * k - 1`, the identity holds for every `n >= 1` if and only if `k <= 9`. -/
theorem bala_conjecture_two_iff (k : ℕ) (hk : 2 ≤ k) :
    (∀ n : ℕ, 1 ≤ n → balaLhs k (2 * k - 1) n = balaRhs k (2 * k - 1) n) ↔ k ≤ 9 := by
  rw [two_param_golden_dichotomy k (2 * k - 1) (by omega) (by omega)]
  unfold InGoldenWindow lowerQuad upperQuad
  have hcast : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
  rw [hcast]
  have hk' : (2 : ℤ) ≤ (k : ℤ) := by omega
  have huq : 11 * (k : ℤ) ^ 2 - 6 * (k : ℤ) * (2 * (k : ℤ) - 1) - (2 * (k : ℤ) - 1) ^ 2 < 0 := by
    nlinarith
  have hlq_eq : (k : ℤ) ^ 2 - 10 * (k : ℤ) * (2 * (k : ℤ) - 1) + 5 * (2 * (k : ℤ) - 1) ^ 2 =
      ((k : ℤ) - 5) ^ 2 - 20 := by ring
  rw [hlq_eq]
  constructor
  · rintro ⟨h1, _⟩
    have : (k : ℤ) ≤ 9 := by nlinarith
    omega
  · intro h9
    have : (k : ℤ) ≤ 9 := by omega
    exact ⟨by nlinarith, huq⟩

/-- For every `k >= 10` and `m = 2 * k - 1`, Conjecture (2) of Peter Bala fails for infinitely many
`n >= 1` with arbitrarily large positive excess `LHS - RHS >= B`. -/
theorem bala_conjecture_two_unbounded_excess (k : ℕ) (hk : 10 ≤ k) (N B : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ balaRhs k (2 * k - 1) n + B ≤ balaLhs k (2 * k - 1) n := by
  have hlq : 0 ≤ lowerQuad k (2 * k - 1) := by
    unfold lowerQuad
    have hcast : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
    rw [hcast]
    have hk' : (10 : ℤ) ≤ (k : ℤ) := by omega
    nlinarith
  exact subcritical_unbounded (by omega) (by omega) hlq N B

/-- Real algebraic cutoff explaining the `k <= 9` threshold: for every natural number `k`,
`k <= 9` iff `k < 5 + 2 * sqrt 5` (`= 9.4721359...`). -/
theorem bala_conjecture_two_real_cutoff_iff (k : ℕ) :
    k ≤ 9 ↔ (k : ℝ) < 5 + 2 * Real.sqrt 5 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlo : (4 : ℝ) < 2 * Real.sqrt 5 := by nlinarith
  have hhi : 2 * Real.sqrt 5 < (5 : ℝ) := by nlinarith
  constructor
  · intro h9
    have : (k : ℝ) ≤ 9 := by exact_mod_cast h9
    linarith
  · intro hlt
    have : (k : ℝ) < 10 := by linarith
    have : k < 10 := by exact_mod_cast this
    omega

private lemma subcritical_failure_certificate {k m n : ℕ} (h2 : m < 2 * k) (hkm : k < m)
    (hn : 1 ≤ n) (hstrict : balaRhs k m n < balaLhs k m n) :
    ∃ t : ℕ, 4 ≤ t ∧ k * n ≤ lucas (t - 1) - 1 ∧
      k * n + 2 * Nat.fib (t - 1) + 1 ≤ m * n ∧
      k * Nat.fib (t + 2) ≤ (lucas (t - 1) - 1) * m := by
  set M := m * n
  set K := k * n
  have hKM : K < M := Nat.mul_lt_mul_of_pos_right hkm (by omega)
  have h2KM : M < 2 * K := (Nat.mul_assoc 2 k n) ▸ Nat.mul_lt_mul_of_pos_right h2 hn
  have hK1 : 1 ≤ K := Nat.mul_pos (by omega) hn
  have hbK := seqA_pos_le hK1
  set w := M - seqA K
  have hw1 : 1 ≤ w := by omega
  set y := seqA w
  have hby := seqA_pos_le hw1
  have hyM : y < M := by omega
  change mirrorMap M y < y at hstrict
  have hy4 : 4 ≤ y := by
    by_contra hlt4
    by_cases hy1 : y = 1
    · rw [hy1] at hstrict
      have := (seqA_pos_le (n := M - seqA (M - 1)) (by
        have := seqA_pos_le (n := M - 1) (by omega); omega)).1
      change 1 ≤ mirrorMap M 1 at this; omega
    · by_cases hy2 : y = 2
      · rw [hy2] at hstrict
        have hM3 : M = 3 := ((mirrorMap_small M).2.1 (by omega)).1.mp hstrict
        have hK2 : K = 2 := by omega
        have : y = 1 := by simp only [y, w, hM3, hK2, seqA_init.1]
        omega
      · have hy3 : y = 3 := by omega
        rw [hy3] at hstrict
        have hM4 : M = 4 := ((mirrorMap_small M).2.2 (by omega)).1.mp hstrict
        have : w ≤ 3 := by omega
        have := seqA_mono hw1 this
        have := seqA_init.2.1
        omega
  obtain ⟨t, ht4, hlo, hhi⟩ := exists_fib_half_open y hy4
  have hl_t1 : lucas (t - 1) = Nat.fib (t - 2) + Nat.fib t := by
    have h := lucas_eq_fib (t - 1) (by omega)
    have e1 : t - 1 - 1 = t - 2 := by omega
    have e2 : t - 1 + 1 = t := by omega
    rwa [e1, e2] at h
  have hs2 : Nat.fib (t + 2) = Nat.fib t + Nat.fib (t + 1) := Nat.fib_add_two
  have hs1 : Nat.fib (t + 1) = Nat.fib (t - 1) + Nat.fib t := fib_add_one_eq (t) (by omega)
  have hs0 : Nat.fib t = Nat.fib (t - 2) + Nat.fib (t - 1) := fib_step_sub t (by omega)
  have hpair : K ≤ lucas (t - 1) - 1 ∧ K + 2 * Nat.fib (t - 1) + 1 ≤ M := by
    by_cases hyeq : y = Nat.fib (t + 1)
    · rw [hyeq] at hstrict
      have hM_lt := ((mirrorMap_fib_trichotomy M t ht4 (by omega)).1).mp hstrict
      have hw_ge : lucas t ≤ w := by
        have h := (iterA_plateau_iff 1 (t + 1) w le_rfl (by omega) hw1).mp hyeq
        have hl_t := lucas_eq_fib t (by omega)
        have e1 : t + 1 + 1 - 1 = t + 1 := by omega
        have e2 : t + 1 - 2 = t - 1 := by omega
        rw [e1, e2] at h; omega
      have hl_t := lucas_eq_fib t (by omega)
      have hK_le : K ≤ lucas (t - 1) - 1 := by
        by_contra hgt
        have hm := seqA_mono (by omega) (show lucas (t - 1) ≤ K by omega)
        have hat := (seqA_lucas_multiples (t - 1)).1
        have e : t - 1 + 1 = t := by omega
        rw [e] at hat; omega
      have hco : K - seqA K ≤ Nat.fib (t - 2) := by
        have hm := coA_mono hK1 (show K ≤ lucas (t - 1) by omega)
        have hat := (seqA_lucas_multiples (t - 1)).1
        have e : t - 1 + 1 = t := by omega
        rw [e] at hat; omega
      have hp : 1 ≤ Nat.fib (t - 2) := fib_pos_of_pos (by omega)
      exact ⟨hK_le, by omega⟩
    · have hy_lt : y < Nat.fib (t + 1) := by omega
      have hM_lt := ((mirrorMap_interior_trichotomy M t y ht4 hlo hy_lt hyM).1).mp hstrict
      have hw_eq := ((seqA_interior_trichotomy t y w ht4 hlo hy_lt hw1).2.1).mp rfl
      have hK_le : K ≤ lucas (t - 1) - 1 := by
        by_contra hgt
        have hm := seqA_mono (by omega) (show lucas (t - 1) ≤ K by omega)
        have hat := (seqA_lucas_multiples (t - 1)).1
        have e : t - 1 + 1 = t := by omega
        rw [e] at hat; omega
      have hco : K - seqA K ≤ Nat.fib (t - 2) := by
        have hm := coA_mono hK1 (show K ≤ lucas (t - 1) by omega)
        have hat := (seqA_lucas_multiples (t - 1)).1
        have e : t - 1 + 1 = t := by omega
        rw [e] at hat; omega
      exact ⟨hK_le, by omega⟩
  refine ⟨t, ht4, hpair.1, hpair.2, ?_⟩
  have hid : Nat.fib (t + 2) = (lucas (t - 1) - 1) + (2 * Nat.fib (t - 1) + 1) := by omega
  have hmul : K * Nat.fib (t + 2) ≤ (lucas (t - 1) - 1) * M :=
    calc K * Nat.fib (t + 2)
        = K * (lucas (t - 1) - 1) + K * (2 * Nat.fib (t - 1) + 1) := by rw [hid, Nat.mul_add]
      _ ≤ K * (lucas (t - 1) - 1) + (lucas (t - 1) - 1) * (M - K) :=
          Nat.add_le_add_left (Nat.mul_le_mul hpair.1 (by omega)) _
      _ = (lucas (t - 1) - 1) * (K + (M - K)) := by ring
      _ = (lucas (t - 1) - 1) * M := by rw [Nat.add_sub_of_le (by omega)]
  have hmul' : (k * Nat.fib (t + 2)) * n ≤ ((lucas (t - 1) - 1) * m) * n :=
    calc (k * Nat.fib (t + 2)) * n = K * Nat.fib (t + 2) := by simp only [K]; ring
      _ ≤ (lucas (t - 1) - 1) * M := hmul
      _ = ((lucas (t - 1) - 1) * m) * n := by simp only [M]; ring
  exact Nat.le_of_mul_le_mul_right hmul' (by omega)

/-- Sharp minimality of `n = 52` at the critical threshold `k = 10` (`m = 19`): Conjecture (2) of
Peter Bala holds for every `1 <= n < 52` (and for all `2 <= k <= 9` and all `n >= 1`). -/
theorem bala_counterexample_k10_minimal (n : ℕ) (hn : 1 ≤ n) (hlt : n < 52) :
    balaLhs 10 19 n = balaRhs 10 19 n := by
  by_contra hne
  have hge := bala_conjecture_two_ge 10 n (by omega) hn
  have em : 2 * 10 - 1 = 19 := by omega
  rw [em] at hge
  obtain ⟨t, ht4, _, hMK, hslope⟩ :=
    subcritical_failure_certificate (k := 10) (m := 19) (n := n) (by omega) (by omega) hn
      (by omega)
  obtain ⟨_, hf2, hf3, hf4, hf5, hf6, hf7⟩ := fib_small.2
  obtain ⟨hf8, hf9, hf10, hf11, hf12, hf13, hf14, hf15, _⟩ := fib_table_16
  have ht14 : 14 ≤ t := by
    by_contra hlt14
    have hl : lucas (t - 1) = Nat.fib (t - 2) + Nat.fib t := by
      have h := lucas_eq_fib (t - 1) (by omega)
      have e1 : t - 1 - 1 = t - 2 := by omega
      have e2 : t - 1 + 1 = t := by omega
      rwa [e1, e2] at h
    rw [hl] at hslope
    rcases (show t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨
        t = 11 ∨ t = 12 ∨ t = 13 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14, hf15]
        at hslope
  have hf_ge : 233 ≤ Nat.fib (t - 1) :=
    le_trans (by rw [hf13]) (Nat.fib_mono (show 13 ≤ t - 1 by omega))
  omega

/-- Sharp global product minimality of `(k, n) = (28, 1)` (`m * n = 55 = F_10`): Conjecture (2) of
Peter Bala holds for every pair `(k, n)` with `k >= 2`, `n >= 1`, and `(2 * k - 1) * n < 55`
(and hence holds at `n = 1` for all `2 <= k <= 27`). -/
theorem bala_counterexample_product_minimal (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hlt : (2 * k - 1) * n < 55) :
    balaLhs k (2 * k - 1) n = balaRhs k (2 * k - 1) n := by
  by_contra hne
  have hge := bala_conjecture_two_ge k n hk hn
  obtain ⟨t, ht4, _, hMK, hslope⟩ :=
    subcritical_failure_certificate (k := k) (m := 2 * k - 1) (n := n) (by omega) (by omega) hn
      (by omega)
  obtain ⟨_, hf2, hf3, hf4, hf5, hf6, hf7⟩ := fib_small.2
  obtain ⟨hf8, hf9, _, _, _, _, _, _, _⟩ := fib_table_16
  have h2slope : Nat.fib (t + 2) < 2 * (lucas (t - 1) - 1) := by
    have hl_ge : 2 ≤ lucas (t - 1) :=
      le_trans (fib_ge_two (n := t - 1 + 1) (by omega)) (lucas_ge_fib_succ (t - 1))
    have hmul : k * Nat.fib (t + 2) < k * (2 * (lucas (t - 1) - 1)) :=
      calc k * Nat.fib (t + 2) ≤ (lucas (t - 1) - 1) * (2 * k - 1) := hslope
        _ < (lucas (t - 1) - 1) * (2 * k) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = k * (2 * (lucas (t - 1) - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have ht8 : 8 ≤ t := by
    by_contra hlt8
    have hl : lucas (t - 1) = Nat.fib (t - 2) + Nat.fib t := by
      have h := lucas_eq_fib (t - 1) (by omega)
      have e1 : t - 1 - 1 = t - 2 := by omega
      have e2 : t - 1 + 1 = t := by omega
      rwa [e1, e2] at h
    rw [hl] at h2slope
    rcases (show t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 by omega) with rfl | rfl | rfl | rfl <;>
      norm_num [hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9] at h2slope
  have hf_ge : 13 ≤ Nat.fib (t - 1) :=
    le_trans (by rw [hf7]) (Nat.fib_mono (show 7 ≤ t - 1 by omega))
  have h2KM : (2 * k - 1) * n < 2 * (k * n) :=
    calc (2 * k - 1) * n < (2 * k) * n := Nat.mul_lt_mul_of_pos_right (by omega) hn
      _ = 2 * (k * n) := Nat.mul_assoc 2 k n
  omega

/-- Refutation of the joint conjunction of Conjectures (1) and (2) of Peter Bala on OEIS A356988
(while Conjecture (1) holds unconditionally by `bala_conjecture_one` and Conjecture (2) holds iff
`k <= 9` by `bala_conjecture_two_iff`). -/
theorem not_bala_conjectures :
    ¬ ∀ f : ℕ → ℕ, IsA356988 f →
      (∀ n : ℕ, 2 ≤ n → f n + f (f (n - f (f (n - f (f n))))) = n) ∧
      (∀ k n : ℕ, 2 ≤ k → 1 ≤ n →
        f ((2 * k - 1) * n - f (k * n)) =
          f ((2 * k - 1) * n - f ((2 * k - 1) * n -
            f ((2 * k - 1) * n - f (k * n))))) := by
  intro hall
  exact not_bala_conjecture_two (hall seqA isA356988_seqA).2

/-- Conjecture (1) of Peter Bala transferred to every sequence `f : ℕ → ℕ` obeying `IsA356988`,
regardless of `f 0`. -/
theorem bala_conjecture_one_any (f : ℕ → ℕ) (hf : IsA356988 f) (n : ℕ) (hn : 2 ≤ n) :
    f n + f (f (n - f (f (n - f (f n))))) = n := by
  have eq1 : ∀ x : ℕ, 1 ≤ x → f x = seqA x := isA356988_unique f hf
  have b1 := seqA_bounds n hn
  have b2 := seqA_pos_le b1.1
  have b3 := seqA_pos_le b2.1
  have ht1 : 1 ≤ n - seqA (seqA n) := by omega
  have b4 := seqA_pos_le ht1
  have b5 := seqA_pos_le b4.1
  have ht2 : 1 ≤ n - seqA (seqA (n - seqA (seqA n))) := by omega
  have b6 := seqA_pos_le ht2
  rw [eq1 n (by omega), eq1 (seqA n) b1.1, eq1 (n - seqA (seqA n)) ht1,
    eq1 (seqA (n - seqA (seqA n))) b4.1,
    eq1 (n - seqA (seqA (n - seqA (seqA n)))) ht2,
    eq1 (seqA (n - seqA (seqA (n - seqA (seqA n))))) b6.1]
  exact bala_conjecture_one n hn

end OeisA356988

end
