module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section

namespace OeisA356988

def IsA356988 (f : ℕ → ℕ) : Prop :=
  f 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → f n = n - f (f (n - f (f (f (n - 1)))))

def seqA (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ r k =>
      if k = 0 then 0
      else if k = 1 then 1
      else k - r (r (k - r (r (r (k - 1))))))
    n n

def iterA : ℕ → ℕ → ℕ
  | 0, n => n
  | r + 1, n => seqA (iterA r n)

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

def reflectStep (n x : ℕ) : ℕ :=
  n - seqA (seqA x)

def reflectOrbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | q + 1 => reflectStep n (reflectOrbit n q)

def mirrorMap (M y : ℕ) : ℕ :=
  seqA (M - seqA (M - y))

def balaLhs (k m n : ℕ) : ℕ :=
  seqA (m * n - seqA (k * n))

def balaRhs (k m n : ℕ) : ℕ :=
  seqA (m * n - seqA (m * n - seqA (m * n - seqA (k * n))))

def lowerQuad (k m : ℕ) : ℤ :=
  (k : ℤ) ^ 2 - 10 * (k : ℤ) * (m : ℤ) + 5 * (m : ℤ) ^ 2

def upperQuad (k m : ℕ) : ℤ :=
  11 * (k : ℤ) ^ 2 - 6 * (k : ℤ) * (m : ℤ) - (m : ℤ) ^ 2

def InGoldenWindow (k m : ℕ) : Prop :=
  lowerQuad k m < 0 ∧ upperQuad k m < 0

theorem seqA_zero : seqA 0 = 0 := by
  sorry

theorem seqA_one : seqA 1 = 1 := by
  sorry

theorem seqA_rec (n : ℕ) (hn : 2 ≤ n) :
    seqA n = n - seqA (seqA (n - seqA (seqA (seqA (n - 1))))) := by
  sorry

theorem isA356988_seqA : IsA356988 seqA := by
  sorry

theorem seqA_bounds (n : ℕ) (hn : 2 ≤ n) : 1 ≤ seqA n ∧ seqA n < n := by
  sorry

theorem isA356988_unique (f : ℕ → ℕ) (hf : IsA356988 f) (n : ℕ) (hn : 1 ≤ n) :
    f n = seqA n := by
  sorry

theorem seqA_fib_add (m d : ℕ) (hm : 3 ≤ m) (hd : d < Nat.fib (m - 1)) :
    seqA (Nat.fib m + d) = min (Nat.fib (m - 1) + d) (Nat.fib m) := by
  sorry

theorem seqA_plateau (m j : ℕ) (hm : 3 ≤ m) (hj : j ≤ Nat.fib (m - 3)) :
    seqA (lucas (m - 1) + j) = Nat.fib m := by
  sorry

theorem seqA_slope (m j : ℕ) (hm : 2 ≤ m) (hj : j ≤ Nat.fib (m - 1)) :
    seqA (Nat.fib (m + 1) + j) = Nat.fib m + j := by
  sorry

theorem seqA_slow (n : ℕ) (hn : 1 ≤ n) :
    seqA (n + 1) = seqA n ∨ seqA (n + 1) = seqA n + 1 := by
  sorry

theorem seqA_coslow (n : ℕ) (hn : 1 ≤ n) :
    n + 1 - seqA (n + 1) = n - seqA n ∨ n + 1 - seqA (n + 1) = n - seqA n + 1 := by
  sorry

theorem iterA_fib_add (r m d : ℕ) (hr : 1 ≤ r) (hm : 3 ≤ m) (hd : d < Nat.fib (m - 1)) :
    iterA r (Nat.fib m + d) =
      if r + 2 ≤ m then min (Nat.fib (m - r) + d) (Nat.fib (m - r + 1)) else 1 := by
  sorry

theorem iterA_slow (r n : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n) :
    iterA r (n + 1) = iterA r n ∨ iterA r (n + 1) = iterA r n + 1 := by
  sorry

theorem iterA_initial_plateau_iff (r x : ℕ) (hr : 1 ≤ r) (hx : 1 ≤ x) :
    iterA r x = 1 ↔ x ≤ Nat.fib (r + 2) := by
  sorry

theorem iterA_slope (r k j : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) (hj : j ≤ Nat.fib (k - 1)) :
    iterA r (Nat.fib (k + r) + j) = Nat.fib k + j := by
  sorry

theorem iterA_plateau_iff (r k x : ℕ) (hr : 1 ≤ r) (hk : 3 ≤ k) (hx : 1 ≤ x) :
    iterA r x = Nat.fib k ↔
      Nat.fib (k + r - 1) + Nat.fib (k - 2) ≤ x ∧ x ≤ Nat.fib (k + r) := by
  sorry

theorem seqA_fib_multiples (n : ℕ) :
    (2 ≤ n → seqA (Nat.fib n) = Nat.fib (n - 1)) ∧
      (2 ≤ n → seqA (2 * Nat.fib n) = lucas (n - 1)) ∧
      (1 ≤ n → seqA (3 * Nat.fib n) = 2 * Nat.fib n) ∧
      (2 ≤ n → seqA (4 * Nat.fib n) = Nat.fib (n + 2)) ∧
      (2 ≤ n → seqA (5 * Nat.fib n) = 4 * Nat.fib n - Nat.fib (n - 1)) := by
  sorry

theorem seqA_lucas_multiples (n : ℕ) :
    seqA (lucas n) = Nat.fib (n + 1) ∧
      (1 ≤ n → seqA (2 * lucas n) = Nat.fib n + 3 * Nat.fib (n - 1)) ∧
      (3 ≤ n → seqA (3 * lucas n) = Nat.fib (n + 3)) ∧
      (3 ≤ n → seqA (4 * lucas n) = Nat.fib (n + 4) - lucas (n - 3)) ∧
      (4 ≤ n → seqA (5 * lucas n) = 11 * Nat.fib (n - 1) + Nat.fib (n - 4)) := by
  sorry

theorem seqA_lucas_fib_sum_diff (n : ℕ) (hn : 2 ≤ n) :
    seqA (lucas n) + seqA (Nat.fib n) = lucas n ∧
      seqA (lucas n) - seqA (Nat.fib n) = Nat.fib n := by
  sorry

theorem seqA_ratio_bounds (n : ℕ) (hn : 3 ≤ n) :
    3 * n ≤ 5 * seqA n ∧ 4 * seqA n ≤ 3 * n := by
  sorry

theorem seqA_fib_ratio_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      |(seqA (Nat.fib m) : ℝ) / (Nat.fib m : ℝ) - (Real.sqrt 5 - 1) / 2| < ε := by
  sorry

theorem seqA_lucas_ratio_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      |(seqA (lucas m) : ℝ) / (lucas m : ℝ) - (5 + Real.sqrt 5) / 10| < ε := by
  sorry

theorem seqA_ratio_nonconvergent :
    ¬ ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(seqA n : ℝ) / (n : ℝ) - c| < ε := by
  sorry

theorem bala_conjecture_one (n : ℕ) (hn : 2 ≤ n) :
    seqA n + seqA (seqA (n - seqA (seqA (n - seqA (seqA n))))) = n := by
  sorry

theorem seqA_autonomous_rec (n : ℕ) (hn : 2 ≤ n) :
    seqA n = n - seqA (seqA (n - seqA (seqA (seqA n)))) := by
  sorry

theorem reflectOrbit_two_cycle (n j : ℕ) (hn : 2 ≤ n) (hj : 1 ≤ j) :
    reflectOrbit n (2 * j + 1) = seqA n ∧ reflectOrbit n (2 * j + 2) = n - iterA 3 n := by
  sorry

theorem bala_conjecture_one_even_depth (n j : ℕ) (hn : 2 ≤ n) (hj : 1 ≤ j) :
    seqA n + iterA 2 (reflectOrbit n (2 * j)) = n := by
  sorry

theorem reflectOrbit_transient_gap (m d : ℕ) (hm : 6 ≤ m) (hd : d < Nat.fib (m - 1)) :
    reflectOrbit (Nat.fib m + d) 2 =
      reflectOrbit (Nat.fib m + d) 4 +
        (min d (Nat.fib (m - 4)) - min (d - Nat.fib (m - 3)) (Nat.fib (m - 4))) := by
  sorry

theorem reflectOrbit_all_depths_iff (n : ℕ) (hn : 2 ≤ n) :
    (seqA n + iterA 2 (reflectOrbit n 0) = n ↔ ∃ m : ℕ, 3 ≤ m ∧ n = Nat.fib m) ∧
      (seqA n + iterA 2 (reflectOrbit n 1) = n ↔ ∃ k : ℕ, k ≠ 1 ∧ n = lucas k) ∧
      (∀ j : ℕ, 1 ≤ j →
        (seqA n + iterA 2 (reflectOrbit n (2 * j + 1)) = n ↔
          n = 2 ∨ ∃ m : ℕ, 4 ≤ m ∧ Nat.fib m + Nat.fib (m - 4) ≤ n ∧ n ≤ lucas (m - 1))) := by
  sorry

theorem mirrorMap_small (M : ℕ) :
    (2 ≤ M → (mirrorMap M 1 = 1 ↔ M ≤ 5) ∧ (5 < M → 1 < mirrorMap M 1)) ∧
      (3 ≤ M → (mirrorMap M 2 < 2 ↔ M = 3) ∧
        (mirrorMap M 2 = 2 ↔ 4 ≤ M ∧ M ≤ 6) ∧ (6 < M → 2 < mirrorMap M 2)) ∧
      (4 ≤ M → (mirrorMap M 3 < 3 ↔ M = 4) ∧
        (mirrorMap M 3 = 3 ↔ 5 ≤ M ∧ M ≤ 10) ∧ (10 < M → 3 < mirrorMap M 3)) := by
  sorry

theorem mirrorMap_fib_trichotomy (M t : ℕ) (ht : 4 ≤ t) (hM : Nat.fib (t + 1) < M) :
    (mirrorMap M (Nat.fib (t + 1)) < Nat.fib (t + 1) ↔ M < 2 * Nat.fib (t + 1)) ∧
      (mirrorMap M (Nat.fib (t + 1)) = Nat.fib (t + 1) ↔
        2 * Nat.fib (t + 1) ≤ M ∧ M ≤ 2 * Nat.fib (t + 2)) ∧
      (Nat.fib (t + 1) < mirrorMap M (Nat.fib (t + 1)) ↔ 2 * Nat.fib (t + 2) < M) := by
  sorry

theorem mirrorMap_interior_trichotomy (M t y : ℕ) (ht : 4 ≤ t)
    (hlo : Nat.fib t < y) (hhi : y < Nat.fib (t + 1)) (hM : y < M) :
    (mirrorMap M y < y ↔ M < y + Nat.fib (t + 1)) ∧
      (mirrorMap M y = y ↔ y + Nat.fib (t + 1) ≤ M ∧ M ≤ y + lucas t) ∧
      (y < mirrorMap M y ↔ y + lucas t < M) := by
  sorry

theorem lowerQuad_lucas_fib (t : ℕ) (ht : 1 ≤ t) :
    lowerQuad (lucas (t - 1)) (Nat.fib (t + 2)) = 16 * (-1 : ℤ) ^ t := by
  sorry

theorem upperQuad_fib_denom (t : ℕ) :
    upperQuad (Nat.fib (t + 2)) (lucas t + Nat.fib (t + 1)) = -16 * (-1 : ℤ) ^ t := by
  sorry

theorem lowerQuad_upperQuad_ne_zero (k m : ℕ) (hm : 1 ≤ m) :
    lowerQuad k m ≠ 0 ∧ upperQuad k m ≠ 0 := by
  sorry

theorem two_param_subcritical_regime (k m : ℕ) (hk : 1 ≤ k) (hkm : k < m)
    (hq : 0 ≤ lowerQuad k m) :
    (∀ n : ℕ, 1 ≤ n → balaRhs k m n ≤ balaLhs k m n) ∧
      (∀ N B : ℕ, ∃ n : ℕ, N ≤ n ∧ balaRhs k m n + B ≤ balaLhs k m n) := by
  sorry

theorem two_param_supercritical_regime (k m : ℕ) (hk : 1 ≤ k) (hkm : k < m)
    (hq : 0 ≤ upperQuad k m) :
    (∀ n : ℕ, 1 ≤ n → balaLhs k m n ≤ balaRhs k m n) ∧
      (∀ N B : ℕ, ∃ n : ℕ, N ≤ n ∧ balaLhs k m n + B ≤ balaRhs k m n) := by
  sorry

theorem two_param_golden_dichotomy (k m : ℕ) (hk : 1 ≤ k) (hkm : k < m) :
    (∀ n : ℕ, 1 ≤ n → balaLhs k m n = balaRhs k m n) ↔ InGoldenWindow k m := by
  sorry

theorem inGoldenWindow_real_iff (k m : ℕ) (hk : 1 ≤ k) (hkm : k < m) :
    InGoldenWindow k m ↔
      5 - 2 * Real.sqrt 5 < (k : ℝ) / (m : ℝ) ∧
        (k : ℝ) / (m : ℝ) < (3 + 2 * Real.sqrt 5) / 11 := by
  sorry

theorem bala_counterexample_k10_n52 :
    balaLhs 10 19 52 = 379 ∧ balaRhs 10 19 52 = 378 := by
  sorry

theorem bala_counterexample_k28_n1 :
    balaLhs 28 55 1 = 22 ∧ balaRhs 28 55 1 = 21 := by
  sorry

theorem not_bala_conjecture_two :
    ¬ ∀ k n : ℕ, 2 ≤ k → 1 ≤ n →
      seqA ((2 * k - 1) * n - seqA (k * n)) =
        seqA ((2 * k - 1) * n - seqA ((2 * k - 1) * n -
          seqA ((2 * k - 1) * n - seqA (k * n)))) := by
  sorry

theorem bala_conjecture_two_ge (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    balaRhs k (2 * k - 1) n ≤ balaLhs k (2 * k - 1) n := by
  sorry

theorem bala_conjecture_two_iff (k : ℕ) (hk : 2 ≤ k) :
    (∀ n : ℕ, 1 ≤ n → balaLhs k (2 * k - 1) n = balaRhs k (2 * k - 1) n) ↔ k ≤ 9 := by
  sorry

theorem bala_conjecture_two_unbounded_excess (k : ℕ) (hk : 10 ≤ k) (N B : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ balaRhs k (2 * k - 1) n + B ≤ balaLhs k (2 * k - 1) n := by
  sorry

theorem bala_conjecture_two_real_cutoff_iff (k : ℕ) :
    k ≤ 9 ↔ (k : ℝ) < 5 + 2 * Real.sqrt 5 := by
  sorry

theorem bala_counterexample_k10_minimal (n : ℕ) (hn : 1 ≤ n) (hlt : n < 52) :
    balaLhs 10 19 n = balaRhs 10 19 n := by
  sorry

theorem bala_counterexample_product_minimal (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hlt : (2 * k - 1) * n < 55) :
    balaLhs k (2 * k - 1) n = balaRhs k (2 * k - 1) n := by
  sorry

theorem not_bala_conjectures :
    ¬ ∀ f : ℕ → ℕ, IsA356988 f →
      (∀ n : ℕ, 2 ≤ n → f n + f (f (n - f (f (n - f (f n))))) = n) ∧
      (∀ k n : ℕ, 2 ≤ k → 1 ≤ n →
        f ((2 * k - 1) * n - f (k * n)) =
          f ((2 * k - 1) * n - f ((2 * k - 1) * n -
            f ((2 * k - 1) * n - f (k * n))))) := by
  sorry

theorem bala_conjecture_one_any (f : ℕ → ℕ) (hf : IsA356988 f) (n : ℕ) (hn : 2 ≤ n) :
    f n + f (f (n - f (f (n - f (f n))))) = n := by
  sorry

end OeisA356988

end
