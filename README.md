# oeis-a356988

Lean 4 formalization resolving Conjecture 1 (affirmatively) and Conjecture 2 (negatively, with exact threshold classification) of Peter Bala (September 8, 2022) on [OEIS A356988](https://oeis.org/A356988), the meta-nested recurrence `a(1) = 1`, `a(n) = n - a^[2](n - a^[3](n - 1))` for `n >= 2`.

## Main results

All definitions and proofs sit in `namespace OeisA356988` in [`OeisA356988.lean`](OeisA356988.lean) (`3,419` lines, importing only `Mathlib.Analysis.Real.Sqrt` and `Mathlib.Data.Nat.Fib.Basic`; `12` computable tactic-free public definitions and `50` exported theorems using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`), with a companion paper in [`paper/oeis_a356988.pdf`](paper/oeis_a356988.pdf):

- **Computable realization, Fibonacci--Lucas blocks, and density oscillation** (`seqA_rec`, `isA356988_seqA`, `isA356988_unique`, `seqA_fib_add`, `iterA_fib_add`, `iterA_plateau_iff`, `seqA_fib_multiples`, `seqA_lucas_multiples`, `seqA_ratio_bounds`, `seqA_fib_ratio_limit`, `seqA_lucas_ratio_limit`, `seqA_ratio_nonconvergent`, `OeisA356988.lean#L319`--`#L1270`): primitive-recursive existence and `a(0)`-independent uniqueness, exact plateau and unit-slope ramp formulas for `a` and all iterates `a^[r]`, all ten Fibonacci and Lucas multiple evaluations, and non-convergence of `a(n)/n` between `(sqrt 5 - 1)/2` and `(5 + sqrt 5)/10`.
- **Proof of Conjecture 1 and all-depth reflection dynamics** (`bala_conjecture_one`, `seqA_autonomous_rec`, `reflectOrbit_two_cycle`, `bala_conjecture_one_even_depth`, `reflectOrbit_transient_gap`, `reflectOrbit_all_depths_iff`, `bala_conjecture_one_any`, `OeisA356988.lean#L1307`--`#L1522` and `#L3400`): `a(n) + a^[2](n - a^[2](n - a^[2](n))) = n` for all `n >= 2` and every realization of `IsA356988`, the autonomous equation `a(n) = n - a^[2](n - a^[3](n))`, eventual period-2 dynamics of `T_n(x) = n - a^[2](x)`, and exact depth criteria for all `q >= 0`.
- **Mirror trichotomy and two-parameter golden-ratio dichotomy** (`mirrorMap_small`, `mirrorMap_fib_trichotomy`, `mirrorMap_interior_trichotomy`, `lowerQuad_lucas_fib`, `upperQuad_fib_denom`, `lowerQuad_upperQuad_ne_zero`, `two_param_subcritical_regime`, `two_param_supercritical_regime`, `two_param_golden_dichotomy`, `inGoldenWindow_real_iff`, `OeisA356988.lean#L1843`--`#L3013`): for `1 <= k < m`, `a(m*n - a(k*n)) = a(m*n - a(m*n - a(m*n - a(k*n))))` holds for all `n >= 1` iff `k^2 - 10*k*m + 5*m^2 < 0` and `11*k^2 - 6*k*m - m^2 < 0`, equivalently `5 - 2*sqrt 5 < k/m < (3 + 2*sqrt 5)/11`, with universal one-sided inequalities and unbounded drift outside the open cone.
- **Disproof, sharp `k <= 9` cutoff, and minimal counterexamples for Conjecture 2** (`bala_counterexample_k10_n52`, `bala_counterexample_k28_n1`, `not_bala_conjecture_two`, `bala_conjecture_two_ge`, `bala_conjecture_two_iff`, `bala_conjecture_two_unbounded_excess`, `bala_conjecture_two_real_cutoff_iff`, `bala_counterexample_k10_minimal`, `bala_counterexample_product_minimal`, `not_bala_conjectures`, `OeisA356988.lean#L3080`--`#L3388`): refutation at `(k, n) = (10, 52)` (`379 != 378`, minimal `k` and minimal `n` at `k = 10`) and `(k, n) = (28, 1)` (`m = 55`, `22 != 21`, minimal `(2*k - 1)*n`), and equivalence of Conjecture 2 for fixed `k >= 2` with `k <= 9` (`k < 5 + 2*sqrt 5`).

## Build and verify

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
```

Specification checking uses [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), and [`comparator.json`](comparator.json).

## License

Licensed under Apache-2.0; see [`LICENSE`](LICENSE).
