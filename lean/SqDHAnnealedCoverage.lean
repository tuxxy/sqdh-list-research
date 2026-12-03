import Mathlib

open scoped BigOperators

/-!
Finite annealed acceptance bounds from the first two factorial moments.
The outcome type may be the product of a seed type and a target type; no
positive acceptance-density promise for each individual seed is assumed.
These are coverage/counting statements, not bounds on contraction runtime.
-/

namespace SqDH.AnnealedCoverage

/-- Singleton mass dominates the first moment minus ordered collisions. -/
theorem singleton_pointwise (z : ℕ) :
    z ≤ (if z = 1 then 1 else 0) + z * (z - 1) := by
  by_cases h0 : z = 0
  · simp [h0]
  by_cases h1 : z = 1
  · simp [h1]
  simpa [h1] using Nat.mul_le_mul_left z (show 1 ≤ z - 1 by omega)

/-- Accepting both one and two witnesses halves the collision penalty.
This is an integer inequality, including every rejected larger fiber. -/
theorem bounded_two_pointwise (z : ℕ) :
    2 * z ≤ 2 * (if 0 < z ∧ z ≤ 2 then 1 else 0) + z * (z - 1) := by
  by_cases h0 : z = 0
  · simp [h0]
  by_cases h1 : z = 1
  · simp [h1]
  by_cases h2 : z = 2
  · simp [h2]
  have rejected : ¬ (0 < z ∧ z ≤ 2) := by omega
  simpa [rejected, Nat.mul_comm] using
    Nat.mul_le_mul_left z (show 2 ≤ z - 1 by omega)

theorem singleton_count_lower
    {Ω : Type*} [Fintype Ω] (Z : Ω → ℕ) :
    (∑ ω, (Z ω : ℝ)) - (∑ ω, ((Z ω * (Z ω - 1) : ℕ) : ℝ)) ≤
      ((Finset.univ.filter fun ω => Z ω = 1).card : ℝ) := by
  classical
  have summed := Finset.sum_le_sum (s := Finset.univ)
    (fun ω _ => singleton_pointwise (Z ω))
  have counted : (∑ ω, Z ω) ≤
      (Finset.univ.filter fun ω => Z ω = 1).card +
        ∑ ω, Z ω * (Z ω - 1) := by
    simpa [Finset.sum_add_distrib] using summed
  have counted_real : (∑ ω, (Z ω : ℝ)) ≤
      ((Finset.univ.filter fun ω => Z ω = 1).card : ℝ) +
        ∑ ω, ((Z ω * (Z ω - 1) : ℕ) : ℝ) := by
    exact_mod_cast counted
  linarith

theorem bounded_two_count_lower
    {Ω : Type*} [Fintype Ω] (Z : Ω → ℕ) :
    (∑ ω, (Z ω : ℝ)) - (∑ ω, ((Z ω * (Z ω - 1) : ℕ) : ℝ)) / 2 ≤
      ((Finset.univ.filter fun ω => 0 < Z ω ∧ Z ω ≤ 2).card : ℝ) := by
  classical
  have summed := Finset.sum_le_sum (s := Finset.univ)
    (fun ω _ => bounded_two_pointwise (Z ω))
  have counted : 2 * (∑ ω, Z ω) ≤
      2 * (Finset.univ.filter fun ω => 0 < Z ω ∧ Z ω ≤ 2).card +
        ∑ ω, Z ω * (Z ω - 1) := by
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite,
      Nat.mul_comm] using summed
  have counted_real : 2 * (∑ ω, (Z ω : ℝ)) ≤
      2 * ((Finset.univ.filter fun ω => 0 < Z ω ∧ Z ω ≤ 2).card : ℝ) +
        ∑ ω, ((Z ω * (Z ω - 1) : ℕ) : ℝ) := by
    exact_mod_cast counted
  linarith

/-- The finite count version also covers an empty outcome type. -/
theorem singleton_count_of_moments
    {Ω : Type*} [Fintype Ω] (Z : Ω → ℕ) (μ H : ℝ)
    (first : (∑ ω, (Z ω : ℝ)) = (Fintype.card Ω : ℝ) * μ)
    (second : (∑ ω, ((Z ω * (Z ω - 1) : ℕ) : ℝ)) ≤
      (Fintype.card Ω : ℝ) * H * μ ^ 2) :
    (Fintype.card Ω : ℝ) * (μ - H * μ ^ 2) ≤
      ((Finset.univ.filter fun ω => Z ω = 1).card : ℝ) := by
  have h := singleton_count_lower Z
  rw [first] at h
  nlinarith

theorem bounded_two_count_of_moments
    {Ω : Type*} [Fintype Ω] (Z : Ω → ℕ) (μ H : ℝ)
    (first : (∑ ω, (Z ω : ℝ)) = (Fintype.card Ω : ℝ) * μ)
    (second : (∑ ω, ((Z ω * (Z ω - 1) : ℕ) : ℝ)) ≤
      (Fintype.card Ω : ℝ) * H * μ ^ 2) :
    (Fintype.card Ω : ℝ) * (μ - H * μ ^ 2 / 2) ≤
      ((Finset.univ.filter fun ω => 0 < Z ω ∧ Z ω ≤ 2).card : ℝ) := by
  have h := bounded_two_count_lower Z
  rw [first] at h
  nlinarith

/-- Uniform averaging over all outcomes; in the intended application these
are independently sampled seed-target pairs. -/
theorem singleton_annealed_acceptance
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Z : Ω → ℕ) (μ H : ℝ)
    (first : (∑ ω, (Z ω : ℝ)) / Fintype.card Ω = μ)
    (second : (∑ ω, ((Z ω * (Z ω - 1) : ℕ) : ℝ)) / Fintype.card Ω ≤
      H * μ ^ 2) :
    μ - H * μ ^ 2 ≤
      ((Finset.univ.filter fun ω => Z ω = 1).card : ℝ) / Fintype.card Ω := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have first' := (div_eq_iff hn.ne').mp first
  have second' := (div_le_iff₀ hn).mp second
  have lower := singleton_count_lower Z
  apply (le_div_iff₀ hn).mpr
  nlinarith

/-- After taking fifth powers, minimizing the arity-three call coefficient
reduces to maximizing x^3(1-x)^5. The maximum is at x=3/8. The certificate
below is a square times a polynomial nonnegative on the whole unit interval.
For bounded-two acceptance use x=H*μ/2, giving μ=3/(4H); for singleton
acceptance use x=H*μ, giving μ=3/(8H). -/
theorem normalized_call_coefficient_optimum
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 3 * (1 - x) ^ 5 ≤ ((3 : ℝ) / 8) ^ 3 * ((5 : ℝ) / 8) ^ 5 := by
  have hsub : 0 ≤ 1 - x := by linarith
  have certificate :
      84375 - 16777216 * x ^ 3 * (1 - x) ^ 5 =
      (8 * x - 3) ^ 2 *
        (9375 * (1 - x) ^ 6 + 106250 * x * (1 - x) ^ 5 +
          590625 * x ^ 2 * (1 - x) ^ 4 + 334476 * x ^ 3 * (1 - x) ^ 3 +
          130545 * x ^ 4 * (1 - x) ^ 2 + 31050 * x ^ 5 * (1 - x) +
          3375 * x ^ 6) := by ring
  have positive_certificate : 0 ≤ (8 * x - 3) ^ 2 *
      (9375 * (1 - x) ^ 6 + 106250 * x * (1 - x) ^ 5 +
        590625 * x ^ 2 * (1 - x) ^ 4 + 334476 * x ^ 3 * (1 - x) ^ 3 +
        130545 * x ^ 4 * (1 - x) ^ 2 + 31050 * x ^ 5 * (1 - x) +
        3375 * x ^ 6) := by positivity
  rw [← certificate] at positive_certificate
  norm_num
  linarith

theorem singleton_selected_load (H : ℝ) (hH : H ≠ 0) :
    (3 / (8 * H)) - H * (3 / (8 * H)) ^ 2 = 15 / (64 * H) := by
  field_simp
  ring

theorem bounded_two_selected_load (H : ℝ) (hH : H ≠ 0) :
    (3 / (4 * H)) - H * (3 / (4 * H)) ^ 2 / 2 = 15 / (32 * H) := by
  field_simp
  ring

/-- The fifth power of the optimized bounded-two call coefficient is one
eighth of the singleton coefficient's fifth power. This compares calls;
the different weighted-contraction costs must still be charged. -/
theorem selected_call_fifth_power_ratio (H : ℝ) (hH : H ≠ 0) :
    8 * ((3 / (4 * H)) ^ 2 / (15 / (32 * H)) ^ 5) =
      (3 / (8 * H)) ^ 2 / (15 / (64 * H)) ^ 5 := by
  field_simp
  ring

theorem bounded_two_annealed_acceptance
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Z : Ω → ℕ) (μ H : ℝ)
    (first : (∑ ω, (Z ω : ℝ)) / Fintype.card Ω = μ)
    (second : (∑ ω, ((Z ω * (Z ω - 1) : ℕ) : ℝ)) / Fintype.card Ω ≤
      H * μ ^ 2) :
    μ - H * μ ^ 2 / 2 ≤
      ((Finset.univ.filter fun ω => 0 < Z ω ∧ Z ω ≤ 2).card : ℝ) /
        Fintype.card Ω := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have first' := (div_eq_iff hn.ne').mp first
  have second' := (div_le_iff₀ hn).mp second
  have lower := bounded_two_count_lower Z
  apply (le_div_iff₀ hn).mpr
  nlinarith

end SqDH.AnnealedCoverage

#print axioms SqDH.AnnealedCoverage.singleton_pointwise
#print axioms SqDH.AnnealedCoverage.bounded_two_pointwise
#print axioms SqDH.AnnealedCoverage.singleton_annealed_acceptance
#print axioms SqDH.AnnealedCoverage.bounded_two_annealed_acceptance
#print axioms SqDH.AnnealedCoverage.normalized_call_coefficient_optimum
#print axioms SqDH.AnnealedCoverage.selected_call_fifth_power_ratio
