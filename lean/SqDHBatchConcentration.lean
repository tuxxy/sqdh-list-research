import Mathlib

/-!
Finite capped-batch concentration. The moment hypotheses are explicit:
this file does not derive them from a sampler or a contraction engine.
-/

namespace SqDH.BatchConcentration

open scoped BigOperators

/-- If the accepted-row count has mean at least twice the target count
and variance at most its mean, fewer than the target count occurs in at
most a `2/N` fraction of outcomes. The integer-valued count is represented
by a real function so the theorem also covers weighted counts. -/
theorem batch_failure_count
    {Ω : Type*} [Fintype Ω] (X : Ω → ℝ) (μ N : ℝ)
    (hN : 0 < N) (hmean : 2 * N ≤ μ)
    (hvariance : ∑ ω, (X ω - μ) ^ 2 ≤ (Fintype.card Ω : ℝ) * μ) :
    N * ((Finset.univ.filter fun ω => X ω < N).card : ℝ) ≤
      2 * (Fintype.card Ω : ℝ) := by
  classical
  let bad := (Finset.univ.filter fun ω => X ω < N)
  have hμ : 0 < μ := by linarith
  have hpoint (ω : Ω) (hω : ω ∈ bad) : (μ / 2) ^ 2 ≤ (X ω - μ) ^ 2 := by
    have hx : X ω < N := (Finset.mem_filter.mp hω).2
    have hgap : μ / 2 ≤ μ - X ω := by linarith
    have hsquare := mul_nonneg
      (show 0 ≤ (μ - X ω) - μ / 2 by linarith)
      (show 0 ≤ (μ - X ω) + μ / 2 by linarith)
    nlinarith only [hsquare]
  have hsum : (bad.card : ℝ) * (μ / 2) ^ 2 ≤
      ∑ ω ∈ bad, (X ω - μ) ^ 2 := by
    calc
      (bad.card : ℝ) * (μ / 2) ^ 2 = ∑ _ω ∈ bad, (μ / 2) ^ 2 := by simp
      _ ≤ ∑ ω ∈ bad, (X ω - μ) ^ 2 :=
        Finset.sum_le_sum fun ω hω => hpoint ω hω
  have hsub : (∑ ω ∈ bad, (X ω - μ) ^ 2) ≤ ∑ ω, (X ω - μ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun ω _ _ => sq_nonneg _)
  have hquad : (bad.card : ℝ) * μ ^ 2 ≤
      4 * (Fintype.card Ω : ℝ) * μ := by
    nlinarith only [hsum, hsub, hvariance]
  have hlinear : (bad.card : ℝ) * μ ≤ 4 * (Fintype.card Ω : ℝ) := by
    by_contra h
    have hlt : 4 * (Fintype.card Ω : ℝ) < (bad.card : ℝ) * μ := lt_of_not_ge h
    have hpositive : 0 < ((bad.card : ℝ) * μ - 4 * (Fintype.card Ω : ℝ)) * μ :=
      mul_pos (by linarith) hμ
    nlinarith only [hquad, hpositive]
  have hnonneg : (0 : ℝ) ≤ bad.card := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hmean hnonneg
  change N * (bad.card : ℝ) ≤ 2 * (Fintype.card Ω : ℝ)
  nlinarith only [hlinear, hscaled]

end SqDH.BatchConcentration

#print axioms SqDH.BatchConcentration.batch_failure_count
