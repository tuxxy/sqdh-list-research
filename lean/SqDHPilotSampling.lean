import Mathlib

/-!
Select a seed by drawing independent seed-target pilots until one is accepted.
A seed with acceptance probability p then has weight proportional to p. This
file checks the geometric series and the resulting expected trial and failure
bounds. The input acceptance probabilities refer to a fixed witness decoder.
-/

namespace SqDH.PilotSampling

open scoped BigOperators

theorem pilot_geometric_weight {α p S : ℝ} (hα : 0 < α) (hα' : α ≤ 1) :
    (∑' t : ℕ, (1 - α) ^ t * (p / S)) = p / (α * S) := by
  have hn : ‖1 - α‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hn]
  have ha : 1 - (1 - α) = α := by ring
  rw [ha]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

theorem pilot_weights_sum {S : Type*} [Fintype S] (p : S → ℝ)
    (h : 0 < ∑ s, p s) : (∑ s, p s / (∑ t, p t)) = 1 := by
  rw [← Finset.sum_div, div_self h.ne']

/-- The factor 1/p for collecting further successes cancels the factor p
in the law of the retained seed. Seeds with p=0 have zero contribution. -/
theorem continuation_expectation_exact {S : Type*} [Fintype S] (p : S → ℝ)
    (hp : ∀ s, 0 ≤ p s) (h : 0 < ∑ s, p s) (r : ℝ) :
    (∑ s, (p s / (∑ t, p t)) * (r / p s)) =
      (r * ((Finset.univ.filter fun s => 0 < p s).card : ℝ)) / (∑ t, p t) := by
  classical
  let P := ∑ t, p t
  change (∑ s, (p s / P) * (r / p s)) = (r * ((Finset.univ.filter
    fun s => 0 < p s).card : ℝ)) / P
  have hP : P ≠ 0 := h.ne'
  have pointwise (s : S) :
      p s / P * (r / p s) = if 0 < p s then r / P else 0 := by
    by_cases hs : 0 < p s
    · rw [ite_eq_left hs]
      field_simp
    · have hzero : p s = 0 := le_antisymm (le_of_not_gt hs) (hp s)
      simp [hzero]
  simp_rw [pointwise]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Count all failed pilots and the accepted pilot, then the remaining
attempts needed at its retained seed. The total is at most N/α. -/
theorem batch_attempts_le {S : Type*} [Fintype S] (p : S → ℝ)
    (hp : ∀ s, 0 ≤ p s) (h : 0 < ∑ s, p s) (N : ℝ) (hN : 1 ≤ N) :
    (Fintype.card S : ℝ) / (∑ s, p s) +
      (∑ s, (p s / (∑ t, p t)) * ((N - 1) / p s)) ≤
      N * (Fintype.card S : ℝ) / (∑ s, p s) := by
  classical
  rw [continuation_expectation_exact p hp h, ← add_div]
  apply div_le_div_of_nonneg_right _ h.le
  have hc : ((Finset.univ.filter fun s => 0 < p s).card : ℝ) ≤ Fintype.card S := by
    exact_mod_cast (Finset.card_filter_le (s := (Finset.univ : Finset S)) (p := fun s => 0 < p s))
  have hm := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hN)
  linarith

/-- The uniform bad-seed fraction can increase by at most 1/α when selecting
through a successful pilot. -/
theorem retained_bad_le {S : Type*} [Fintype S] (p : S → ℝ) (bad : Finset S)
    (hp : ∀ s ∈ bad, p s ≤ 1) (h : 0 < ∑ s, p s) :
    (∑ s ∈ bad, p s / (∑ t, p t)) ≤ (bad.card : ℝ) / (∑ t, p t) := by
  calc
    _ ≤ ∑ _s ∈ bad, (1 : ℝ) / (∑ t, p t) :=
      Finset.sum_le_sum (fun s hs => div_le_div_of_nonneg_right (hp s hs) h.le)
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

end SqDH.PilotSampling

#print axioms SqDH.PilotSampling.pilot_geometric_weight
#print axioms SqDH.PilotSampling.pilot_weights_sum
#print axioms SqDH.PilotSampling.continuation_expectation_exact
#print axioms SqDH.PilotSampling.batch_attempts_le
#print axioms SqDH.PilotSampling.retained_bad_le
