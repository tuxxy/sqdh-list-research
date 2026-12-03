import Mathlib

/-!
Finite summation step in the ball-deletion graph argument. The theorem
accepts the per-ball boundary and total residual-volume inequalities as
hypotheses. It does not construct the balls or establish their radius.
-/

namespace SqDH.GraphBoundaryBudget

open scoped BigOperators

/-- Per-ball boundary at most one eighth of volume, together with total
volume at most twice the edge count, bounds all discarded boundary edges
by one quarter of the observed edge count. -/
theorem boundary_sum_le_quarter
    {B : Type*} [DecidableEq B] (balls : Finset B)
    (boundary volume : B → ℕ) (N : ℕ)
    (per_ball : ∀ b ∈ balls, 8 * boundary b ≤ volume b)
    (total_volume : (∑ b ∈ balls, volume b) ≤ 2 * N) :
    (∑ b ∈ balls, boundary b) ≤ N / 4 := by
  have hsum : (∑ b ∈ balls, 8 * boundary b) ≤
      (∑ b ∈ balls, volume b) :=
    Finset.sum_le_sum fun b hb => per_ball b hb
  simp only [← Finset.mul_sum] at hsum
  omega

end SqDH.GraphBoundaryBudget

#print axioms SqDH.GraphBoundaryBudget.boundary_sum_le_quarter
