import Mathlib

/-!
General-arity necessary budget constraint for the normalized asymmetric
cost ledger. Here k counts the small slots; collection, graph processing
and sparse recovery respectively impose

  q*T ≤ W*B*L^k,       B*T ≤ W,       L² ≤ W.

Eliminating B and L gives q²*T⁴ ≤ W^(k+4). This is an algebraic constraint
on this specified ledger, not a lower bound against other algorithms or
an assertion about the cost of the contraction engine.
-/

namespace SqDH.GeneralBudgetConstraint

/-- Eliminate the large-base parameter without dividing by any cost. -/
theorem eliminate_large {q T W B L : ℝ} (k : ℕ)
    (hT : 0 ≤ T) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (collect : q * T ≤ W * B * L ^ k) (graph : B * T ≤ W) :
    q * T ^ 2 ≤ W ^ 2 * L ^ k := by
  calc
    q * T ^ 2 = (q * T) * T := by ring
    _ ≤ (W * B * L ^ k) * T := mul_le_mul_of_nonneg_right collect hT
    _ = (W * L ^ k) * (B * T) := by ring
    _ ≤ (W * L ^ k) * W :=
      mul_le_mul_of_nonneg_left graph (mul_nonneg hW (pow_nonneg hL k))
    _ = W ^ 2 * L ^ k := by ring

/-- The arbitrary-arity power constraint, including zero-valued costs. -/
theorem power_constraint {q T W B L : ℝ} (k : ℕ)
    (hq : 0 ≤ q) (hT : 0 ≤ T) (hW : 0 ≤ W) (_hB : 0 ≤ B) (hL : 0 ≤ L)
    (collect : q * T ≤ W * B * L ^ k) (graph : B * T ≤ W) (solve : L ^ 2 ≤ W) :
    q ^ 2 * T ^ 4 ≤ W ^ (k + 4) := by
  have hlinear := eliminate_large k hT hW hL collect graph
  have hswap : (L ^ k) ^ 2 = (L ^ 2) ^ k := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
  calc
    q ^ 2 * T ^ 4 = (q * T ^ 2) ^ 2 := by ring
    _ ≤ (W ^ 2 * L ^ k) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hq (sq_nonneg T)) hlinear 2
    _ = W ^ 4 * (L ^ 2) ^ k := by rw [mul_pow, hswap]; norm_num [← pow_mul]
    _ ≤ W ^ 4 * W ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg L) solve k) (pow_nonneg hW 4)
    _ = W ^ (k + 4) := by rw [pow_add]; ring

/-- Exact integer budgets satisfy the same constraint, with no rounding
or asymptotic interpretation. -/
theorem power_constraint_nat {q T W B L : ℕ} (k : ℕ)
    (collect : q * T ≤ W * B * L ^ k) (graph : B * T ≤ W) (solve : L ^ 2 ≤ W) :
    q ^ 2 * T ^ 4 ≤ W ^ (k + 4) := by
  have h := power_constraint (q := (q : ℝ)) (T := (T : ℝ)) (W := (W : ℝ))
    (B := (B : ℝ)) (L := (L : ℝ)) k
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast collect) (by exact_mod_cast graph) (by exact_mod_cast solve)
  exact_mod_cast h

/-- Rational cost certificates are checked exactly as rational inequalities. -/
theorem power_constraint_rat {q T W B L : ℚ} (k : ℕ)
    (hq : 0 ≤ q) (hT : 0 ≤ T) (hW : 0 ≤ W) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (collect : q * T ≤ W * B * L ^ k) (graph : B * T ≤ W) (solve : L ^ 2 ≤ W) :
    q ^ 2 * T ^ 4 ≤ W ^ (k + 4) := by
  have h := power_constraint (q := (q : ℝ)) (T := (T : ℝ)) (W := (W : ℝ))
    (B := (B : ℝ)) (L := (L : ℝ)) k
    (by exact_mod_cast hq) (by exact_mod_cast hT) (by exact_mod_cast hW)
    (by exact_mod_cast hB) (by exact_mod_cast hL)
    (by exact_mod_cast collect) (by exact_mod_cast graph) (by exact_mod_cast solve)
  exact_mod_cast h

/-- Writing m=k+2 gives the arity-m exponent m+2 in the power budget. -/
theorem arity_constraint {q T W B L : ℝ} (m : ℕ) (hm : 2 ≤ m)
    (hq : 0 ≤ q) (hT : 0 ≤ T) (hW : 0 ≤ W) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (collect : q * T ≤ W * B * L ^ (m - 2))
    (graph : B * T ≤ W) (solve : L ^ 2 ≤ W) :
    q ^ 2 * T ^ 4 ≤ W ^ (m + 2) := by
  have h := power_constraint (m - 2) hq hT hW hB hL collect graph solve
  simpa only [show m - 2 + 4 = m + 2 by omega] using h

/-- An exact natural-number family attains equality in all three budgets
and in the resulting power constraint (take T=1, B=W=L²). -/
theorem natural_boundary (k L : ℕ) :
    L ^ (k + 4) * 1 = L ^ 2 * L ^ 2 * L ^ k ∧
    L ^ 2 * 1 = L ^ 2 ∧
    (L ^ (k + 4)) ^ 2 * 1 ^ 4 = (L ^ 2) ^ (k + 4) := by
  refine ⟨?_, by simp, ?_⟩
  · rw [pow_add]
    ring
  · simp only [one_pow, mul_one, ← pow_mul]
    rw [Nat.mul_comm (k + 4) 2]

end SqDH.GeneralBudgetConstraint

#print axioms SqDH.GeneralBudgetConstraint.eliminate_large
#print axioms SqDH.GeneralBudgetConstraint.power_constraint
#print axioms SqDH.GeneralBudgetConstraint.power_constraint_nat
#print axioms SqDH.GeneralBudgetConstraint.power_constraint_rat
#print axioms SqDH.GeneralBudgetConstraint.arity_constraint
#print axioms SqDH.GeneralBudgetConstraint.natural_boundary
