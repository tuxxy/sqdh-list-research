import Mathlib

/-!
Ceiling arithmetic for the capped arity-three relation batch. The
quantities B, L, μ and T are charged real parameters; no contractor
runtime bound is supplied here.
-/

namespace SqDH.RoundedAttemptBudget

/-- `N = ⌈16B⌉` and `M = ⌈8N/μ⌉` keep the collection charge within
the displayed constant times `B/μ`, including both ceiling costs. -/
theorem capped_attempt_work
    {B μ T : ℝ} (hB : 1 ≤ B) (hμ : 0 < μ) (hT : 0 ≤ T) :
    ((Nat.ceil (8 * (Nat.ceil (16 * B) : ℝ) / μ) : ℝ) * T) ≤
      (136 * B / μ + 1) * T := by
  have hB0 : 0 ≤ 16 * B := by positivity
  have hN : (Nat.ceil (16 * B) : ℝ) < 16 * B + 1 :=
    Nat.ceil_lt_add_one hB0
  have hNbudget : (Nat.ceil (16 * B) : ℝ) ≤ 17 * B := by
    nlinarith
  have hratio : 8 * (Nat.ceil (16 * B) : ℝ) / μ ≤ 136 * B / μ := by
    apply div_le_div_of_nonneg_right _ hμ.le
    nlinarith only [hNbudget]
  have hratio0 : 0 ≤ 8 * (Nat.ceil (16 * B) : ℝ) / μ := by positivity
  have hM : (Nat.ceil (8 * (Nat.ceil (16 * B) : ℝ) / μ) : ℝ) <
      8 * (Nat.ceil (16 * B) : ℝ) / μ + 1 :=
    Nat.ceil_lt_add_one hratio0
  exact mul_le_mul_of_nonneg_right (by linarith) hT

/-- Substituting the asymmetric sampling density `μ = B²L^k/q` turns
the leading factor `B/μ` into `q/(B L^k)`. -/
theorem sampling_density_substitution
    {q B L μ : ℝ} (k : ℕ) (hq : 0 < q) (hB : 0 < B) (hL : 0 < L)
    (density : μ = B ^ 2 * L ^ k / q) :
    B / μ = q / (B * L ^ k) := by
  rw [density]
  have hLpow : L ^ k ≠ 0 := pow_ne_zero k hL.ne'
  field_simp

/-- The rounded charge in the variables used by the construction note. -/
theorem capped_attempt_work_asymmetric
    {q B L T : ℝ} (k : ℕ) (hq : 0 < q) (hB : 1 ≤ B)
    (hL : 0 < L) (hT : 0 ≤ T) :
    ((Nat.ceil (8 * (Nat.ceil (16 * B) : ℝ) /
      (B ^ 2 * L ^ k / q)) : ℝ) * T) ≤
      (136 * q / (B * L ^ k) + 1) * T := by
  have hBpos : 0 < B := by linarith
  have hμ : 0 < B ^ 2 * L ^ k / q := by positivity
  have h := capped_attempt_work hB hμ hT
  have hcoeff : 136 * B / (B ^ 2 * L ^ k / q) =
      136 * q / (B * L ^ k) := by
    calc
      _ = 136 * (B / (B ^ 2 * L ^ k / q)) := by ring
      _ = 136 * (q / (B * L ^ k)) := by
        rw [sampling_density_substitution k hq hBpos hL rfl]
      _ = _ := by ring
  rw [hcoeff] at h
  exact h

end SqDH.RoundedAttemptBudget

#print axioms SqDH.RoundedAttemptBudget.capped_attempt_work
#print axioms SqDH.RoundedAttemptBudget.sampling_density_substitution
#print axioms SqDH.RoundedAttemptBudget.capped_attempt_work_asymmetric
