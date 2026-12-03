import Mathlib

/-!
Sequential composition of finite trial events, and the expected charge of
restarting. Stage bounds are conditional on preceding outcomes.
-/

open scoped BigOperators

namespace SqDH.TrialComposition

def successfulRuns {S A R : Type*}
    (good : Finset S) (collected : S → Finset A) (recovered : S → A → Finset R) :
    Finset (Σ _ : S, Σ _ : A, R) :=
  good.sigma fun s => (collected s).sigma (recovered s)

/-- Multiply three conditional lower bounds under the uniform product
experiment. The latter two events may depend on the preceding choices. -/
theorem staged_success_count
    {S A R : Type*} [Fintype S] [Fintype A] [Fintype R]
    (good : Finset S) (collected : S → Finset A) (recovered : S → A → Finset R)
    {α β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (seed : α * (Fintype.card S : ℝ) ≤ good.card)
    (batch : ∀ s ∈ good, β * (Fintype.card A : ℝ) ≤ (collected s).card)
    (readout : ∀ s ∈ good, ∀ b ∈ collected s,
      γ * (Fintype.card R : ℝ) ≤ (recovered s b).card) :
    α * β * γ * ((Fintype.card S : ℝ) * Fintype.card A * Fintype.card R) ≤
      (successfulRuns good collected recovered).card := by
  let a := β * (Fintype.card A : ℝ)
  let r := γ * (Fintype.card R : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have perSeed (s : S) (hs : s ∈ good) :
      a * r ≤ ∑ b ∈ collected s, ((recovered s b).card : ℝ) := by
    calc
      _ ≤ ((collected s).card : ℝ) * r :=
        mul_le_mul_of_nonneg_right (batch s hs) hr
      _ = ∑ _b ∈ collected s, r := by simp
      _ ≤ _ := Finset.sum_le_sum (readout s hs)
  calc
    _ = (α * (Fintype.card S : ℝ)) * (a * r) := by dsimp [a, r]; ring
    _ ≤ (good.card : ℝ) * (a * r) :=
      mul_le_mul_of_nonneg_right seed (mul_nonneg ha hr)
    _ = ∑ _s ∈ good, a * r := by simp
    _ ≤ ∑ s ∈ good, ∑ b ∈ collected s, ((recovered s b).card : ℝ) :=
      Finset.sum_le_sum perSeed
    _ = _ := by simp [successfulRuns, Finset.card_sigma]

theorem success_constant {N n q : ℝ} (hN : 4 ≤ N)
    (hq : 0 < q) (size : 4 * n ≤ q) :
    3 / 16 ≤ (3 / 4 : ℝ) * (1 - 2 / N) * (1 - 2 * n / q) := by
  have hN0 : 0 < N := by linarith
  have one : (1 / 2 : ℝ) ≤ 1 - 2 / N := by
    have h := (div_le_iff₀ hN0).mpr (show (2 : ℝ) ≤ (1 / 2) * N by linarith)
    linarith
  have two : (1 / 2 : ℝ) ≤ 1 - 2 * n / q := by
    have h := (div_le_iff₀ hq).mpr (show 2 * n ≤ (1 / 2) * q by linarith)
    linarith
  have h := mul_le_mul one two (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (le_trans (by norm_num) one)
  nlinarith only [h]

/-- If attempt j is reached with probability (1-p)^j and its conditional
expected charge is at most B, the expected total charge is at most B/p. -/
theorem restart_work_le {p B : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (charge : ℕ → ℝ) (cost : ∀ j, 0 ≤ charge j ∧ charge j ≤ B) :
    (∑' j : ℕ, (1 - p) ^ j * charge j) ≤ B / p := by
  have hfail : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hnorm : ‖1 - p‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hfail]; linarith
  have major : Summable (fun j : ℕ => (1 - p) ^ j * B) :=
    (summable_geometric_of_norm_lt_one hnorm).mul_right B
  have upper (j : ℕ) : (1 - p) ^ j * charge j ≤ (1 - p) ^ j * B :=
    mul_le_mul_of_nonneg_left (cost j).2 (pow_nonneg hfail _)
  have minor : Summable (fun j : ℕ => (1 - p) ^ j * charge j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hfail _) (cost j).1) upper major
  calc
    _ ≤ ∑' j : ℕ, (1 - p) ^ j * B := minor.tsum_le_tsum upper major
    _ = _ := by
      rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hnorm, sub_sub_cancel]
      ring

end SqDH.TrialComposition

#print axioms SqDH.TrialComposition.staged_success_count
#print axioms SqDH.TrialComposition.success_constant
#print axioms SqDH.TrialComposition.restart_work_le
