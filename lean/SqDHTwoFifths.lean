import SqDHRoundedAttemptBudget
import SqDHTrialComposition

/-!
Normalize the charged arity-three cost model using its real-valued means.
The eventual bound takes the per-stage costs and the restart bound as
hypotheses. These costs must refer to the same trial.
-/

open Filter

namespace SqDH.TwoFifths

noncomputable def smallMean (c q : ℝ) : ℝ := c * q ^ (1 / 5 : ℝ)

noncomputable def largeMean (c q : ℝ) : ℝ := smallMean c q ^ 2

theorem load_eq {c q : ℝ} (hq : 0 < q) :
    largeMean c q ^ 2 * smallMean c q / q = c ^ 5 := by
  have root : (q ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    norm_num
  calc
    _ = c ^ 5 * (q ^ (1 / 5 : ℝ)) ^ (5 : ℕ) / q := by
      unfold largeMean smallMean
      ring
    _ = _ := by rw [root, mul_div_cancel_right₀ _ hq.ne']

theorem largeMean_eq {c q : ℝ} (hq : 0 ≤ q) :
    largeMean c q = c ^ 2 * q ^ (2 / 5 : ℝ) := by
  have root : (q ^ (1 / 5 : ℝ)) ^ (2 : ℕ) = q ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
    norm_num
  rw [largeMean, smallMean, mul_pow, root]

/-- Sum every attempted contraction and the charge for setup, graph
processing, and residual recovery at the specified means. -/
noncomputable def trialCharge (c q T H : ℝ) : ℝ :=
  let B := largeMean c q
  let L := smallMean c q
  (Nat.ceil (8 * (Nat.ceil (16 * B) : ℝ) / (B ^ 2 * L / q)) : ℝ) * T +
    (1 + B + L ^ 2) * H

theorem trialCharge_nonneg {c q T H : ℝ} (hT : 0 ≤ T) (hH : 0 ≤ H) :
    0 ≤ trialCharge c q T H := by
  unfold trialCharge largeMean
  positivity

theorem trialCharge_le {c q T H U : ℝ} (hc : 0 < c) (hq : 1 ≤ q)
    (hB : 1 ≤ largeMean c q) (hT : 0 ≤ T)
    (hTU : T ≤ U) (hHU : H ≤ U) :
    trialCharge c q T H ≤
      (136 * c ^ 2 / c ^ 5 + 2 + 2 * c ^ 2) * (q ^ (2 / 5 : ℝ) * U) := by
  have hq0 : 0 < q := by linarith
  have hc5 : 0 < c ^ 5 := by positivity
  have hU : 0 ≤ U := hT.trans hTU
  have hqpow : 1 ≤ q ^ (2 / 5 : ℝ) := Real.one_le_rpow hq (by norm_num)
  have hCollect := SqDH.RoundedAttemptBudget.capped_attempt_work hB hc5 hT
  have hGraph : 0 ≤ 1 + largeMean c q + smallMean c q ^ 2 := by
    unfold largeMean
    positivity
  have hCalls : 0 ≤ 136 * largeMean c q / c ^ 5 + 1 := by
    unfold largeMean
    positivity
  unfold trialCharge
  dsimp only
  rw [load_eq hq0]
  calc
    _ ≤ (136 * largeMean c q / c ^ 5 + 1) * U +
        (1 + largeMean c q + smallMean c q ^ 2) * U :=
      add_le_add (hCollect.trans (mul_le_mul_of_nonneg_left hTU hCalls))
        (mul_le_mul_of_nonneg_left hHU hGraph)
    _ ≤ _ := by
      rw [← largeMean, largeMean_eq hq0.le]
      let x := q ^ (2 / 5 : ℝ) * U
      let a := 136 * c ^ 2 / c ^ 5 + 2 * c ^ 2
      have h : U ≤ x := by simpa [x] using mul_le_mul_of_nonneg_right hqpow hU
      calc
        _ = a * x + 2 * U := by dsimp [a, x]; ring
        _ ≤ a * x + 2 * x :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
        _ = _ := by dsimp [a, x]; ring

/-- Upper-bound interpretation of the factor q^o(1) used in the ledger. -/
def SubpowerBound (cost : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, cost q ≤ q ^ ε

/-- Given the charged trial model, a positive uniform lower bound on
success, and the expected-work bound from independent restarts, every
exponent strictly above 2/5 eventually bounds expected work. -/
theorem eventually_expected_work_le
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (T H p work : ℝ → ℝ)
    (hT : SubpowerBound T) (hH : SubpowerBound H)
    (trial : ∀ᶠ q in atTop,
      0 ≤ T q ∧ 0 ≤ H q ∧ s ≤ p q ∧ work q ≤ trialCharge c q (T q) (H q) / p q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, work q ≤ q ^ (2 / 5 + ε : ℝ) := by
  intro ε hε
  let C := 136 * c ^ 2 / c ^ 5 + 2 + 2 * c ^ 2
  have hhalf : 0 < ε / 2 := by positivity
  have hSmall : ∀ᶠ q : ℝ in atTop, 1 / c ≤ q ^ (1 / 5 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually
      (eventually_ge_atTop _)
  have hConstant : ∀ᶠ q : ℝ in atTop, C / s ≤ q ^ (ε / 2) :=
    (tendsto_rpow_atTop hhalf).eventually (eventually_ge_atTop _)
  filter_upwards [trial, eventually_ge_atTop (1 : ℝ), hSmall, hConstant,
    hT (ε / 2) hhalf, hH (ε / 2) hhalf] with q htrial hq hroot hconst hTq hHq
  obtain ⟨hT0, hH0, hp, hwork⟩ := htrial
  have hL : 1 ≤ smallMean c q := by
    have h := mul_le_mul_of_nonneg_left hroot hc.le
    rwa [mul_one_div_cancel hc.ne'] at h
  have hB : 1 ≤ largeMean c q := by
    simpa only [one_pow, largeMean] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL 2
  have hq0 : 0 < q := by linarith
  have hbound := trialCharge_le hc hq hB hT0 hTq hHq
  calc
    work q ≤ trialCharge c q (T q) (H q) / p q := hwork
    _ ≤ trialCharge c q (T q) (H q) / s :=
      div_le_div_of_nonneg_left (trialCharge_nonneg hT0 hH0) hs hp
    _ ≤ (C * (q ^ (2 / 5 : ℝ) * q ^ (ε / 2))) / s :=
      div_le_div_of_nonneg_right hbound hs.le
    _ = (C / s) * (q ^ (2 / 5 : ℝ) * q ^ (ε / 2)) := by ring
    _ ≤ q ^ (ε / 2) * (q ^ (2 / 5 : ℝ) * q ^ (ε / 2)) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = q ^ (2 / 5 + ε : ℝ) := by
      rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]
      congr 1
      ring

noncomputable def acceptedRows (c q : ℝ) : ℕ := Nat.ceil (16 * largeMean c q)

noncomputable def recoveryRows (c q : ℝ) : ℕ := Nat.floor (2 * smallMean c q) + 1

theorem eventually_batch_sizes {c : ℝ} (hc : 0 < c) : ∀ᶠ q : ℝ in atTop,
    0 < q ∧ (4 : ℝ) ≤ acceptedRows c q ∧ 4 * (recoveryRows c q : ℝ) ≤ q := by
  have root : ∀ᶠ q : ℝ in atTop, 1 / c ≤ q ^ (1 / 5 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually
      (eventually_ge_atTop _)
  have other : ∀ᶠ q : ℝ in atTop, 16 * c ≤ q ^ (4 / 5 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).eventually
      (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (8 : ℝ), root, other] with q hq hroot hother
  have hq0 : 0 < q := by linarith
  have hL : 1 ≤ smallMean c q := by
    have h := mul_le_mul_of_nonneg_left hroot hc.le
    rwa [mul_one_div_cancel hc.ne'] at h
  have hB : 1 ≤ largeMean c q := by
    simpa only [one_pow, largeMean] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL 2
  refine ⟨hq0, ?_, ?_⟩
  · have h := Nat.le_ceil (16 * largeMean c q)
    unfold acceptedRows
    linarith
  · have h := mul_le_mul_of_nonneg_right hother
      (Real.rpow_nonneg hq0.le (1 / 5 : ℝ))
    rw [← Real.rpow_add hq0, show (4 / 5 : ℝ) + 1 / 5 = 1 by norm_num,
      Real.rpow_one] at h
    have hscale : 16 * smallMean c q ≤ q := by simpa [smallMean, mul_assoc] using h
    have hfloor := Nat.floor_le (show 0 ≤ 2 * smallMean c q by linarith)
    unfold recoveryRows
    push_cast
    linarith

/-- Compose the stated arity-three success bound with the rounded charge
and geometric restarts. The stage success and per-trial charge enter
as hypotheses about the implementation. -/
theorem eventually_restart_work_le {c : ℝ} (hc : 0 < c)
    (T H p : ℝ → ℝ) (charge : ℝ → ℕ → ℝ)
    (hT : SubpowerBound T) (hH : SubpowerBound H)
    (trial : ∀ᶠ q in atTop, 0 ≤ T q ∧ 0 ≤ H q ∧ p q ≤ 1 ∧
      (3 / 4 : ℝ) * (1 - 2 / (acceptedRows c q : ℝ)) *
        (1 - 2 * (recoveryRows c q : ℝ) / q) ≤ p q ∧
      ∀ j, 0 ≤ charge q j ∧ charge q j ≤ trialCharge c q (T q) (H q)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop,
      (∑' j : ℕ, (1 - p q) ^ j * charge q j) ≤ q ^ (2 / 5 + ε : ℝ) := by
  apply eventually_expected_work_le hc (by norm_num : (0 : ℝ) < 3 / 16) T H p _ hT hH
  filter_upwards [trial, eventually_batch_sizes hc] with q qTrial sizes
  obtain ⟨T0, H0, p1, pLB, hcharge⟩ := qTrial
  obtain ⟨q0, accepted, rows⟩ := sizes
  have hp := (SqDH.TrialComposition.success_constant accepted q0 rows).trans pLB
  exact ⟨T0, H0, hp, SqDH.TrialComposition.restart_work_le (by linarith) p1 _ hcharge⟩

end SqDH.TwoFifths

#print axioms SqDH.TwoFifths.load_eq
#print axioms SqDH.TwoFifths.trialCharge_le
#print axioms SqDH.TwoFifths.eventually_expected_work_le
#print axioms SqDH.TwoFifths.eventually_restart_work_le
