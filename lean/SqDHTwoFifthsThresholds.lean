import SqDHTwoFifths

/-!
Use the integer hash thresholds from the construction note. Their actual
means are at most the nominal means and lose less than one point when
the hash modulus is at least the group order.
-/

open Filter

namespace SqDH.TwoFifthsThresholds

open SqDH.TwoFifths

noncomputable def threshold (q h desired : ℝ) : ℕ :=
  Nat.floor (h * desired / q)

noncomputable def mean (q h desired : ℝ) : ℝ :=
  (q / h) * (threshold q h desired : ℝ)

theorem mean_bounds {q h desired : ℝ} (hq : 0 < q) (hh : q ≤ h)
    (hx : 0 ≤ desired) :
    desired - 1 ≤ mean q h desired ∧ mean q h desired ≤ desired := by
  have hh0 : 0 < h := hq.trans_le hh
  let x := h * desired / q
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hscale : (q / h) * x = desired := by
    dsimp [x]
    field_simp
  have upper := mul_le_mul_of_nonneg_left (Nat.floor_le hx0) (by positivity : 0 ≤ q / h)
  have lower := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one x).le
    (by positivity : 0 ≤ q / h)
  change (q / h) * (threshold q h desired : ℝ) ≤ (q / h) * x at upper
  change (q / h) * x ≤ (q / h) * ((threshold q h desired : ℝ) + 1) at lower
  rw [hscale] at upper lower
  have ratio : q / h ≤ 1 := (div_le_one hh0).mpr hh
  unfold mean
  rw [mul_add, mul_one] at lower
  exact ⟨by linarith only [lower, ratio], upper⟩

theorem threshold_le_modulus {q h desired : ℝ} (hq : 0 < q) (hh : q ≤ h)
    (hx : 0 ≤ desired) (within : desired ≤ q) :
    (threshold q h desired : ℝ) ≤ h := by
  have hh0 : 0 < h := hq.trans_le hh
  unfold threshold
  apply (Nat.floor_le (by positivity)).trans
  apply (div_le_iff₀ hq).mpr
  exact mul_le_mul_of_nonneg_left within hh0.le

noncomputable def roundedSmall (c q h : ℝ) : ℝ := mean q h (smallMean c q)

noncomputable def roundedLarge (c q h : ℝ) : ℝ := mean q h (largeMean c q)

noncomputable def roundedLoad (c q h : ℝ) : ℝ :=
  roundedLarge c q h ^ 2 * roundedSmall c q h / q

theorem load_bounds {c q h : ℝ} (hq : 0 < q) (hh : q ≤ h)
    (large : 2 ≤ smallMean c q) :
    c ^ 5 / 8 ≤ roundedLoad c q h ∧ roundedLoad c q h ≤ c ^ 5 := by
  have hL : 0 ≤ smallMean c q := by linarith
  have hB : 2 ≤ largeMean c q := by
    unfold largeMean
    nlinarith only [mul_nonneg (by linarith : 0 ≤ smallMean c q - 2) hL, large]
  obtain ⟨B₀, B₁⟩ := mean_bounds hq hh (by linarith : 0 ≤ largeMean c q)
  obtain ⟨L₀, L₁⟩ := mean_bounds hq hh hL
  change largeMean c q - 1 ≤ roundedLarge c q h at B₀
  change roundedLarge c q h ≤ largeMean c q at B₁
  change smallMean c q - 1 ≤ roundedSmall c q h at L₀
  change roundedSmall c q h ≤ smallMean c q at L₁
  have Bhalf : largeMean c q / 2 ≤ roundedLarge c q h := by linarith
  have Lhalf : smallMean c q / 2 ≤ roundedSmall c q h := by linarith
  have Bhalf₀ : 0 ≤ largeMean c q / 2 := by linarith
  have Lhalf₀ : 0 ≤ smallMean c q / 2 := by linarith
  have Bpos := Bhalf₀.trans Bhalf
  have Lpos := Lhalf₀.trans Lhalf
  have lo : (largeMean c q / 2) ^ 2 * (smallMean c q / 2) ≤
      roundedLarge c q h ^ 2 * roundedSmall c q h :=
    mul_le_mul (pow_le_pow_left₀ Bhalf₀ Bhalf 2) Lhalf Lhalf₀ (sq_nonneg _)
  have hi : roundedLarge c q h ^ 2 * roundedSmall c q h ≤
      largeMean c q ^ 2 * smallMean c q :=
    mul_le_mul (pow_le_pow_left₀ Bpos B₁ 2) L₁ Lpos (sq_nonneg _)
  constructor
  · calc
      _ = ((largeMean c q / 2) ^ 2 * (smallMean c q / 2)) / q := by
        rw [← load_eq hq]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right lo hq.le
  · unfold roundedLoad
    rw [← load_eq hq]
    exact div_le_div_of_nonneg_right hi hq.le

/-- The nominal row budgets safely cover the observed integer counts at
the smaller rounded means. There are enough pivots for the recovery rows
whenever the nominal small mean is at least one. -/
theorem nominal_row_budgets {c q : ℝ} (hL : 1 ≤ smallMean c q)
    {vertices columns : ℕ}
    (hv : (vertices : ℝ) ≤ 4 * largeMean c q)
    (hs : (columns : ℝ) ≤ 2 * smallMean c q) :
    vertices ≤ acceptedRows c q / 4 ∧ columns < recoveryRows c q ∧
      recoveryRows c q ≤ acceptedRows c q / 2 := by
  have hN := Nat.le_ceil (16 * largeMean c q)
  have hn := Nat.floor_le (by linarith : 0 ≤ 2 * smallMean c q)
  have Bge : smallMean c q ≤ largeMean c q := by
    unfold largeMean
    nlinarith only [mul_nonneg (by linarith : 0 ≤ smallMean c q - 1)
      (by linarith : 0 ≤ smallMean c q)]
  have hVertices : 4 * vertices ≤ acceptedRows c q := by
    unfold acceptedRows
    exact_mod_cast (show 4 * (vertices : ℝ) ≤ (Nat.ceil (16 * largeMean c q) : ℝ) by
      linarith only [hv, hN])
  have hRows : 2 * recoveryRows c q ≤ acceptedRows c q := by
    unfold recoveryRows acceptedRows
    exact_mod_cast (show 2 * ((Nat.floor (2 * smallMean c q) : ℝ) + 1) ≤
      (Nat.ceil (16 * largeMean c q) : ℝ) by linarith only [hL, Bge, hn, hN])
  have hColumns : columns ≤ Nat.floor (2 * smallMean c q) := Nat.le_floor hs
  have enoughRows : recoveryRows c q ≤ acceptedRows c q / 2 := by omega
  exact ⟨by omega, Nat.lt_succ_of_le hColumns, enoughRows⟩

theorem eventual_hash_budgets {c : ℝ} (hc : 0 < c) (smallConstant : c ≤ 1 / 4) :
    ∀ᶠ q : ℝ in atTop, ∀ h : ℝ, q ≤ h →
      (threshold q h (smallMean c q) : ℝ) ≤ h ∧
      (threshold q h (largeMean c q) : ℝ) ≤ h ∧
      864 ≤ roundedSmall c q h ∧ 864 ≤ roundedLarge c q h ∧
      roundedLoad c q h * (1 + 1 / roundedLarge c q h) ^ 2 *
        (1 + 1 / roundedSmall c q h) ≤ 1 / 32 := by
  have root : ∀ᶠ q : ℝ in atTop, 865 / c ≤ q ^ (1 / 5 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually
      (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (1 : ℝ), root] with q hq hroot
  intro h hh
  have hq0 : 0 < q := by linarith
  have hcp : c ≤ 1 := by linarith
  have Llarge : 865 ≤ smallMean c q := by
    have hmul := mul_le_mul_of_nonneg_left hroot hc.le
    change c * (865 / c) ≤ smallMean c q at hmul
    rwa [show c * (865 / c) = 865 by field_simp] at hmul
  have Lq : smallMean c q ≤ q := by
    have hpow : q ^ (1 / 5 : ℝ) ≤ q ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
    rw [Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_right hcp (Real.rpow_nonneg hq0.le (1 / 5 : ℝ))
    exact (by simpa [smallMean] using hmul : smallMean c q ≤ q ^ (1 / 5 : ℝ)).trans hpow
  have Bq : largeMean c q ≤ q := by
    rw [largeMean_eq hq0.le]
    have hpow : q ^ (2 / 5 : ℝ) ≤ q ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
    rw [Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hc.le hcp 2) (Real.rpow_nonneg hq0.le (2 / 5 : ℝ))
    exact (by simpa using hmul : c ^ 2 * q ^ (2 / 5 : ℝ) ≤ q ^ (2 / 5 : ℝ)).trans hpow
  have Bge : smallMean c q ≤ largeMean c q := by
    unfold largeMean
    nlinarith only [mul_nonneg (by linarith : 0 ≤ smallMean c q - 1)
      (by linarith : 0 ≤ smallMean c q)]
  have hL : 864 ≤ roundedSmall c q h :=
    (show 864 ≤ smallMean c q - 1 by linarith).trans (mean_bounds hq0 hh (by linarith)).1
  have hB : 864 ≤ roundedLarge c q h :=
    (show 864 ≤ largeMean c q - 1 by linarith).trans
      (mean_bounds hq0 hh (show 0 ≤ largeMean c q by linarith)).1
  refine ⟨threshold_le_modulus hq0 hh (by linarith) Lq,
    threshold_le_modulus hq0 hh (by linarith) Bq, hL, hB, ?_⟩
  have hL0 : 0 < roundedSmall c q h := by linarith
  have hB0 : 0 < roundedLarge c q h := by linarith
  have Lob : 1 + 1 / roundedSmall c q h ≤ 2 := by
    have := (div_le_one hL0).mpr (show 1 ≤ roundedSmall c q h by linarith)
    linarith
  have Bob : 1 + 1 / roundedLarge c q h ≤ 2 := by
    have := (div_le_one hB0).mpr (show 1 ≤ roundedLarge c q h by linarith)
    linarith
  have c5 := pow_le_pow_left₀ hc.le smallConstant 5
  have load := (load_bounds hq0 hh (by linarith : 2 ≤ smallMean c q)).2.trans c5
  calc
    _ ≤ (1 / 4 : ℝ) ^ 5 * 2 ^ 2 * 2 := by gcongr
    _ ≤ _ := by norm_num

/-- Charging every attempt at the rounded load costs at most eight times
the nominal cap. The extra factor is constant in the group order. -/
theorem rounded_cap_le {c q h : ℝ} (hc : 0 < c) (hq : 0 < q) (hh : q ≤ h)
    (hL : 2 ≤ smallMean c q) :
    Nat.ceil (8 * (acceptedRows c q : ℝ) / roundedLoad c q h) ≤
      8 * Nat.ceil (8 * (acceptedRows c q : ℝ) / c ^ 5) := by
  have low := (load_bounds hq hh hL).1
  have positive : 0 < c ^ 5 / 8 := by positivity
  apply Nat.ceil_le.mpr
  push_cast
  calc
    _ ≤ 8 * (acceptedRows c q : ℝ) / (c ^ 5 / 8) :=
      div_le_div_of_nonneg_left (by positivity) positive low
    _ = 8 * (8 * (acceptedRows c q : ℝ) / c ^ 5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)

noncomputable def roundedTrialCharge (c q h T H : ℝ) : ℝ :=
  (Nat.ceil (8 * (acceptedRows c q : ℝ) / roundedLoad c q h) : ℝ) * T +
    (1 + largeMean c q + smallMean c q ^ 2) * H

theorem roundedTrialCharge_le {c q h T H : ℝ} (hc : 0 < c) (hq : 0 < q) (hh : q ≤ h)
    (hL : 2 ≤ smallMean c q) (hT : 0 ≤ T) :
    roundedTrialCharge c q h T H ≤ trialCharge c q (8 * T) H := by
  have cap := rounded_cap_le hc hq hh hL
  have hcap : (Nat.ceil (8 * (acceptedRows c q : ℝ) / roundedLoad c q h) : ℝ) ≤
      8 * (Nat.ceil (8 * (acceptedRows c q : ℝ) / c ^ 5) : ℝ) := by exact_mod_cast cap
  unfold roundedTrialCharge trialCharge
  dsimp only
  rw [load_eq hq]
  change (Nat.ceil (8 * (acceptedRows c q : ℝ) / roundedLoad c q h) : ℝ) * T + _ ≤
    (Nat.ceil (8 * (acceptedRows c q : ℝ) / c ^ 5) : ℝ) * (8 * T) + _
  refine add_le_add ?_ le_rfl
  simpa only [mul_assoc, mul_comm (8 : ℝ)] using mul_le_mul_of_nonneg_right hcap hT

theorem subpower_constant_mul (k : ℝ) (hk : 0 ≤ k) (T : ℝ → ℝ)
    (hT : SubpowerBound T) : SubpowerBound (fun q => k * T q) := by
  intro ε hε
  have half : 0 < ε / 2 := by positivity
  have enough : ∀ᶠ q : ℝ in atTop, k ≤ q ^ (ε / 2) :=
    (tendsto_rpow_atTop half).eventually (eventually_ge_atTop _)
  filter_upwards [hT (ε / 2) half, enough, eventually_ge_atTop (1 : ℝ)] with q ht hkq hq
  have positive : 0 < q := by linarith
  calc
    _ ≤ k * q ^ (ε / 2) := mul_le_mul_of_nonneg_left ht hk
    _ ≤ q ^ (ε / 2) * q ^ (ε / 2) := mul_le_mul_of_nonneg_right hkq (by positivity)
    _ = _ := by
      rw [← Real.rpow_add positive, show ε / 2 + ε / 2 = ε by ring]

/-- In the charged trial model, using actual integer thresholds keeps
the same upper exponent. The success hypothesis is unchanged. -/
theorem rounded_restart_work_le {c : ℝ} (hc : 0 < c)
    (h T H p : ℝ → ℝ) (charge : ℝ → ℕ → ℝ)
    (modulus : ∀ᶠ q in atTop, q ≤ h q)
    (hT : SubpowerBound T) (hH : SubpowerBound H)
    (trial : ∀ᶠ q in atTop, 0 ≤ T q ∧ 0 ≤ H q ∧ p q ≤ 1 ∧
      (3 / 4 : ℝ) * (1 - 2 / (acceptedRows c q : ℝ)) *
        (1 - 2 * (recoveryRows c q : ℝ) / q) ≤ p q ∧
      ∀ j, 0 ≤ charge q j ∧ charge q j ≤ roundedTrialCharge c q (h q) (T q) (H q)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop,
      (∑' j : ℕ, (1 - p q) ^ j * charge q j) ≤ q ^ (2 / 5 + ε : ℝ) := by
  apply eventually_restart_work_le hc (fun q => 8 * T q) H p charge
    (subpower_constant_mul 8 (by norm_num) T hT) hH
  have root : ∀ᶠ q : ℝ in atTop, 2 / c ≤ q ^ (1 / 5 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually
      (eventually_ge_atTop _)
  filter_upwards [trial, modulus, eventually_ge_atTop (1 : ℝ), root] with q ht hh hq hroot
  have positive : 0 < q := by linarith
  obtain ⟨T0, H0, p1, pLB, work⟩ := ht
  have hL : 2 ≤ smallMean c q := by
    have hmul := mul_le_mul_of_nonneg_left hroot hc.le
    change c * (2 / c) ≤ smallMean c q at hmul
    rwa [show c * (2 / c) = 2 by field_simp] at hmul
  exact ⟨by positivity, H0, p1, pLB,
    fun j => ⟨(work j).1, (work j).2.trans (roundedTrialCharge_le hc positive hh hL T0)⟩⟩

end SqDH.TwoFifthsThresholds

#print axioms SqDH.TwoFifthsThresholds.mean_bounds
#print axioms SqDH.TwoFifthsThresholds.threshold_le_modulus
#print axioms SqDH.TwoFifthsThresholds.load_bounds
#print axioms SqDH.TwoFifthsThresholds.nominal_row_budgets
#print axioms SqDH.TwoFifthsThresholds.eventual_hash_budgets
#print axioms SqDH.TwoFifthsThresholds.rounded_cap_le
#print axioms SqDH.TwoFifthsThresholds.rounded_restart_work_le
