import Mathlib

/-!
Finite occupancy inequalities for arbitrary endpoint marginals. The
scalar probabilities and joint moments used here are the elementary
ones for independent categorical samples. No uniformity of the
endpoint marginals is assumed.

The statements separate the scalar inequalities from their stochastic
interpretation: the finite second-moment theorem accepts the actual
indicator means and joint moments as explicit hypotheses.
-/

open scoped BigOperators

namespace SqDH.EdgeOccupancy

/-- Two distinct categories are simultaneously absent with probability
at most the product of their individual absence probabilities. -/
theorem pair_unoccupied_le (N : ℕ) {p r : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hpr : p + r ≤ 1) :
    (1 - p - r) ^ N ≤ (1 - p) ^ N * (1 - r) ^ N := by
  have hbase : 1 - p - r ≤ (1 - p) * (1 - r) := by
    nlinarith only [mul_nonneg hp hr]
  simpa only [mul_pow] using
    pow_le_pow_left₀ (by linarith : 0 ≤ 1 - p - r) hbase N

/-- Inclusion-exclusion transfers negative correlation from absence to
presence, without requiring equal category probabilities. -/
theorem pair_occupied_le (N : ℕ) {p r : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hpr : p + r ≤ 1) :
    1 - (1 - p) ^ N - (1 - r) ^ N + (1 - p - r) ^ N ≤
      (1 - (1 - p) ^ N) * (1 - (1 - r) ^ N) := by
  have h := pair_unoccupied_le N hp hr hpr
  nlinarith only [h]

/-- The mean number of occupied categories is largest at the uniform
distribution. This holds for every sample count, including zero. -/
theorem expected_occupancy_le_uniform {b : ℕ} (hb : 0 < b) (N : ℕ)
    (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (∑ i, (1 - (1 - p i) ^ N)) ≤
      (b : ℝ) * (1 - (1 - (b : ℝ)⁻¹) ^ N) := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hbne : (b : ℝ) ≠ 0 := ne_of_gt hbpos
  have hple (i : Fin b) : p i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hweight : (∑ _i : Fin b, (b : ℝ)⁻¹) = 1 := by
    simp [hbne]
  have hmean : (∑ i : Fin b, (b : ℝ)⁻¹ * (1 - p i)) =
      1 - (b : ℝ)⁻¹ := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    rw [mul_sub, inv_mul_cancel₀ hbne, mul_one]
  have hjensen := (convexOn_pow (𝕜 := ℝ) N).map_sum_le
    (t := Finset.univ) (w := fun _i : Fin b => (b : ℝ)⁻¹)
    (p := fun i : Fin b => 1 - p i)
    (fun _ _ => inv_nonneg.mpr (le_of_lt hbpos)) hweight
    (fun i _ => show 1 - p i ∈ Set.Ici 0 from sub_nonneg.mpr (hple i))
  simp only [smul_eq_mul] at hjensen
  rw [hmean, ← Finset.mul_sum] at hjensen
  have hscaled := mul_le_mul_of_nonneg_left hjensen (le_of_lt hbpos)
  rw [← mul_assoc, mul_inv_cancel₀ hbne, one_mul] at hscaled
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  nlinarith only [hscaled]

/-- Finite covariance aggregation for indicators. If `mean i` and
`joint i j` are the actual first and joint second moments, the left
side is the variance of their sum. No independence between different
indicators is required: the off-diagonal upper bounds suffice. -/
theorem indicator_variance_le {ι : Type*} [Fintype ι]
    (mean : ι → ℝ) (joint : ι → ι → ℝ)
    (hdiag : ∀ i, joint i i = mean i)
    (hpair : ∀ i j, i ≠ j → joint i j ≤ mean i * mean j) :
    (∑ i, ∑ j, joint i j) - (∑ i, mean i) ^ 2 ≤
      ∑ i, mean i * (1 - mean i) := by
  classical
  have hprod : (∑ i, mean i) ^ 2 = ∑ i, ∑ j, mean i * mean j := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hentry (i j : ι) : joint i j - mean i * mean j ≤
      if i = j then mean i * (1 - mean i) else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true, hdiag]
      ring_nf
      exact le_rfl
    · simp only [hij, ite_false]
      exact sub_nonpos.mpr (hpair i j hij)
  calc
    (∑ i, ∑ j, joint i j) - (∑ i, mean i) ^ 2 =
        ∑ i, ∑ j, (joint i j - mean i * mean j) := by
      simp_rw [Finset.sum_sub_distrib]
      rw [hprod]
    _ ≤ ∑ i, ∑ j, if i = j then mean i * (1 - mean i) else 0 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = ∑ i, mean i * (1 - mean i) := by simp

/-- The usual weaker variance-at-most-mean consequence. -/
theorem indicator_variance_le_mean {ι : Type*} [Fintype ι]
    (mean : ι → ℝ) (joint : ι → ι → ℝ)
    (hdiag : ∀ i, joint i i = mean i)
    (hpair : ∀ i j, i ≠ j → joint i j ≤ mean i * mean j) :
    (∑ i, ∑ j, joint i j) - (∑ i, mean i) ^ 2 ≤ ∑ i, mean i := by
  refine (indicator_variance_le mean joint hdiag hpair).trans ?_
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (mean i)]

/-- Subprobability marginals already suffice for the pair bounds and
variance bound. The joint-moment identities make the categorical
sampling assumption explicit. -/
theorem occupancy_variance_le_mean {ι : Type*} [Fintype ι]
    (N : ℕ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) ≤ 1)
    (joint : ι → ι → ℝ)
    (hdiag : ∀ i, joint i i = 1 - (1 - p i) ^ N)
    (hoff : ∀ i j, i ≠ j → joint i j =
      1 - (1 - p i) ^ N - (1 - p j) ^ N + (1 - p i - p j) ^ N) :
    (∑ i, ∑ j, joint i j) - (∑ i, (1 - (1 - p i) ^ N)) ^ 2 ≤
      ∑ i, (1 - (1 - p i) ^ N) := by
  classical
  apply indicator_variance_le_mean (fun i => 1 - (1 - p i) ^ N) joint hdiag
  intro i j hij
  have htwo : p i + p j ≤ 1 := by
    calc
      p i + p j = ∑ k ∈ ({i, j} : Finset ι), p k := by simp [hij]
      _ ≤ ∑ k, p k := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun k _ _ => hp k)
      _ ≤ 1 := hsum
  rw [hoff i j hij]
  exact pair_occupied_le N (hp i) (hp j) htwo

end SqDH.EdgeOccupancy

#print axioms SqDH.EdgeOccupancy.pair_unoccupied_le
#print axioms SqDH.EdgeOccupancy.pair_occupied_le
#print axioms SqDH.EdgeOccupancy.expected_occupancy_le_uniform
#print axioms SqDH.EdgeOccupancy.indicator_variance_le
#print axioms SqDH.EdgeOccupancy.indicator_variance_le_mean
#print axioms SqDH.EdgeOccupancy.occupancy_variance_le_mean
