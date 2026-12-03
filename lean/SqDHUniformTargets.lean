import SqDHIndependentSlots
import SqDHEdgeOccupancy
import SqDHBatchConcentration

/-!
Count acceptances in a finite sequence of independent uniform targets.
The successful target set is fixed before sampling. The theorem charges
the full attempt cap, which also bounds the cost of stopping earlier.
-/

open scoped BigOperators

namespace SqDH.UniformTargets

open SqDH.IndependentSlots

variable {G : Type*} [Fintype G] [Nonempty G] [DecidableEq G] {M : ℕ}

noncomputable def density (A : Finset G) : ℝ := (A.card : ℝ) / Fintype.card G

def hit (A : Finset G) (ω : Fin M → G) (i : Fin M) : ℝ :=
  if ω i ∈ A then 1 else 0

def hits (A : Finset G) (ω : Fin M → G) : ℝ := ∑ i, hit A ω i

omit [Fintype G] [Nonempty G] in
theorem hits_eq_card (A : Finset G) (ω : Fin M → G) :
    hits A ω = ((Finset.univ.filter fun i => ω i ∈ A).card : ℝ) := by
  unfold hits
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [hit, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private theorem all_hits_average (A : Finset G) (indices : Finset (Fin M)) :
    (∑ ω : Fin M → G, (if ∀ i ∈ indices, ω i ∈ A then 1 else 0 : ℝ)) /
      Fintype.card (Fin M → G) = density A ^ indices.card := by
  classical
  let choice (i : Fin M) := if i ∈ indices then A else (Finset.univ : Finset G)
  have event_eq (ω : Fin M → G) : (∀ i ∈ indices, ω i ∈ A) ↔
      ∀ i, ω i ∈ choice i := by
    constructor
    · intro h i
      by_cases hi : i ∈ indices
      · simpa [choice, hi] using h i hi
      · simp [choice, hi]
    · intro h i hi
      simpa [choice, hi] using h i
  simp_rw [event_eq]
  have hcount :
      (∑ ω : Fin M → G, (if ∀ i, ω i ∈ choice i then 1 else 0 : ℝ)) =
        (Nat.card {ω : Fin M → G // ∀ i, ω i ∈ choice i} : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp
  rw [hcount]
  change productHit choice = _
  rw [product_hit_eq]
  have cardPos : Fintype.card G ≠ 0 := (Fintype.card_pos (α := G)).ne'
  have atSlot (i : Fin M) :
      ((choice i).card : ℝ) / Fintype.card G = if i ∈ indices then density A else 1 := by
    by_cases hi : i ∈ indices
    · simp [choice, hi, density]
    · simp [choice, hi, cardPos]
  simp_rw [atSlot]
  rw [← Finset.prod_filter]
  simp

theorem single_mean (A : Finset G) (i : Fin M) :
    (∑ ω : Fin M → G, hit A ω i) / Fintype.card (Fin M → G) = density A := by
  simpa [hit] using all_hits_average A ({i} : Finset (Fin M))

theorem distinct_joint_mean (A : Finset G) (i j : Fin M) (distinct : i ≠ j) :
    (∑ ω : Fin M → G, hit A ω i * hit A ω j) /
      Fintype.card (Fin M → G) = density A ^ 2 := by
  have indicators (ω : Fin M → G) :
      (if ∀ x ∈ ({i,j} : Finset (Fin M)), ω x ∈ A then 1 else 0 : ℝ) =
        hit A ω i * hit A ω j := by
    by_cases hi : ω i ∈ A <;> by_cases hj : ω j ∈ A <;>
      simp [hit, hi, hj]
  simpa only [indicators, Finset.card_pair distinct] using
    all_hits_average A ({i,j} : Finset (Fin M))

omit [Fintype G] [Nonempty G] in
private theorem hit_sq (A : Finset G) (ω : Fin M → G) (i : Fin M) :
    hit A ω i * hit A ω i = hit A ω i := by
  by_cases h : ω i ∈ A <;> simp [hit, h]

theorem centered_second_moment_le (A : Finset G) :
    (∑ ω : Fin M → G, (hits A ω - (M : ℝ) * density A) ^ 2) ≤
      (Fintype.card (Fin M → G) : ℝ) * ((M : ℝ) * density A) := by
  let P := density A
  let S : ℝ := Fintype.card (Fin M → G)
  let μ : ℝ := M * P
  have Spos : 0 < S := by
    change (0 : ℝ) < Fintype.card (Fin M → G)
    exact_mod_cast Fintype.card_pos (α := Fin M → G)
  let J (i j : Fin M) : ℝ := (∑ ω : Fin M → G, hit A ω i * hit A ω j) / S
  have diag (i : Fin M) : J i i = P := by dsimp [J, P, S]; simp_rw [hit_sq]; exact single_mean A i
  have off (i j : Fin M) (ne : i ≠ j) : J i j ≤ P * P := by
    exact le_of_eq (by simpa only [P, pow_two] using distinct_joint_mean A i j ne)
  have variance := SqDH.EdgeOccupancy.indicator_variance_le_mean (fun _ : Fin M => P) J diag off
  have means : (∑ _i : Fin M, P) = μ := by simp [μ]
  rw [means] at variance
  have first : (∑ ω : Fin M → G, hits A ω) = S * μ := by
    unfold hits
    rw [Finset.sum_comm, ← means, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (eq_div_iff Spos.ne').mp ((single_mean A i).symm) |>.symm.trans (mul_comm _ _)
  have second : (∑ ω : Fin M → G, hits A ω ^ 2) = S * ∑ i, ∑ j, J i j := by
    simp only [hits, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold J
    field_simp
  have centered : (∑ ω : Fin M → G, (hits A ω - μ) ^ 2) =
      S * ((∑ i, ∑ j, J i j) - μ ^ 2) := by
    simp_rw [sub_sq, mul_right_comm (2 : ℝ), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [first, second]
    change S * _ - 2 * μ * (S * μ) + S * μ ^ 2 = _
    ring
  exact centered.le.trans (mul_le_mul_of_nonneg_left variance Spos.le)

/-- The cap in the construction suffices to obtain N accepted rows
except on at most a 2/N fraction of independent target vectors. -/
theorem cap_failure_count (A : Finset G) (μ : ℝ) (N : ℕ) (positive : 0 < N)
    (hμ : 0 < μ) (covered : μ / 4 ≤ density A)
    (cap : Nat.ceil (8 * (N : ℝ) / μ) ≤ M) :
    (N : ℝ) * ((Finset.univ.filter fun ω : Fin M → G => hits A ω < N).card : ℝ) ≤
      2 * (Fintype.card (Fin M → G) : ℝ) := by
  have hM : 8 * (N : ℝ) / μ ≤ M :=
    (Nat.le_ceil _).trans (by exact_mod_cast cap)
  have meanEnough : 2 * (N : ℝ) ≤ (M : ℝ) * density A := by
    calc
      _ = (8 * (N : ℝ) / μ) * (μ / 4) := by field_simp; ring
      _ ≤ (M : ℝ) * (μ / 4) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left covered (by positivity)
  exact SqDH.BatchConcentration.batch_failure_count (hits A) ((M : ℝ) * density A) N
    (by exact_mod_cast positive) meanEnough (centered_second_moment_le A)

end SqDH.UniformTargets

#print axioms SqDH.UniformTargets.centered_second_moment_le
#print axioms SqDH.UniformTargets.cap_failure_count
