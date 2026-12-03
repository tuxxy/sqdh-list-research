import SqDHSparseSeedBounds

/-!
Good-seed concentration for unequal slot means. The slot variances and
collision expectation are inputs. Normalization uses the smallest mean
and lets the symmetric Chebyshev bound apply without assuming equal slots.
-/

open scoped BigOperators

namespace SqDH.AsymmetricSeedBounds

theorem unequal_size_bad_count
    {Ω : Type*} [Fintype Ω] {m : ℕ} (hm : 0 < m)
    (sizes : Ω → Fin m → ℝ) (means : Fin m → ℝ) (L : ℝ)
    (hL : 0 < L) (large : 32 * (m : ℝ) ^ 3 ≤ L) (lower : ∀ i, L ≤ means i)
    (variance : ∀ i, (∑ ω, (sizes ω i - means i) ^ 2) ≤
      (Fintype.card Ω : ℝ) * means i) :
    8 * ((Finset.univ.filter fun ω =>
      ∃ i, means i / (2 * (m : ℝ)) < |sizes ω i - means i|).card : ℝ) ≤
        Fintype.card Ω := by
  classical
  let scale (i : Fin m) := L / means i
  let normalized (ω : Ω) (i : Fin m) := scale i * sizes ω i
  have pos (i : Fin m) : 0 < scale i := div_pos hL (hL.trans_le (lower i))
  have leOne (i : Fin m) : scale i ≤ 1 :=
    (div_le_one (hL.trans_le (lower i))).mpr (lower i)
  have scaleMean (i : Fin m) : scale i * means i = L :=
    div_mul_cancel₀ _ (hL.trans_le (lower i)).ne'
  have varianceOne (i : Fin m) : ∑ ω, (normalized ω i - L) ^ 2 ≤
      (Fintype.card Ω : ℝ) * L := by
    have term (ω : Ω) : (normalized ω i - L) ^ 2 =
        scale i ^ 2 * (sizes ω i - means i) ^ 2 := by
      change (scale i * sizes ω i - L) ^ 2 = _
      rw [← scaleMean i, ← mul_sub, mul_pow]
    simp_rw [term, ← Finset.mul_sum]
    calc
      _ ≤ scale i ^ 2 * ((Fintype.card Ω : ℝ) * means i) :=
        mul_le_mul_of_nonneg_left (variance i) (sq_nonneg _)
      _ = scale i * ((Fintype.card Ω : ℝ) * L) := by
        rw [← scaleMean i]
        ring
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_right (leOne i)
          (show 0 ≤ (Fintype.card Ω : ℝ) * L by positivity)
  have total : ∑ ω, ∑ i, (normalized ω i - L) ^ 2 ≤
      (Fintype.card Ω : ℝ) * (m : ℝ) * L := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : Fin m, (Fintype.card Ω : ℝ) * L :=
        Finset.sum_le_sum fun i _ => varianceOne i
      _ = _ := by simp [mul_left_comm, mul_assoc]
  have equivalent (ω : Ω) (i : Fin m) :
      L / (2 * (m : ℝ)) < |normalized ω i - L| ↔
        means i / (2 * (m : ℝ)) < |sizes ω i - means i| := by
    have diff : normalized ω i - L = scale i * (sizes ω i - means i) := by
      change scale i * sizes ω i - L = _
      rw [mul_sub, scaleMean i]
    rw [diff, abs_mul, abs_of_pos (pos i), ← scaleMean i, mul_div_assoc]
    exact mul_lt_mul_iff_right₀ (pos i)
  simpa only [equivalent] using
    SqDH.SparseSeedBounds.size_bad_count m hm normalized L hL large total

theorem good_seed_count
    {Ω : Type*} [Fintype Ω] {m : ℕ} (hm : 0 < m)
    (sizes : Ω → Fin m → ℝ) (means : Fin m → ℝ)
    (collisions : Ω → ℕ) (L V : ℝ)
    (hL : 0 < L) (large : 32 * (m : ℝ) ^ 3 ≤ L)
    (lower : ∀ i, L ≤ means i) (hV : 0 < V)
    (variance : ∀ i, (∑ ω, (sizes ω i - means i) ^ 2) ≤
      (Fintype.card Ω : ℝ) * means i)
    (collision_mean : ∑ ω, (collisions ω : ℝ) ≤
      (Fintype.card Ω : ℝ) * V / 32) :
    3 * (Fintype.card Ω : ℝ) ≤
      4 * ((Finset.univ.filter fun ω =>
        (∀ i, |sizes ω i - means i| ≤ means i / (2 * (m : ℝ))) ∧
        (collisions ω : ℝ) ≤ V / 4).card : ℝ) := by
  classical
  let sizeBad := Finset.univ.filter fun ω =>
    ∃ i, means i / (2 * (m : ℝ)) < |sizes ω i - means i|
  let collisionBad := Finset.univ.filter fun ω => V / 4 < (collisions ω : ℝ)
  have hs : 8 * (sizeBad.card : ℝ) ≤ Fintype.card Ω :=
    unequal_size_bad_count hm sizes means L hL large lower variance
  have hc : 8 * (collisionBad.card : ℝ) ≤ Fintype.card Ω :=
    SqDH.SparseSeedBounds.collision_bad_count collisions V hV collision_mean
  have hcard : ((sizeBad ∪ collisionBad).card : ℝ) ≤
      (sizeBad.card : ℝ) + collisionBad.card := by
    exact_mod_cast Finset.card_union_le sizeBad collisionBad
  have hpartition : (((Finset.univ : Finset Ω) \ (sizeBad ∪ collisionBad)).card : ℝ) +
      ((sizeBad ∪ collisionBad).card : ℝ) = Fintype.card Ω := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (sizeBad ∪ collisionBad))
  have hgood : (Finset.univ : Finset Ω) \ (sizeBad ∪ collisionBad) =
      Finset.univ.filter (fun ω =>
        (∀ i, |sizes ω i - means i| ≤ means i / (2 * (m : ℝ))) ∧
        (collisions ω : ℝ) ≤ V / 4) := by
    ext ω
    simp [sizeBad, collisionBad, not_or, not_exists, not_lt]
  rw [hgood] at hpartition
  linarith

end SqDH.AsymmetricSeedBounds

#print axioms SqDH.AsymmetricSeedBounds.unequal_size_bad_count
#print axioms SqDH.AsymmetricSeedBounds.good_seed_count
