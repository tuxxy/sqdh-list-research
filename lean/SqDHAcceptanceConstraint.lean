import Mathlib

/-!
A finite coverage bound for relations sampled through a uniform target, and
the arity-three cost constraint obtained from it. This models at most one
accepted row per target attempt and a paid quadratic residual solve.
-/

namespace SqDH.AcceptanceConstraint

/-- Acceptance supplies at least one valid witness for its target. The set
of possible accepted targets is no larger than the witness catalogue. -/
theorem accepted_card_le_witnesses {U R : Type*} [DecidableEq R]
    (catalogue : Finset U) (target : U → R) (accepted : Finset R)
    (sound : ∀ r ∈ accepted, ∃ u ∈ catalogue, target u = r) :
    accepted.card ≤ catalogue.card := by
  have hsub : accepted ⊆ catalogue.image target := by
    intro r hr
    exact Finset.mem_image.mpr (sound r hr)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- A target with a three-slot decomposition lies in the sum image of
the product of the three factor bases. -/
theorem three_slot_coverage {G : Type*} [Add G] [DecidableEq G]
    (F₁ F₂ F₃ A : Finset G)
    (sound : ∀ r ∈ A, ∃ x ∈ F₁, ∃ y ∈ F₂, ∃ z ∈ F₃, (x + y) + z = r) :
    A.card ≤ F₁.card * F₂.card * F₃.card := by
  let W := F₁ ×ˢ (F₂ ×ˢ F₃)
  have hc : A.card ≤ W.card := by
    apply accepted_card_le_witnesses W (fun t => (t.1 + t.2.1) + t.2.2)
    intro r hr
    obtain ⟨x, hx, y, hy, z, hz, he⟩ := sound r hr
    exact ⟨(x, y, z), Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy, hz⟩⟩, he⟩
  simpa [W, Finset.card_product, mul_assoc] using hc

/-- One complete batch needs B accepted rows. For a finite capped trial,
batch_mass follows by summing the number of accepted attempts and keeping
only trials with at least B rows, whose fraction is δ. The quantity A may
also denote expected attempts if the same inequality has been justified. -/
theorem arity_three_power_constraint
    {q T W B L A p δ : ℝ} (hq : 0 ≤ q) (hT : 0 ≤ T)
    (hB : 0 < B) (hL : 0 ≤ L) (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (cap_probability : p ≤ 1) (coverage : p * q ≤ B ^ 2 * L)
    (batch_mass : δ * B ≤ A * p) (charges : A * T ≤ W) (solve : L ^ 2 ≤ W) :
    δ ^ 4 * q ^ 2 * T ^ 4 ≤ W ^ 5 := by
  have hW : 0 ≤ W := (sq_nonneg L).trans solve
  have hpaid : (δ * B) * T ≤ W * p := by
    calc
      _ ≤ (A * p) * T := mul_le_mul_of_nonneg_right batch_mass hT
      _ = (A * T) * p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right charges hp
  have hfirst : δ * B * T ≤ W := by
    calc
      _ ≤ W * p := hpaid
      _ ≤ W * 1 := mul_le_mul_of_nonneg_left cap_probability hW
      _ = W := mul_one W
  have hsecond : δ * q * T ≤ W * B * L := by
    apply (mul_le_mul_iff_left₀ hB).mp
    calc
      (δ * q * T) * B = (δ * B * T) * q := by ring
      _ ≤ (W * p) * q := mul_le_mul_of_nonneg_right hpaid hq
      _ = W * (p * q) := by ring
      _ ≤ W * (B ^ 2 * L) := mul_le_mul_of_nonneg_left coverage hW
      _ = (W * B * L) * B := by ring
  have hcut : δ ^ 2 * q * T ^ 2 ≤ W ^ 2 * L := by
    apply (mul_le_mul_iff_left₀ hB).mp
    calc
      (δ ^ 2 * q * T ^ 2) * B = (δ * q * T) * (δ * B * T) := by ring
      _ ≤ (W * B * L) * W := mul_le_mul hsecond hfirst (by positivity) (by positivity)
      _ = (W ^ 2 * L) * B := by ring
  calc
    _ = (δ ^ 2 * q * T ^ 2) ^ 2 := by ring
    _ ≤ (W ^ 2 * L) ^ 2 := pow_le_pow_left₀ (by positivity) hcut 2
    _ = W ^ 4 * L ^ 2 := by ring
    _ ≤ W ^ 4 * W := mul_le_mul_of_nonneg_left solve (pow_nonneg hW 4)
    _ = W ^ 5 := by ring

end SqDH.AcceptanceConstraint

#print axioms SqDH.AcceptanceConstraint.accepted_card_le_witnesses
#print axioms SqDH.AcceptanceConstraint.three_slot_coverage
#print axioms SqDH.AcceptanceConstraint.arity_three_power_constraint
