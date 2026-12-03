import Mathlib

/-!
Product seed probabilities for independent, uniform slot seeds. Slot
membership and pair bounds are supplied separately by the hash model.
-/

open scoped BigOperators

namespace SqDH.IndependentSlots

section
variable {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*} [∀ i, Fintype (S i)]

noncomputable def productHit (selected : ∀ i, Finset (S i)) : ℝ :=
  (Nat.card {ω : (i : I) → S i // ∀ i, ω i ∈ selected i} : ℝ) /
    (Fintype.card ((i : I) → S i) : ℝ)

theorem product_hit_eq (selected : ∀ i, Finset (S i)) :
    productHit selected = ∏ i, ((selected i).card : ℝ) / Fintype.card (S i) := by
  classical
  let e : {ω : (i : I) → S i // ∀ i, ω i ∈ selected i} ≃
      ((i : I) → {s : S i // s ∈ selected i}) :=
    { toFun := fun ω i => ⟨ω.val i, ω.property i⟩
      invFun := fun ω => ⟨fun i => (ω i).val, fun i => (ω i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold productHit
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi]
  simp [Finset.prod_div_distrib]

/-- In the same slot, a coincident pair uses the single-point probability.
Distinct slots of the two tuples use the local joint membership bound. -/
theorem pair_survival_le [∀ i, DecidableEq (S i)]
    {G : Type*} (selected : ∀ i, G → Finset (S i))
    (A B : I → G) (D : Finset I) (p : I → ℝ)
    (equal : ∀ i, i ∉ D → A i = B i)
    (distinct : ∀ i ∈ D, A i ≠ B i)
    (marginal : ∀ i x, ((selected i x).card : ℝ) / Fintype.card (S i) ≤ p i)
    (joint : ∀ i x y, x ≠ y →
      (((selected i x ∩ selected i y).card : ℝ) / Fintype.card (S i)) ≤ p i ^ 2) :
    productHit (fun i => selected i (A i) ∩ selected i (B i)) ≤
      (∏ i, p i) * ∏ i ∈ D, p i := by
  rw [product_hit_eq]
  calc
    _ ≤ ∏ i, p i * (if i ∈ D then p i else 1) := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        by_cases hi : i ∈ D
        · simpa only [ite_eq_left hi, pow_two] using joint i (A i) (B i) (distinct i hi)
        · rw [ite_eq_right hi, mul_one, equal i hi, Finset.inter_self]
          exact marginal i (B i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
      simp

end
end SqDH.IndependentSlots

#print axioms SqDH.IndependentSlots.product_hit_eq
#print axioms SqDH.IndependentSlots.pair_survival_le
