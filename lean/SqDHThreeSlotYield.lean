import SqDHSparseSeedBounds

/-!
Count the actual three-slot tuples and derive the singleton yield on a
good seed. The collision budget is the remaining probabilistic input.
-/

open scoped BigOperators

namespace SqDH.ThreeSlotYield

def decompositions {G : Type*} [Add G] [DecidableEq G]
    (F₁ F₂ F₃ : Finset G) (r : G) : Finset (G × G × G) :=
  (F₁ ×ˢ (F₂ ×ˢ F₃)).filter fun t => t.1 + t.2.1 + t.2.2 = r

theorem decomposition_mass {G : Type*} [Fintype G] [Add G] [DecidableEq G]
    (F₁ F₂ F₃ : Finset G) :
    (∑ r, (decompositions F₁ F₂ F₃ r).card) = F₁.card * F₂.card * F₃.card := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun t : G × G × G => t.1 + t.2.1 + t.2.2)
    (s := F₁ ×ˢ (F₂ ×ˢ F₃)) (t := (Finset.univ : Finset G))
    (fun _ _ => Finset.mem_univ _)
  simpa only [decompositions, Finset.card_product, mul_assoc] using h.symm

theorem good_seed_yield
    {G : Type*} [Fintype G] [Add G] [DecidableEq G] (F₁ F₂ F₃ : Finset G)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (first : |(F₁.card : ℝ) - B| ≤ B / 6)
    (second : |(F₂.card : ℝ) - B| ≤ B / 6)
    (third : |(F₃.card : ℝ) - L| ≤ L / 6)
    (collisions : (∑ r, (((decompositions F₁ F₂ F₃ r).card *
      ((decompositions F₁ F₂ F₃ r).card - 1) : ℕ) : ℝ)) ≤ B ^ 2 * L / 4) :
    B ^ 2 * L / 4 ≤
      ((Finset.univ.filter fun r => (decompositions F₁ F₂ F₃ r).card = 1).card : ℝ) ∧
      (F₁.card : ℝ) + F₂.card ≤ 4 * B ∧ (F₃.card : ℝ) ≤ 2 * L := by
  have h₁ := abs_le.mp first
  have h₂ := abs_le.mp second
  have h₃ := abs_le.mp third
  have hmass : B ^ 2 * L / 2 ≤ ∑ r, ((decompositions F₁ F₂ F₃ r).card : ℝ) := by
    have total : (∑ r, ((decompositions F₁ F₂ F₃ r).card : ℝ)) =
        (F₁.card : ℝ) * F₂.card * F₃.card := by
      exact_mod_cast decomposition_mass F₁ F₂ F₃
    rw [total]
    calc
      _ ≤ ((5 / 6 : ℝ) * B) * ((5 / 6 : ℝ) * B) * ((5 / 6 : ℝ) * L) := by
        have h := mul_le_mul_of_nonneg_right
          (show (1 / 2 : ℝ) ≤ (5 / 6) ^ 3 by norm_num)
          (show 0 ≤ B ^ 2 * L by positivity)
        convert h using 1 <;> ring
      _ ≤ _ := by
        gcongr <;> linarith
  exact ⟨SqDH.SparseSeedBounds.singleton_yield _ _ hmass collisions,
    by linarith only [h₁.2, h₂.2, hB], by linarith only [h₃.2, hL]⟩

end SqDH.ThreeSlotYield

#print axioms SqDH.ThreeSlotYield.decomposition_mass
#print axioms SqDH.ThreeSlotYield.good_seed_yield
