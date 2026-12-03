import SqDHSeedComposition
import SqDHThreeSlotYield

/-!
Use the same witness counts in the product seed bound and the arity-three
singleton calculation. Accepted targets and their column budgets are
computed from the slot memberships of this seed.
-/

open scoped BigOperators

namespace SqDH.ThreeSlotSeed

open SqDH.SeedComposition

variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {S : Fin 3 → Type*} [∀ i, Fintype (S i)]

noncomputable def factorSet (selected : ∀ i, G → Finset (S i))
    (ω : (i : Fin 3) → S i) (i : Fin 3) : Finset G := by
  classical
  exact Finset.univ.filter fun x => ω i ∈ selected i x

omit [AddCommGroup G] [∀ i, Fintype (S i)] in
@[simp] theorem mem_factorSet (selected : ∀ i, G → Finset (S i))
    (ω : (i : Fin 3) → S i) (i : Fin 3) (x : G) :
    x ∈ factorSet selected ω i ↔ ω i ∈ selected i x := by
  classical
  simp [factorSet]

private def tripleEquiv : (Fin 3 → G) ≃ G × G × G where
  toFun := fun f => (f 0, f 1, f 2)
  invFun := fun x => ![x.1, x.2.1, x.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv x := rfl

theorem witness_count_eq_triples [DecidableEq G] (selected : ∀ i, G → Finset (S i))
    (ω : (i : Fin 3) → S i) (r : G) :
    witnessCount selected ω r = (SqDH.ThreeSlotYield.decompositions
      (factorSet selected ω 0) (factorSet selected ω 1) (factorSet selected ω 2) r).card := by
  classical
  unfold witnessCount
  apply Finset.card_equiv tripleEquiv
  intro t
  simp only [SqDH.CollisionClasses.targetWitnesses, SqDH.ThreeSlotYield.decompositions,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, tripleEquiv,
    Fin.sum_univ_three, mem_factorSet]
  constructor
  · intro ⟨sum, member⟩
    exact ⟨⟨member 0, member 1, member 2⟩, sum⟩
  · intro ⟨⟨first, second, third⟩, sum⟩
    exact ⟨sum, fun i => by fin_cases i <;> assumption⟩

noncomputable def acceptedTargets (selected : ∀ i, G → Finset (S i))
    (ω : (i : Fin 3) → S i) : Finset G :=
  Finset.univ.filter fun r => witnessCount selected ω r = 1

/-- A seed meeting the concentration bounds provides the stated number
of accepted targets and the budgets for the large and small columns. -/
theorem yield_of_good_seed (selected : ∀ i, G → Finset (S i))
    (ω : (i : Fin 3) → S i) {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (first : |slotSize selected ω 0 - B| ≤ B / 6)
    (second : |slotSize selected ω 1 - B| ≤ B / 6)
    (third : |slotSize selected ω 2 - L| ≤ L / 6)
    (collisions : (collisionCount selected ω : ℝ) ≤ B ^ 2 * L / 4) :
    B ^ 2 * L / 4 ≤ ((acceptedTargets selected ω).card : ℝ) ∧
      ((factorSet selected ω 0).card : ℝ) + (factorSet selected ω 1).card ≤ 4 * B ∧
      ((factorSet selected ω 2).card : ℝ) ≤ 2 * L := by
  classical
  have h := SqDH.ThreeSlotYield.good_seed_yield
    (factorSet selected ω 0) (factorSet selected ω 1) (factorSet selected ω 2)
    hB hL first second third
  simp_rw [← witness_count_eq_triples] at h
  apply h
  simpa only [collisionCount, Nat.cast_sum] using collisions

end SqDH.ThreeSlotSeed

#print axioms SqDH.ThreeSlotSeed.witness_count_eq_triples
#print axioms SqDH.ThreeSlotSeed.yield_of_good_seed
