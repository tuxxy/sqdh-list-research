import SqDHAsymmetricSeedBounds
import SqDHCollisionLedger

/-!
Use the independent-slot collision bound for the good-seed theorem.
The per-slot marginal, joint, and variance inputs spell out the contract
with the affine hash model.
-/

open scoped BigOperators

namespace SqDH.SeedComposition

open SqDH.CollisionClasses

variable {m : ℕ} {S : Fin m → Type*} [∀ i, Fintype (S i)]
variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def slotSize
    (selected : ∀ i, G → Finset (S i)) (ω : (i : Fin m) → S i) (i : Fin m) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun x => ω i ∈ selected i x)).card : ℝ)

noncomputable def witnessCount
    (selected : ∀ i, G → Finset (S i)) (ω : (i : Fin m) → S i) (r : G) : ℕ :=
  (targetWitnesses r (fun x => ∀ i, ω i ∈ selected i (x i))).card

noncomputable def collisionCount
    (selected : ∀ i, G → Finset (S i)) (ω : (i : Fin m) → S i) : ℕ :=
  ∑ r, witnessCount selected ω r * (witnessCount selected ω r - 1)

/-- At least three quarters of independent product seeds satisfy both
the slot-size and the collision budgets, under the stated local bounds. -/
theorem good_seed_of_slot_bounds [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (hm : 0 < m) (selected : ∀ i, G → Finset (S i)) (L : Fin m → ℝ)
    {Lmin : ℝ} (hLmin : 0 < Lmin) (large : 32 * (m : ℝ) ^ 3 ≤ Lmin)
    (lower : ∀ i, Lmin ≤ L i)
    (marginal : ∀ i x,
      ((selected i x).card : ℝ) / Fintype.card (S i) ≤ L i / Fintype.card G)
    (joint : ∀ i x y, x ≠ y →
      (((selected i x ∩ selected i y).card : ℝ) / Fintype.card (S i)) ≤
        (L i / (Fintype.card G : ℝ)) ^ 2)
    (variance : ∀ i, (∑ ω, (slotSize selected ω i - L i) ^ 2) ≤
      (Fintype.card ((j : Fin m) → S j) : ℝ) * L i)
    (rare : ((∏ i, L i) / Fintype.card G) * ∏ i, (1 + 1 / L i) ≤ 1 / 32) :
    3 * (Fintype.card ((i : Fin m) → S i) : ℝ) ≤
      4 * ((Finset.univ.filter fun ω =>
        (∀ i, |slotSize selected ω i - L i| ≤ L i / (2 * (m : ℝ))) ∧
        (collisionCount selected ω : ℝ) ≤ (∏ i, L i) / 4).card : ℝ) := by
  classical
  let V := ∏ i, L i
  have positive (i : Fin m) : 0 < L i := hLmin.trans_le (lower i)
  have hV : 0 < V := Finset.prod_pos fun i _ => positive i
  have seedPos : (0 : ℝ) < Fintype.card ((i : Fin m) → S i) := by
    exact_mod_cast Fintype.card_pos (α := (i : Fin m) → S i)
  refine SqDH.AsymmetricSeedBounds.good_seed_count hm (slotSize selected) L
    (collisionCount selected) Lmin V hLmin large lower hV variance ?_
  have expectation := SqDH.CollisionLedger.independent_slot_factorial_expectation_le
    selected L positive marginal joint
  change (∑ ω, ∑ r, ((witnessCount selected ω r *
    (witnessCount selected ω r - 1) : ℕ) : ℝ)) / _ ≤ _ at expectation
  have count_eq :
      (∑ ω, (collisionCount selected ω : ℝ)) =
        ∑ ω, ∑ r, ((witnessCount selected ω r * (witnessCount selected ω r - 1) : ℕ) : ℝ) := by
    simp only [collisionCount, Nat.cast_sum]
  rw [← count_eq] at expectation
  have upper : V ^ 2 / (Fintype.card G : ℝ) * ∏ i, (1 + 1 / L i) ≤ V / 32 := by
    calc
      _ = V * ((V / (Fintype.card G : ℝ)) * ∏ i, (1 + 1 / L i)) := by ring
      _ ≤ V * (1 / 32) := mul_le_mul_of_nonneg_left rare hV.le
      _ = _ := by ring
  have h := (div_le_iff₀ seedPos).mp (expectation.trans upper)
  convert h using 1 <;> ring

end SqDH.SeedComposition

#print axioms SqDH.SeedComposition.good_seed_of_slot_bounds
