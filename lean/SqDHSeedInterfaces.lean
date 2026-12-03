import SqDHSeedComposition

/-!
Compare the finite sets used by the seed calculation with their
set-valued specifications. The counts are independent of how each
membership predicate is decided.
-/

namespace SqDH.SeedInterfaces

open SqDH.SeedComposition SqDH.CollisionClasses

variable {G : Type*} [Fintype G] {m : ℕ} {S : Fin m → Type*}

theorem slot_size_eq_ncard (selected : ∀ i, G → Finset (S i))
    (ω : (i : Fin m) → S i) (i : Fin m) (A : Set G)
    (member : ∀ x, ω i ∈ selected i x ↔ x ∈ A) :
    slotSize selected ω i = (A.ncard : ℝ) := by
  classical
  let base : Finset G := Finset.univ.filter fun x => ω i ∈ selected i x
  have equivalent : (↑base : Type _) ≃ (↑A : Type _) := by
    apply Equiv.subtypeEquivRight
    intro x
    simp [base, member x]
  have cardinality := Nat.card_congr equivalent
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at cardinality
  change (base.card : ℝ) = _
  exact_mod_cast cardinality

theorem witness_count_eq_ncard [AddCommGroup G]
    (selected : ∀ i, G → Finset (S i)) (ω : (i : Fin m) → S i) (target : G)
    (D : Set (Fin m → G))
    (descriptor : ∀ x, x ∈ D ↔ (∑ i, x i) = target ∧ ∀ i, ω i ∈ selected i (x i)) :
    witnessCount selected ω target = D.ncard := by
  classical
  let witnesses := targetWitnesses target (fun x => ∀ i, ω i ∈ selected i (x i))
  have equivalent : (↑witnesses : Type _) ≃ (↑D : Type _) := by
    apply Equiv.subtypeEquivRight
    intro x
    simp [witnesses, targetWitnesses, descriptor x]
  have cardinality := Nat.card_congr equivalent
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at cardinality
  exact cardinality

end SqDH.SeedInterfaces

#print axioms SqDH.SeedInterfaces.slot_size_eq_ncard
#print axioms SqDH.SeedInterfaces.witness_count_eq_ncard
