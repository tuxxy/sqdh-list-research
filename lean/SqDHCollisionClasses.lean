import SqDHSparseTuplePairs

/-!
Every ordered pair of distinct tuples with the same target belongs to
exactly one nonempty difference class. The equivalence retains the pair
itself, so it also applies to sums weighted by seed probabilities.
-/

open scoped BigOperators

namespace SqDH.CollisionClasses

open SqDH.SparseTuplePairs

variable {I G : Type*} [Fintype I] [AddCommGroup G]

abbrev Collisions (I : Type*) [Fintype I] (r : G) :=
  {AB : (I → G) × (I → G) // (∑ i, AB.1 i) = r ∧ (∑ i, AB.2 i) = r ∧ AB.1 ≠ AB.2}

noncomputable def diffSlots (AB : (I → G) × (I → G)) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => AB.1 i ≠ AB.2 i)

omit [AddCommGroup G] in
@[simp] theorem mem_diffSlots (AB : (I → G) × (I → G)) (i : I) :
    i ∈ diffSlots AB ↔ AB.1 i ≠ AB.2 i := by
  classical
  simp [diffSlots]

omit [AddCommGroup G] in
theorem diffSlots_nonempty (AB : (I → G) × (I → G)) (distinct : AB.1 ≠ AB.2) :
    (diffSlots AB).Nonempty := by
  by_contra h
  apply distinct
  funext i
  by_contra hne
  exact h ⟨i, (mem_diffSlots AB i).mpr hne⟩

/-- Partition distinct equal-sum pairs by their exact difference sets. -/
noncomputable def collisionClassEquiv (r : G) :
    Collisions I r ≃ (Σ D : {s : Finset I // s.Nonempty}, DifferingPairs D.val r) where
  toFun pair := by
    classical
    refine ⟨⟨diffSlots pair.val, diffSlots_nonempty pair.val pair.property.2.2⟩,
      ⟨⟨pair.val, pair.property.1, pair.property.2.1, ?_⟩, ?_⟩⟩
    · exact fun i hi => not_not.mp (mt (mem_diffSlots pair.val i).mpr hi)
    · exact fun i hi => (mem_diffSlots pair.val i).mp hi
  invFun x := by
    rcases x with ⟨⟨D, hD⟩, ⟨⟨AB, h₁, h₂, _⟩, hd⟩⟩
    refine ⟨AB, h₁, h₂, ?_⟩
    intro eq
    obtain ⟨i, hi⟩ := hD
    exact hd i hi (congrFun eq i)
  left_inv := by
    intro x
    exact Subtype.ext rfl
  right_inv := by
    classical
    rintro ⟨⟨D, _⟩, ⟨⟨AB, _, _, same⟩, distinct⟩⟩
    have hD : D = diffSlots AB := by
      ext i
      rw [mem_diffSlots]
      exact ⟨distinct i, fun hi => by_contra (fun hn => hi (same i hn))⟩
    subst D
    rfl

noncomputable def targetWitnesses [Fintype G] (r : G) (admitted : (I → G) → Prop) :
    Finset (I → G) := by
  classical
  exact Finset.univ.filter (fun t => (∑ i, t i) = r ∧ admitted t)

theorem surviving_pairs_card [Fintype G] (r : G) (admitted : (I → G) → Prop) :
    Nat.card {c : Collisions I r // admitted c.val.1 ∧ admitted c.val.2} =
      (targetWitnesses r admitted).card * ((targetWitnesses r admitted).card - 1) := by
  classical
  let e : {c : Collisions I r // admitted c.val.1 ∧ admitted c.val.2} ≃
      {c // c ∈ (targetWitnesses r admitted).offDiag} :=
    { toFun := fun ⟨⟨c, s₁, s₂, diff⟩, hc₁, hc₂⟩ =>
        ⟨c, by simp [Finset.mem_offDiag, targetWitnesses, s₁, s₂, diff, hc₁, hc₂]⟩
      invFun := fun ⟨c,hc⟩ => by
        have h := Finset.mem_offDiag.mp hc
        have h₁ : (∑ i, c.1 i) = r ∧ admitted c.1 := by
          simpa [targetWitnesses] using h.1
        have h₂ : (∑ i, c.2 i) = r ∧ admitted c.2 := by
          simpa [targetWitnesses] using h.2.1
        exact ⟨⟨c, h₁.1, h₂.1, h.2.2⟩, h₁.2, h₂.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.offDiag_card,
    Nat.mul_sub_one]

end SqDH.CollisionClasses

#print axioms SqDH.CollisionClasses.collisionClassEquiv
#print axioms SqDH.CollisionClasses.surviving_pairs_card
