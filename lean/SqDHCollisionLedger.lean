import SqDHCollisionClasses
import SqDHIndependentSlots

/-!
Aggregate the probabilities of exact difference classes using the
finite combinatorial bound on ordered equal-sum pairs. The weights may
be joint survival probabilities under the seed law. The per-pair
survival bound is an input.
-/

open scoped BigOperators

namespace SqDH.CollisionLedger

open SqDH.SparseTuplePairs
open SqDH.CollisionClasses

section
variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]

noncomputable def classWeight (r : G) (D : Finset I)
    (weight : (I → G) × (I → G) → ℝ) : ℝ := by
  classical
  let : Fintype (DifferingPairs D r) := Fintype.ofFinite _
  exact ∑ pair : DifferingPairs D r, weight pair.val.val

noncomputable def collisionWeight (r : G)
    (weight : (I → G) × (I → G) → ℝ) : ℝ := by
  classical
  let : Fintype (Collisions I r) := Fintype.ofFinite _
  exact ∑ pair : Collisions I r, weight pair.val

omit [DecidableEq I] in
theorem class_sum_eq_collision_weight (r : G)
    (weight : (I → G) × (I → G) → ℝ) :
    (∑ D ∈ Finset.univ.filter Finset.Nonempty, classWeight r D weight) =
      collisionWeight r weight := by
  classical
  let C := {D : Finset I // D.Nonempty}
  let : Fintype (Collisions I r) := Fintype.ofFinite _
  let : ∀ D : C, Fintype (DifferingPairs D.val r) := fun _ => Fintype.ofFinite _
  calc
    _ = ∑ D : C, classWeight r D.val weight :=
      Finset.sum_subtype _ (by intro D; simp) _
    _ = ∑ D : C, ∑ pair : DifferingPairs D.val r, weight pair.val.val := rfl
    _ = ∑ pair : (Σ D : C, DifferingPairs D.val r), weight pair.2.val.val :=
      (Fintype.sum_sigma' _).symm
    _ = _ := Fintype.sum_equiv (collisionClassEquiv r).symm _ _ fun _ => rfl

private theorem uniform_indicator_sum {X : Type*} [Fintype X] (p : X → Prop)
    [DecidablePred p] :
    (Nat.card {x // p x} : ℝ) = ∑ x, if p x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

omit [DecidableEq I] in
/-- Convert factorial moments of the observed witness counts into
weighted difference classes by interchanging two finite sums. -/
theorem target_factorial_expectation {Ω : Type*} [Fintype Ω] (r : G)
    (admitted : Ω → (I → G) → Prop) :
    (∑ ω, ((((targetWitnesses r (admitted ω)).card *
      ((targetWitnesses r (admitted ω)).card - 1)) : ℕ) : ℝ)) / Fintype.card Ω =
      ∑ D ∈ Finset.univ.filter Finset.Nonempty, classWeight r D
        (fun pair => (Nat.card {ω // admitted ω pair.1 ∧ admitted ω pair.2} : ℝ) /
          Fintype.card Ω) := by
  classical
  let : Fintype (Collisions I r) := Fintype.ofFinite _
  rw [class_sum_eq_collision_weight]
  unfold collisionWeight
  simp only [← surviving_pairs_card, uniform_indicator_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem classWeight_le (r : G) {D : Finset I} (hD : D.Nonempty)
    (weight : (I → G) × (I → G) → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (upper : ∀ pair : DifferingPairs D r, weight pair.val.val ≤ u) :
    classWeight r D weight ≤ (Fintype.card G : ℝ) ^
      (Fintype.card I + D.card - 2) * u := by
  classical
  let : Fintype (DifferingPairs D r) := Fintype.ofFinite _
  have size := differingPairs_card_le D r hD
  rw [Nat.card_eq_fintype_card] at size
  unfold classWeight
  calc
    _ ≤ ∑ _pair : DifferingPairs D r, u := Finset.sum_le_sum fun pair _ => upper pair
    _ = (Fintype.card (DifferingPairs D r) : ℝ) * u := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast size) hu

/-- Sum the class contributions at one target, giving the second
factorial moment bound once the weights are those of joint survival. -/
theorem target_class_sum_le (r : G) (L : I → ℝ) (positive : ∀ i, 0 < L i)
    (weight : (I → G) × (I → G) → ℝ)
    (upper : ∀ D : Finset I, D.Nonempty → ∀ pair : DifferingPairs D r,
      weight pair.val.val ≤ (∏ i, L i / Fintype.card G) *
        ∏ i ∈ D, L i / Fintype.card G) :
    (∑ D ∈ Finset.univ.filter Finset.Nonempty, classWeight r D weight) ≤
      (∏ i, L i) ^ 2 / (Fintype.card G : ℝ) ^ 2 * ∏ i, (1 + 1 / L i) := by
  classical
  let q : ℝ := Fintype.card G
  let V : ℝ := ∏ i, L i
  have qpos : 0 < q := by
    change (0 : ℝ) < Fintype.card G
    exact_mod_cast Fintype.card_pos (α := G)
  have hV : 0 ≤ V := Finset.prod_nonneg fun i _ => (positive i).le
  have hclass (D : Finset I) (hD : D.Nonempty) :
      classWeight r D weight ≤ V / q ^ 2 * ∏ i ∈ D, L i := by
    have nonneg : 0 ≤ (∏ i, L i / q) * ∏ i ∈ D, L i / q :=
      mul_nonneg (Finset.prod_nonneg fun i _ => div_nonneg (positive i).le qpos.le)
        (Finset.prod_nonneg fun i _ => div_nonneg (positive i).le qpos.le)
    refine (classWeight_le r hD weight nonneg (upper D hD)).trans_eq ?_
    have hD1 : 1 ≤ D.card := Finset.card_pos.mpr hD
    have hI : D.card ≤ Fintype.card I := Finset.card_le_univ D
    have hpow : q ^ (Fintype.card I + D.card - 2) * q ^ 2 =
        q ^ Fintype.card I * q ^ D.card := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    change q ^ (Fintype.card I + D.card - 2) * ((∏ i, L i / q) *
      ∏ i ∈ D, L i / q) = _
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
    simp only [Finset.prod_const, Finset.card_univ]
    change q ^ (Fintype.card I + D.card - 2) *
      (V / q ^ Fintype.card I * ((∏ i ∈ D, L i) / q ^ D.card)) = _
    rw [div_mul_div_comm, ← hpow]
    field_simp
  calc
    _ ≤ ∑ D ∈ Finset.univ.filter Finset.Nonempty, V / q ^ 2 * ∏ i ∈ D, L i :=
      Finset.sum_le_sum fun D hD => hclass D (Finset.mem_filter.mp hD).2
    _ ≤ ∑ D : Finset I, V / q ^ 2 * ∏ i ∈ D, L i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun D _ _ => mul_nonneg (div_nonneg hV (sq_nonneg q))
          (Finset.prod_nonneg fun i _ => (positive i).le))
    _ = V / q ^ 2 * ∏ i, (L i + 1) := by
      rw [← Finset.mul_sum, Fintype.prod_add]
      simp
    _ = _ := by
      have hterm (i : I) : L i + 1 = L i * (1 + 1 / L i) := by
        field_simp [(positive i).ne']
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib]
      change V / q ^ 2 * (V * ∏ i, (1 + 1 / L i)) =
        V ^ 2 / q ^ 2 * ∏ i, (1 + 1 / L i)
      ring

theorem global_class_sum_le (L : I → ℝ) (positive : ∀ i, 0 < L i)
    (weight : (I → G) × (I → G) → ℝ)
    (upper : ∀ (r : G) (D : Finset I), D.Nonempty → ∀ pair : DifferingPairs D r,
      weight pair.val.val ≤ (∏ i, L i / Fintype.card G) *
        ∏ i ∈ D, L i / Fintype.card G) :
    (∑ r : G, ∑ D ∈ Finset.univ.filter Finset.Nonempty, classWeight r D weight) ≤
      (∏ i, L i) ^ 2 / (Fintype.card G : ℝ) * ∏ i, (1 + 1 / L i) := by
  have qpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  calc
    _ ≤ ∑ _r : G, ((∏ i, L i) ^ 2 / (Fintype.card G : ℝ) ^ 2 *
        ∏ i, (1 + 1 / L i)) :=
      Finset.sum_le_sum fun r _ => target_class_sum_le r L positive weight (upper r)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

/-- Instantiate the ledger with independent slot seeds and explicit
single-point and pair bounds for membership in each slot. -/
theorem independent_slot_collision_sum_le
    {S : I → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (selected : ∀ i, G → Finset (S i))
    (L : I → ℝ) (positive : ∀ i, 0 < L i)
    (marginal : ∀ i x,
      ((selected i x).card : ℝ) / Fintype.card (S i) ≤ L i / Fintype.card G)
    (joint : ∀ i x y, x ≠ y →
      (((selected i x ∩ selected i y).card : ℝ) / Fintype.card (S i)) ≤
        (L i / (Fintype.card G : ℝ)) ^ 2) :
    (∑ r : G, ∑ D ∈ Finset.univ.filter Finset.Nonempty, classWeight r D
      (fun pair => SqDH.IndependentSlots.productHit
        (fun i => selected i (pair.1 i) ∩ selected i (pair.2 i)))) ≤
      (∏ i, L i) ^ 2 / (Fintype.card G : ℝ) * ∏ i, (1 + 1 / L i) := by
  apply global_class_sum_le L positive
  intro r D _ pair
  exact SqDH.IndependentSlots.pair_survival_le selected pair.val.val.1 pair.val.val.2
    D (fun i => L i / Fintype.card G)
    pair.val.property.2.2 pair.property marginal joint

/-- The collision expectation over the uniform product of slot seeds.
It uses the same witness counts as the deterministic singleton bound. -/
theorem independent_slot_factorial_expectation_le
    {S : I → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (selected : ∀ i, G → Finset (S i))
    (L : I → ℝ) (positive : ∀ i, 0 < L i)
    (marginal : ∀ i x,
      ((selected i x).card : ℝ) / Fintype.card (S i) ≤ L i / Fintype.card G)
    (joint : ∀ i x y, x ≠ y →
      (((selected i x ∩ selected i y).card : ℝ) / Fintype.card (S i)) ≤
        (L i / (Fintype.card G : ℝ)) ^ 2) :
    let Z (ω : (i : I) → S i) (r : G) :=
      (targetWitnesses r (fun x => ∀ i, ω i ∈ selected i (x i))).card
    (∑ ω, ∑ r, ((Z ω r * (Z ω r - 1) : ℕ) : ℝ)) /
      Fintype.card ((i : I) → S i) ≤
        (∏ i, L i) ^ 2 / (Fintype.card G : ℝ) * ∏ i, (1 + 1 / L i) := by
  classical
  let admitTuple (ω : (i : I) → S i) (x : I → G) : Prop :=
    ∀ i, ω i ∈ selected i (x i)
  have pair_eq (pair : (I → G) × (I → G)) :
      (Nat.card {ω // admitTuple ω pair.1 ∧ admitTuple ω pair.2} : ℝ) /
        Fintype.card ((i : I) → S i) =
      SqDH.IndependentSlots.productHit (fun i => selected i (pair.1 i) ∩ selected i (pair.2 i)) := by
    unfold SqDH.IndependentSlots.productHit
    have h : (fun ω => admitTuple ω pair.1 ∧ admitTuple ω pair.2) =
        (fun ω => ∀ i, ω i ∈ selected i (pair.1 i) ∩ selected i (pair.2 i)) := by
      funext ω
      simp [admitTuple, Finset.mem_inter, forall_and]
    rw [h]
  change (∑ ω, ∑ r, (((targetWitnesses r (admitTuple ω)).card *
    ((targetWitnesses r (admitTuple ω)).card - 1) : ℕ) : ℝ)) / _ ≤ _
  rw [Finset.sum_comm, Finset.sum_div]
  simp_rw [target_factorial_expectation _ admitTuple, pair_eq]
  exact independent_slot_collision_sum_le selected L positive marginal joint

end
end SqDH.CollisionLedger

#print axioms SqDH.CollisionLedger.target_class_sum_le
#print axioms SqDH.CollisionLedger.global_class_sum_le
#print axioms SqDH.CollisionLedger.independent_slot_collision_sum_le
#print axioms SqDH.CollisionLedger.target_factorial_expectation
#print axioms SqDH.CollisionLedger.independent_slot_factorial_expectation_le
