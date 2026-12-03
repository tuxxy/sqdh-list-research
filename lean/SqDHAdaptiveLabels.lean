import Mathlib

/-!
Finite label fibers for a target-only adaptive selection rule. For a fixed
target vector, the rule chooses a set of row indices. The accepted scalar
labels remain free coordinates after the target-label shear. This is an
exact counting interface; it does not assert a stopping-time probability
law for an implemented sampler.
-/

namespace SqDH.AdaptiveLabels

/-- Fixing all target points and the labels at selected indices leaves the
other labels as unrestricted coordinates. The selected set may be any
function of the target vector, including a stopping rule. -/
def fixedTargetSelectedFiberEquiv
    {K I : Type*} [Field K] [DecidableEq I]
    (a : K) (target : I → K) (select : (I → K) → Finset I)
    (selected : (i : {i // i ∈ select target}) → K) :
    {uv : (I → K) × (I → K) //
      (∀ i, uv.1 i + a * uv.2 i = target i) ∧
      (∀ i : {i // i ∈ select target}, uv.2 i = selected i)} ≃
        ({i // i ∉ select target} → K) where
  toFun uv := fun i => uv.1.2 i
  invFun rest := by
    let v : I → K := fun i =>
      if h : i ∈ select target then selected ⟨i, h⟩ else rest ⟨i, h⟩
    exact ⟨(fun i => target i - a * v i, v),
      ⟨fun i => by simp, fun i => by simp [v, i.property]⟩⟩
  left_inv := by
    intro uv
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change target i - a * (if h : i ∈ select target then
        selected ⟨i, h⟩ else uv.1.2 i) = uv.1.1 i
      by_cases h : i ∈ select target
      · simp only [dite_eq_left h]
        rw [← uv.2.2 ⟨i, h⟩]
        exact (eq_sub_of_add_eq (uv.2.1 i)).symm
      · simp only [dite_eq_right h]
        exact (eq_sub_of_add_eq (uv.2.1 i)).symm
    · funext i
      change (if h : i ∈ select target then selected ⟨i, h⟩
        else uv.1.2 i) = uv.1.2 i
      by_cases h : i ∈ select target
      · simpa only [dite_eq_left h] using (uv.2.2 ⟨i, h⟩).symm
      · simp only [dite_eq_right h]
  right_inv := by
    intro rest
    funext i
    simp [i.property]

/-- Every prescribed selected-label vector has the same number of
preimages, even when the selection rule depends on all target points. -/
theorem fixed_target_selected_fiber_card
    {K I : Type*} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    (a : K) (target : I → K) (select : (I → K) → Finset I)
    (selected : {i // i ∈ select target} → K) :
    Nat.card {uv : (I → K) × (I → K) //
      (∀ i, uv.1 i + a * uv.2 i = target i) ∧
      (∀ i : {i // i ∈ select target}, uv.2 i = selected i)} =
        Fintype.card K ^ (Fintype.card I - (select target).card) := by
  classical
  rw [Nat.card_congr (fixedTargetSelectedFiberEquiv a target select selected)]
  rw [Nat.card_eq_fintype_card, Fintype.card_fun]
  congr 1
  simp [Fintype.card_subtype_compl, Fintype.card_coe]

end SqDH.AdaptiveLabels

#print axioms SqDH.AdaptiveLabels.fixedTargetSelectedFiberEquiv
#print axioms SqDH.AdaptiveLabels.fixed_target_selected_fiber_card
