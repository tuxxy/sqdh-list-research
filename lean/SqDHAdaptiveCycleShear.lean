import Mathlib

/-!
An exact change of coordinates for labels after target-dependent cycle
selection. The cycle coefficient matrix may be any function of the target
vector, but it cannot depend on the independent scalar labels. The theorem
is finite algebra; it does not construct cycles or a sampling process.
-/

namespace SqDH.AdaptiveCycleShear

/-- Target values, residual pivot labels, and tree labels together are a
bijection with the original two sets of `(u,v)` labels. This also covers a
matrix chosen after inspecting all target points. -/
def targetCycleShear
    {K I J : Type*} [Field K] [Fintype J]
    (a : K) (W : ((I → K) × (J → K)) → Matrix I J K) :
    (((I → K) × (J → K)) × ((I → K) × (J → K))) ≃
      (((I → K) × (J → K)) × ((I → K) × (J → K))) where
  toFun uv :=
    let target := (uv.1.1 + a • uv.2.1, uv.1.2 + a • uv.2.2)
    (target, (uv.2.1 + (W target).mulVec uv.2.2, uv.2.2))
  invFun tr :=
    let labels := (tr.2.1 - (W tr.1).mulVec tr.2.2, tr.2.2)
    ((tr.1.1 - a • labels.1, tr.1.2 - a • labels.2), labels)
  left_inv := by
    rintro ⟨⟨up, ut⟩, ⟨vp, vt⟩⟩
    dsimp
    simp
  right_inv := by
    rintro ⟨⟨rp, rt⟩, ⟨vcp, vt⟩⟩
    dsimp
    simp

/-- For each fixed target and residual label vector, the remaining
preimages are exactly the free tree-label vectors. -/
def fixedTargetResidualFiberEquiv
    {K I J : Type*} [Field K] [Fintype J]
    (a : K) (W : ((I → K) × (J → K)) → Matrix I J K)
    (target : (I → K) × (J → K)) (residual : I → K) :
    {uv : ((I → K) × (J → K)) × ((I → K) × (J → K)) //
      (targetCycleShear a W uv).1 = target ∧
      (targetCycleShear a W uv).2.1 = residual} ≃ (J → K) where
  toFun uv := (targetCycleShear a W uv).2.2
  invFun tree := ⟨(targetCycleShear a W).symm (target, (residual, tree)), by simp⟩
  left_inv uv := by
    apply Subtype.ext
    apply (targetCycleShear a W).injective
    obtain ⟨h₁, h₂⟩ := uv.property
    apply Prod.ext
    · simpa only [Equiv.apply_symm_apply] using h₁.symm
    · apply Prod.ext
      · simpa only [Equiv.apply_symm_apply] using h₂.symm
      · rfl
  right_inv _ := by simp

theorem fixed_target_residual_fiber_card
    {K I J : Type*} [Field K] [Fintype K] [Fintype I] [Fintype J]
    (a : K) (W : ((I → K) × (J → K)) → Matrix I J K)
    (target : (I → K) × (J → K)) (residual : I → K) :
    Nat.card {uv : ((I → K) × (J → K)) × ((I → K) × (J → K)) //
      (targetCycleShear a W uv).1 = target ∧
      (targetCycleShear a W uv).2.1 = residual} =
      Fintype.card K ^ Fintype.card J := by
  classical
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun] using
    Fintype.card_congr (fixedTargetResidualFiberEquiv a W target residual)

end SqDH.AdaptiveCycleShear

#print axioms SqDH.AdaptiveCycleShear.targetCycleShear
#print axioms SqDH.AdaptiveCycleShear.fixed_target_residual_fiber_card
