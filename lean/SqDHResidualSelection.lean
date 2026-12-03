import Mathlib

/-!
Count residual-label fibers in the full attempt vector. After fixing
all targets, the chosen forest is disjoint from the chosen pivots. The
residual labels leave exactly the nonpivot coordinates free.
-/

namespace SqDH.ResidualSelection

variable {K I : Type*} [Field K] [DecidableEq I]

abbrev Other (P : Finset I) := {i : I // i ∉ P}

def forestInOther {P F : Finset I} (disjoint : Disjoint P F) (e : ↑F) : Other P :=
  ⟨e, fun h => Finset.disjoint_left.mp disjoint h e.property⟩

def residual {P F : Finset I} (W : Matrix ↑P ↑F K) (v : I → K) : ↑P → K :=
  (fun i : ↑P => v i) + W.mulVec (fun j : ↑F => v j)

def rebuild {P F : Finset I} (disjoint : Disjoint P F) (W : Matrix ↑P ↑F K)
    (r : ↑P → K) (other : Other P → K) (i : I) : K :=
  if h : i ∈ P then r ⟨i, h⟩ - W.mulVec (other ∘ forestInOther disjoint) ⟨i, h⟩
  else other ⟨i, h⟩

theorem rebuild_other {P F : Finset I} (disjoint : Disjoint P F) (W : Matrix ↑P ↑F K)
    (r : ↑P → K) (other : Other P → K) (i : Other P) :
    rebuild disjoint W r other i = other i := by
  simp [rebuild, i.property]

theorem rebuild_residual {P F : Finset I} (disjoint : Disjoint P F) (W : Matrix ↑P ↑F K)
    (r : ↑P → K) (other : Other P → K) :
    residual W (rebuild disjoint W r other) = r := by
  have forest : (fun j : ↑F => rebuild disjoint W r other j) = other ∘ forestInOther disjoint :=
    funext fun j => rebuild_other disjoint W r other (forestInOther disjoint j)
  unfold residual
  rw [forest]
  funext i
  simp [rebuild]

theorem rebuild_roundtrip {P F : Finset I} (disjoint : Disjoint P F) (W : Matrix ↑P ↑F K)
    (v : I → K) : rebuild disjoint W (residual W v) (fun i : Other P => v i) = v := by
  have forest : ((fun i : Other P => v i) ∘ forestInOther disjoint) = (fun j : ↑F => v j) := rfl
  funext i
  unfold rebuild
  rw [forest]
  by_cases h : i ∈ P
  · simp [h, residual]
  · simp [h]

/-- This equivalence is for the original full trial label pair, so it
includes labels of discarded attempts and unused accepted rows. -/
def fixedTargetFiberEquiv {P F : Finset I} (disjoint : Disjoint P F)
    (a : K) (target : I → K) (W : Matrix ↑P ↑F K) (r : ↑P → K) :
    {uv : (I → K) × (I → K) //
      (∀ i, uv.1 i + a * uv.2 i = target i) ∧ residual W uv.2 = r} ≃ (Other P → K) where
  toFun uv := fun i => uv.val.2 i
  invFun other := by
    let v := rebuild disjoint W r other
    exact ⟨(fun i => target i - a * v i, v),
      ⟨fun i => sub_add_cancel _ _, rebuild_residual disjoint W r other⟩⟩
  left_inv := by
    intro uv
    have vExact : rebuild disjoint W r (fun i : Other P => uv.val.2 i) = uv.val.2 := by
      calc
        _ = rebuild disjoint W (residual W uv.val.2) (fun i : Other P => uv.val.2 i) :=
          congrArg (fun t => rebuild disjoint W t (fun i : Other P => uv.val.2 i)) uv.property.2.symm
        _ = _ := rebuild_roundtrip disjoint W uv.val.2
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change target i - a * rebuild disjoint W r (fun j : Other P => uv.val.2 j) i = uv.val.1 i
      rw [vExact]
      exact (eq_sub_of_add_eq (uv.property.1 i)).symm
    · exact vExact
  right_inv := by
    intro other
    funext i
    exact rebuild_other disjoint W r other i

theorem fixed_target_residual_card {P F : Finset I} [Fintype K] [Fintype I]
    (disjoint : Disjoint P F) (a : K) (target : I → K) (W : Matrix ↑P ↑F K) (r : ↑P → K) :
    Nat.card {uv : (I → K) × (I → K) //
      (∀ i, uv.1 i + a * uv.2 i = target i) ∧ residual W uv.2 = r} =
      Fintype.card K ^ (Fintype.card I - P.card) := by
  classical
  rw [Nat.card_congr (fixedTargetFiberEquiv disjoint a target W r), Nat.card_eq_fintype_card,
    Fintype.card_fun]
  congr 1
  simp [Fintype.card_subtype_compl, Fintype.card_coe]

end SqDH.ResidualSelection

#print axioms SqDH.ResidualSelection.fixedTargetFiberEquiv
#print axioms SqDH.ResidualSelection.fixed_target_residual_card
