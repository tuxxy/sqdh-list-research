import SqDHGramRange
import SqDHSingularReadout

/-!
Count the output rows that can have a nonzero constant coefficient in
a row annihilator. A nonzero constant forces the row into the row space.
For a successful diagonal preconditioner that space has rank C.rank.
-/

open scoped BigOperators

namespace SqDH.ReadoutRows

variable {K : Type*} [Field K] {n f : ℕ}

def output (w : Fin n → K) : (Fin n → K) →ₗ[K] K := dotProductBilin K K w

theorem exists_output (l : (Fin n → K) →ₗ[K] K) : ∃ w, output w = l := by
  let w (i : Fin n) : K := l (Pi.single i 1)
  refine ⟨w, ?_⟩
  apply LinearMap.ext
  intro x
  have expand : (∑ i, x i • (Pi.single i (1 : K) : Fin n → K)) = x := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [ne.symm]
    · simp
  change dotProduct w x = l x
  conv_rhs => rw [← expand]
  simp [dotProduct, w, mul_comm]

/-- A factored functional is represented by a vector in the column
range of the transpose, namely in the original matrix's row space. -/
theorem mem_row_range_of_factors (B : Matrix (Fin n) (Fin n) K)
    (w : Fin n → K) (l : (Fin n → K) →ₗ[K] K)
    (factors : output w = l.comp B.mulVecLin) :
    w ∈ LinearMap.range B.transpose.mulVecLin := by
  obtain ⟨u, rfl⟩ := exists_output l
  have equal : w = Matrix.vecMul u B := by
    apply dotProduct_eq
    intro x
    rw [← Matrix.dotProduct_mulVec]
    exact congrFun (congrArg (fun z : (Fin n → K) →ₗ[K] K => (z : (Fin n → K) → K)) factors) x
  exact ⟨u, by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using equal.symm⟩

theorem constant_eq_zero_of_outside {d : ℕ} (B : Matrix (Fin n) (Fin n) K)
    (w : Fin n → K) (h0 : K) (coeff : Fin d → K)
    (outside : w ∉ LinearMap.range B.transpose.mulVecLin)
    (annihilator : ∀ x : Fin n → K,
      h0 * output w x + ∑ i : Fin d, coeff i *
        output w ((B.mulVecLin ^ ((i : ℕ) + 1)) x) = 0) : h0 = 0 := by
  by_contra nonzero
  obtain ⟨l, factors⟩ := SqDH.SingularReadout.output_factors_of_nonzero_constant
    B.mulVecLin (output w) h0 coeff nonzero annihilator
  exact outside (mem_row_range_of_factors B w l factors)

theorem gram_row_range_card [Fintype K] (C : Matrix (Fin n) (Fin f) K) (d : Fin f → K)
    (good : LinearMap.range (SqDH.GramRange.gram C d).mulVecLin =
      LinearMap.range C.mulVecLin) :
    Nat.card (LinearMap.range (SqDH.GramRange.gram C d).transpose.mulVecLin) =
      Fintype.card K ^ C.rank := by
  have rankEq : (SqDH.GramRange.gram C d).rank = C.rank := by
    simpa only [Matrix.finrank_range_mulVecLin] using
      congrArg (fun U : Submodule K (Fin n → K) => Module.finrank K U) good
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card,
    Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, rankEq]

end SqDH.ReadoutRows

#print axioms SqDH.ReadoutRows.constant_eq_zero_of_outside
#print axioms SqDH.ReadoutRows.gram_row_range_card
