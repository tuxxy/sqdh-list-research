import SqDHDiagonalPreconditioning

/-!
Use a basis of the row space to apply the diagonal determinant bound to
a singular matrix. The selected rows and minor are witnesses in the
proof. The diagonal sampling itself does not use either witness.
-/

namespace SqDH.GramRange

open SqDH.DiagonalPreconditioning

variable {K : Type*} [Field K] {n f : ℕ}

def gram (C : Matrix (Fin n) (Fin f) K) (d : Fin f → K) : Matrix (Fin n) (Fin n) K :=
  weightedGram C.transpose d

theorem range_le (C : Matrix (Fin n) (Fin f) K) (d : Fin f → K) :
    LinearMap.range (gram C d).mulVecLin ≤ LinearMap.range C.mulVecLin := by
  have h : gram C d = C * (Matrix.diagonal d * C.transpose) := by
    simp [gram, weightedGram, Matrix.mul_assoc]
  rw [h, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem gram_submatrix (C : Matrix (Fin n) (Fin f) K) (d : Fin f → K)
    {r : ℕ} (e : Fin r → Fin n) :
    (gram C d).submatrix e e = gram (C.submatrix e id) d := by
  ext i j
  simp [gram, weightedGram_apply]

theorem range_eq_of_rank_minor (C : Matrix (Fin n) (Fin f) K) (d : Fin f → K)
    (e : Fin C.rank → Fin n) (good : (gram (C.submatrix e id) d).det ≠ 0) :
    LinearMap.range (gram C d).mulVecLin = LinearMap.range C.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le (range_le C d)
  rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
  have rank_minor := Matrix.rank_of_det_ne_zero good
  rw [← gram_submatrix C d e, Fintype.card_fin] at rank_minor
  rw [← rank_minor]
  exact Matrix.rank_submatrix_le (gram C d) e e

theorem exists_rank_rows (C : Matrix (Fin n) (Fin f) K) :
    ∃ e : Fin C.rank ↪ Fin n, (C.submatrix e id).rank = C.rank := by
  classical
  obtain ⟨κ, a, injective, span_eq, independent⟩ := exists_linearIndependent' K C.row
  let _ : Finite κ := Finite.of_injective a injective
  let _ : Fintype κ := Fintype.ofFinite κ
  have cardinality : Fintype.card κ = C.rank := by
    calc
      _ = Module.finrank K (Submodule.span K (Set.range (C.row ∘ a))) :=
        linearIndependent_iff_card_eq_finrank_span.mp independent
      _ = _ := by rw [span_eq, Matrix.finrank_span_range_row]
  let bijection : Fin C.rank ≃ κ := Fintype.equivOfCardEq (by simpa using cardinality.symm)
  let e : Fin C.rank ↪ Fin n := ⟨a ∘ bijection, injective.comp bijection.injective⟩
  refine ⟨e, ?_⟩
  have rows : LinearIndependent K (C.submatrix e id).row := by
    change LinearIndependent K (C.row ∘ a ∘ bijection)
    exact independent.comp bijection bijection.injective
  simpa using rows.rank_matrix

noncomputable def badWeights [Fintype K] (C : Matrix (Fin n) (Fin f) K) :
    Finset (Fin f → K) := by
  classical
  exact Finset.univ.filter fun d =>
    LinearMap.range (gram C d).mulVecLin ≠ LinearMap.range C.mulVecLin

/-- For arbitrary rank r, at most an r/q fraction of diagonal samples
fail to give the complete column range. -/
theorem range_failure_fraction_le [Fintype K] (C : Matrix (Fin n) (Fin f) K) :
    ((badWeights C).card : ℚ≥0) / (Fintype.card K : ℚ≥0) ^ f ≤
      (C.rank : ℚ≥0) / Fintype.card K := by
  classical
  obtain ⟨e, full_rank⟩ := exists_rank_rows C
  let A := C.submatrix e id
  have span_full : Submodule.span K (Set.range A.transpose) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change Module.finrank K (Submodule.span K (Set.range A.transpose.row)) = _
    rw [Matrix.finrank_span_range_row, Matrix.rank_transpose, Module.finrank_pi]
    exact full_rank.trans (Fintype.card_fin _).symm
  have determinant := singular_fraction_le_of_span_eq_top A.transpose span_full
  have subset : badWeights C ⊆ Finset.univ.filter fun d : Fin f → K =>
      (weightedGram A.transpose d).det = 0 := by
    intro d hd
    have bad : LinearMap.range (gram C d).mulVecLin ≠ LinearMap.range C.mulVecLin :=
      (Finset.mem_filter.mp hd).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by
      by_contra good
      exact bad (range_eq_of_rank_minor C d e good)⟩
  have count : ((badWeights C).card : ℚ≥0) ≤
      ((Finset.univ.filter fun d : Fin f → K => (weightedGram A.transpose d).det = 0).card : ℚ≥0) :=
    by exact_mod_cast Finset.card_le_card subset
  exact (div_le_div_of_nonneg_right count (by positivity)).trans determinant

end SqDH.GramRange

#print axioms SqDH.GramRange.range_eq_of_rank_minor
#print axioms SqDH.GramRange.exists_rank_rows
#print axioms SqDH.GramRange.range_failure_fraction_le
