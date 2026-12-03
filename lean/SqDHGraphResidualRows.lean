import SqDHGraphIncidence

/-!
At arity three each edge carries one small-slot point. The cycle
combination leaves a sparse row in the small block and transforms both
scalar labels by the same pivot-plus-forest map.
-/

open scoped BigOperators

namespace SqDH.GraphResidualRows

open SqDH.GraphIncidence SqDH.BallPaths SqDH.CycleLabelTransfer

def smallRows {K E S : Type*} [Field K] [DecidableEq S]
    (small : E → S) (edges : Finset E) : Matrix ↑edges S K :=
  fun i => Pi.single (small i.val) 1

theorem small_row_card_le {K E S : Type*} [Field K] [Fintype S] [DecidableEq S]
    (small : E → S) (pivots forest : Finset E) (W : Matrix ↑pivots ↑forest K) (i : ↑pivots) :
    (nonzeroColumns ((smallRows (K := K) small pivots + W * smallRows (K := K) small forest) i)).card ≤
      (nonzeroColumns (W i)).card + 1 := by
  classical
  have support : nonzeroColumns ((smallRows (K := K) small pivots + W * smallRows (K := K) small forest) i) ⊆
      insert (small i.val) ((nonzeroColumns (W i)).image (fun j => small j.val)) := by
    intro s hs
    by_contra absent
    have nonzero : (smallRows (K := K) small pivots + W * smallRows (K := K) small forest) i s ≠ 0 :=
      (Finset.mem_filter.mp hs).2
    apply nonzero
    have h₀ : s ≠ small i.val := fun h => absent (Finset.mem_insert.mpr (Or.inl h))
    have h₁ (j : ↑forest) : W i j * smallRows (K := K) small forest j s = 0 := by
      by_cases coef : W i j = 0
      · simp [coef]
      · have member : j ∈ nonzeroColumns (W i) := by
          simpa [nonzeroColumns] using coef
        have h : s ≠ small j.val := fun eq => absent (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_image.mpr ⟨j, member, eq.symm⟩)))
        simp [smallRows, h]
    have total : (W * smallRows (K := K) small forest) i s = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ => h₁ j
    rw [Matrix.add_apply, total, add_zero]
    simp [smallRows, h₀]
  calc
    _ ≤ (insert (small i.val) ((nonzeroColumns (W i)).image (fun j => small j.val))).card :=
      Finset.card_le_card support
    _ ≤ ((nonzeroColumns (W i)).image (fun j => small j.val)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ _ := Nat.add_le_add_right Finset.card_image_le _

/-- Forest walks supply every input to the cycle cancellation step. For
any original scalar relations, the same coefficient matrix transforms
both labels and leaves at most one more nonzero column than walk steps.
The construction of this matrix does not use either scalar label. -/
theorem reduce_from_walks {K E L R S : Type*} [Field K]
    [Fintype L] [Fintype R] [Fintype S] [DecidableEq L] [DecidableEq R] [DecidableEq S]
    (left : E → L) (right : E → R) (small : E → S)
    (pivots forest : Finset E) (maxLength : ℕ)
    (walks : ∀ i : ↑pivots, ∃ p,
      Walk (Sum.inl ∘ left) (Sum.inr ∘ right) forest
        (Sum.inl (left i.val)) (Sum.inr (right i.val)) p ∧ p.length ≤ maxLength) :
    let Ap : Matrix ↑pivots (L ⊕ R) K := fun i => bipartiteRow (left i.val) (right i.val)
    let At : Matrix ↑forest (L ⊕ R) K := fun j => bipartiteRow (left j.val) (right j.val)
    let Cp : Matrix ↑pivots S K := smallRows small pivots
    let Ct : Matrix ↑forest S K := smallRows small forest
    ∃ W : Matrix ↑pivots ↑forest K,
      (∀ i, (nonzeroColumns ((Cp + W * Ct) i)).card ≤ maxLength + 1) ∧
      (∀ (zLarge : (L ⊕ R) → K) (zSmall : S → K)
          (up vp : ↑pivots → K) (ut vt : ↑forest → K) (a : K),
        Ap.mulVec zLarge + Cp.mulVec zSmall = up + a • vp →
        At.mulVec zLarge + Ct.mulVec zSmall = ut + a • vt →
        (Cp + W * Ct).mulVec zSmall =
          (up + W.mulVec ut) + a • (vp + W.mulVec vt)) := by
  intro Ap At Cp Ct
  obtain ⟨W, cancels, support⟩ :=
    matrix_from_forest_walks (K := K) left right pivots forest maxLength walks
  refine ⟨W, ?_, ?_⟩
  · intro i
    exact (small_row_card_le small pivots forest W i).trans (Nat.add_le_add_right (support i) 1)
  · intro zLarge zSmall up vp ut vt a hp ht
    exact eliminate_large_columns W Ap At Cp Ct zLarge zSmall up vp ut vt a hp ht cancels

end SqDH.GraphResidualRows

#print axioms SqDH.GraphResidualRows.small_row_card_le
#print axioms SqDH.GraphResidualRows.reduce_from_walks
