import SqDHForestPartition
import SqDHGraphResidualRows

/-!
Build the arity-three reduction from an observed graph. The vertex types
index the two large slots and the small-slot type indexes the residual
columns. Multiple accepted occurrences can have the same endpoints.
-/

open scoped BigOperators

namespace SqDH.GraphBatch

open SqDH.GraphIncidence SqDH.GraphResidualRows SqDH.ForestPartition
  SqDH.CycleLabelTransfer

/-- Every observed batch satisfying the vertex budget has the requested
number of cancellable rows, with a bound on the total residual support.
The partition and the coefficient choices depend only on the edge data. -/
theorem exists_batch_reduction {K E L R S : Type*} [Field K]
    [DecidableEq E] [Fintype L] [Fintype R] [Fintype S]
    [DecidableEq L] [DecidableEq R] [DecidableEq S]
    (left : E → L) (right : E → R) (small : E → S) (edges : Finset E)
    (vertexBudget : Fintype.card L + Fintype.card R ≤ edges.card / 4)
    (n : ℕ) (rows : n ≤ edges.card / 2) :
    ∃ (P F : Finset E), P.card = n ∧ Disjoint P F ∧ P ⊆ edges ∧ F ⊆ edges ∧
      let Ap : Matrix ↑P (L ⊕ R) K := fun i => bipartiteRow (left i.val) (right i.val)
      let At : Matrix ↑F (L ⊕ R) K := fun j => bipartiteRow (left j.val) (right j.val)
      let Cp : Matrix ↑P S K := smallRows small P
      let Ct : Matrix ↑F S K := smallRows small F
      ∃ W : Matrix ↑P ↑F K, Ap + W * At = 0 ∧
        (∑ i : ↑P, (nonzeroColumns ((Cp + W * Ct) i)).card) ≤
          n * (walkBound edges.card + 1) := by
  have cover : Covers (Sum.inl ∘ left) (Sum.inr ∘ right) (Finset.univ : Finset (L ⊕ R)) edges :=
    fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  obtain ⟨P,F,count,disjoint,hP,hF,walks⟩ :=
    exists_short_pivots (Sum.inl ∘ left) (Sum.inr ∘ right) edges Finset.univ
      cover (by simpa using vertexBudget) n rows
  obtain ⟨W, cancellation, support⟩ :=
    matrix_from_forest_walks (K := K) left right P F (walkBound edges.card)
      (fun i => walks i.val i.property)
  refine ⟨P, F, count, disjoint, hP, hF, W, cancellation, ?_⟩
  calc
    _ ≤ ∑ _i : ↑P, (walkBound edges.card + 1) :=
      Finset.sum_le_sum fun i _ =>
        (small_row_card_le small P F W i).trans (Nat.add_le_add_right (support i) 1)
    _ = _ := by simp [count]

end SqDH.GraphBatch

#print axioms SqDH.GraphBatch.exists_batch_reduction
