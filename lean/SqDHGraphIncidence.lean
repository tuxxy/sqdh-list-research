import SqDHBallPaths
import SqDHCycleLabelTransfer

/-!
Use the edge IDs of a forest walk to supply the coefficients of a cycle
row. The finite list records the signs and multiplicity of the actual
steps. Repeated traversals and parallel edge IDs are both allowed.
-/

open scoped BigOperators

namespace SqDH.GraphIncidence

open SqDH.BallPaths SqDH.CycleLabelTransfer

def stepSign (K : Type*) [Ring K] (forward : Bool) : K :=
  if forward then 1 else -1

def signedSum {K J A : Type*} [Ring K] [AddCommGroup A] [Module K A]
    (row : J → A) (steps : List (J × Bool)) : A :=
  (steps.map fun step => stepSign K step.2 • row step.1).sum

theorem signedSum_append {K J A : Type*} [Ring K] [AddCommGroup A] [Module K A]
    (row : J → A) (p q : List (J × Bool)) :
    signedSum (K := K) row (p ++ q) = signedSum (K := K) row p + signedSum (K := K) row q := by
  simp [signedSum, List.sum_append]

def stepCoefficients {K J : Type*} [Ring K] [DecidableEq J]
    (steps : List (J × Bool)) : J → K :=
  signedSum (K := K) (fun j => Pi.single j (1 : K)) steps

/-- Group signed occurrences of each edge into a single coefficient. -/
theorem sum_stepCoefficients {K J A : Type*} [Field K] [Fintype J] [DecidableEq J]
    [AddCommGroup A] [Module K A] (row : J → A) (steps : List (J × Bool)) :
    (∑ j, (stepCoefficients (K := K) steps j) • row j) = signedSum (K := K) row steps := by
  induction steps with
  | nil => simp [stepCoefficients, signedSum]
  | cons step tail ih =>
    have first : (∑ j, (stepSign K step.2 * (Pi.single step.1 (1 : K) : J → K) j) • row j) =
        stepSign K step.2 • row step.1 := by
      rw [Finset.sum_eq_single step.1]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    change (∑ j, (stepSign K step.2 * (Pi.single step.1 (1 : K) : J → K) j +
      stepCoefficients (K := K) tail j) • row j) = _
    rw [show signedSum (K := K) row (step :: tail) =
      stepSign K step.2 • row step.1 + signedSum (K := K) row tail by rfl]
    simp only [add_smul, Finset.sum_add_distrib, first, ih]

theorem coeff_zero_outside {K J : Type*} [Field K] [DecidableEq J]
    (steps : List (J × Bool)) (j : J) (absent : j ∉ steps.map Prod.fst) :
    stepCoefficients (K := K) steps j = 0 := by
  induction steps with
  | nil => rfl
  | cons step tail ih =>
    have h₁ : j ≠ step.1 := fun eq => absent (List.mem_cons.mpr (Or.inl eq))
    have h₂ : j ∉ tail.map Prod.fst := fun mem => absent (List.mem_cons.mpr (Or.inr mem))
    change stepSign K step.2 * (Pi.single step.1 (1 : K) : J → K) j +
      stepCoefficients (K := K) tail j = 0
    rw [ih h₂]
    simp [h₁]

noncomputable def nonzeroColumns {K J : Type*} [Zero K] [Fintype J]
    (row : J → K) : Finset J := by
  classical
  exact Finset.univ.filter fun j => row j ≠ 0

theorem nonzeroColumns_stepCoefficients_le {K J : Type*}
    [Field K] [Fintype J] [DecidableEq J] (steps : List (J × Bool)) :
    (nonzeroColumns (stepCoefficients (K := K) steps)).card ≤ steps.length := by
  classical
  have support : nonzeroColumns (stepCoefficients (K := K) steps) ⊆
      (steps.map Prod.fst).toFinset := by
    intro j hj
    have nonzero : stepCoefficients (K := K) steps j ≠ 0 := (Finset.mem_filter.mp hj).2
    exact List.mem_toFinset.mpr (by
      by_contra absent
      exact nonzero (coeff_zero_outside steps j absent))
  exact (Finset.card_le_card support).trans (by simpa using List.toFinset_card_le (steps.map Prod.fst))

/-- An edge-indexed walk gives a list of signed forest edges whose row
sum equals the incidence of the two ends of the walk. -/
theorem Walk.exists_signed_steps {K E V : Type*} [Field K] [DecidableEq V]
    {left right : E → V} {forest : Finset E} {root x : V} {path : List E}
    (walk : Walk left right forest root x path) :
    ∃ steps : List (↑forest × Bool), steps.length = path.length ∧
      signedSum (K := K) (fun e => edgeIncidence (K := K) (left e.val) (right e.val)) steps =
        edgeIncidence (K := K) root x := by
  induction walk with
  | nil => exact ⟨[], rfl, by simp [signedSum, edgeIncidence]⟩
  | @step x y path prev e he joins ih =>
    obtain ⟨steps, len, telescopes⟩ := ih
    rcases joins with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · refine ⟨steps ++ [(⟨e, he⟩, true)], by simp [len], ?_⟩
      rw [signedSum_append, telescopes]
      simp [signedSum, stepSign, hl, hr, edgeIncidence]
    · refine ⟨steps ++ [(⟨e, he⟩, false)], by simp [len], ?_⟩
      rw [signedSum_append, telescopes]
      simp only [signedSum, List.map_singleton, List.sum_singleton, hl, hr, stepSign,
        Bool.false_eq_true, ite_false, neg_smul, one_smul, edgeIncidence]
      abel

/-- For each retained edge with a short forest walk between its endpoints,
subtract the signed walk. This gives a sparse matrix that cancels both
large factor-base blocks in their original plus-plus representation. -/
theorem matrix_from_forest_walks {K E L R : Type*} [Field K]
    [DecidableEq L] [DecidableEq R]
    (left : E → L) (right : E → R) (pivots forest : Finset E) (maxLength : ℕ)
    (walks : ∀ i : ↑pivots, ∃ p,
      Walk (Sum.inl ∘ left) (Sum.inr ∘ right) forest
        (Sum.inl (left i.val)) (Sum.inr (right i.val)) p ∧ p.length ≤ maxLength) :
    let Ap : Matrix ↑pivots (L ⊕ R) K := fun i => bipartiteRow (left i.val) (right i.val)
    let At : Matrix ↑forest (L ⊕ R) K := fun j => bipartiteRow (left j.val) (right j.val)
    ∃ W : Matrix ↑pivots ↑forest K, Ap + W * At = 0 ∧
      ∀ i, (nonzeroColumns (W i)).card ≤ maxLength := by
  classical
  intro Ap At
  have signed (i : ↑pivots) : ∃ s : List (↑forest × Bool), s.length ≤ maxLength ∧
      signedSum (K := K)
        (fun j => edgeIncidence (K := K) (Sum.inl (left j.val)) (Sum.inr (right j.val))) s =
          edgeIncidence (K := K) (Sum.inl (left i.val)) (Sum.inr (right i.val)) := by
    obtain ⟨p, walk, bound⟩ := walks i
    obtain ⟨s, len, h⟩ := Walk.exists_signed_steps (K := K) walk
    exact ⟨s, len.le.trans bound, h⟩
  choose steps bound incidence using signed
  let W : Matrix ↑pivots ↑forest K := fun i j => -(stepCoefficients (K := K) (steps i) j)
  refine ⟨W, ?_, ?_⟩
  · funext i v
    have row : bipartiteRow (K := K) (left i.val) (right i.val) +
        ∑ j : ↑forest, W i j • bipartiteRow (left j.val) (right j.val) = 0 := by
      apply (bipartiteColumnSigns (K := K) (L := L) (R := R)).injective
      simp only [map_add, map_sum, map_smul, bipartiteColumnSigns_row, map_zero]
      dsimp only [W]
      simp_rw [neg_smul]
      rw [Finset.sum_neg_distrib, sum_stepCoefficients, incidence, add_neg_cancel]
    have h := congrFun row v
    change (Ap + W * At) i v = 0
    rw [Matrix.add_apply, Matrix.mul_apply]
    simpa only [Ap, At, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
  · intro i
    have support : nonzeroColumns (W i) = nonzeroColumns (stepCoefficients (K := K) (steps i)) := by
      ext j
      simp [nonzeroColumns, W]
    rw [support]
    exact (nonzeroColumns_stepCoefficients_le (steps i)).trans (bound i)

end SqDH.GraphIncidence

#print axioms SqDH.GraphIncidence.Walk.exists_signed_steps
#print axioms SqDH.GraphIncidence.matrix_from_forest_walks
