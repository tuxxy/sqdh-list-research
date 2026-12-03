import SqDHReadoutRows
import SqDHTargetDependency

/-!
The finite scalar projection bound. A proper scalar annihilator divides
the row annihilator with one irreducible factor removed. Removing that
factor gives a nonzero row by row minimality. The corresponding kernel
therefore contains only a 1/q fraction of label vectors.
-/

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Polynomial

namespace SqDH.ProjectionFailure

variable {K : Type*} [Field K]

noncomputable def factors (p : K[X]) : Finset K[X] := by
  classical
  exact (normalizedFactors p).toFinset

theorem mem_factors {m p : K[X]} (hm : m ≠ 0) :
    p ∈ factors m ↔ Irreducible p ∧ p.Monic ∧ p ∣ m := by
  classical
  simpa only [factors, Multiset.mem_toFinset] using Polynomial.mem_normalizedFactors_iff
    (p := p) hm

theorem factors_card_le (m : K[X]) : (factors m).card ≤ m.natDegree := by
  classical
  by_cases zero : m = 0
  · simp [factors, zero]
  have compare (s : Multiset K[X]) (positive : ∀ p ∈ s, 1 ≤ p.natDegree) :
      s.card ≤ (s.map natDegree).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons p tail ih =>
      have one := positive p (Multiset.mem_cons_self _ _)
      have tailBound := ih fun q hq => positive q (Multiset.mem_cons_of_mem hq)
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      omega
  unfold factors
  refine (Multiset.toFinset_card_le (m := normalizedFactors m)).trans ?_
  rw [← sum_natDegree_normalizedFactors]
  apply compare
  intro p hp
  apply Nat.succ_le_of_lt
  exact ((Polynomial.mem_normalizedFactors_iff zero).mp hp).1.natDegree_pos

theorem proper_divisor_dvd_quotient {m h : K[X]} (hm : m.Monic) (hh : h.Monic)
    (dvd : h ∣ m) (proper : h ≠ m) :
    ∃ p ∈ factors m, h ∣ m /ₘ p := by
  obtain ⟨s, hs⟩ := dvd
  have ms : (h * s).Monic := hs ▸ hm
  have sm : s.Monic := hh.of_mul_monic_left ms
  have su : ¬ IsUnit s := by
    intro unit
    apply proper
    simpa [sm.eq_one_of_isUnit unit] using hs.symm
  obtain ⟨p, pm, irreducible, ⟨t, ht⟩⟩ := exists_monic_irreducible_factor s su
  have multiply : m = p * (h * t) := by
    rw [hs, ht]
    ring
  refine ⟨p, (mem_factors hm.ne_zero).mpr ⟨irreducible, pm, ⟨h * t, multiply⟩⟩, ?_⟩
  rw [multiply, mul_divByMonic_cancel_left _ pm]
  exact ⟨t, rfl⟩

theorem quotient_nonzero_and_lower {m p : K[X]} (hm : m.Monic) (hp : p ∈ factors m) :
    m /ₘ p ≠ 0 ∧ (m /ₘ p).natDegree < m.natDegree := by
  obtain ⟨irr, mono, ⟨s, hm'⟩⟩ := (mem_factors hm.ne_zero).mp hp
  have s0 : s ≠ 0 := by
    intro h
    exact hm.ne_zero (by simp [hm', h])
  have quotient : m /ₘ p = s := by rw [hm', mul_divByMonic_cancel_left _ mono]
  refine ⟨by rwa [quotient], ?_⟩
  rw [quotient, hm', natDegree_mul mono.ne_zero s0]
  have := irr.natDegree_pos
  omega

variable {n : ℕ}

noncomputable def polynomialRow (T : Module.End K (Fin n → K)) (w : Fin n → K) (p : K[X]) :
    (Fin n → K) →ₗ[K] K :=
  (SqDH.ReadoutRows.output w).comp (aeval T p)

theorem scalar_annihilator_multiples (T : Module.End K (Fin n → K))
    (w v : Fin n → K) (h : K[X])
    (shifts : ∀ j : ℕ, polynomialRow T w h ((T ^ j) v) = 0) :
    ∀ p : K[X], polynomialRow T w (h * p) v = 0 := by
  intro p
  simp only [polynomialRow, map_mul, LinearMap.comp_apply, mul_apply_eq_comp] at shifts ⊢
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial j a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    simpa [mul_apply_eq_comp] using congrArg (fun x : K => a * x) (shifts j)

theorem zero_count [Fintype K] [DecidableEq K] (l : (Fin n → K) →ₗ[K] K) (nonzero : l ≠ 0) :
    (Finset.univ.filter fun v : Fin n → K => l v = 0).card =
      Fintype.card K ^ (n - 1) := by
  classical
  obtain ⟨w, rfl⟩ := SqDH.ReadoutRows.exists_output l
  have hw : w ≠ 0 := by
    intro zero
    exact nonzero (by simp [SqDH.ReadoutRows.output, zero])
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  simpa only [SqDH.ReadoutRows.output, dotProductBilin_apply_apply, dotProduct,
    Fintype.card_fin] using SqDH.TargetDependency.dot_fiber_card w j hj 0

/-- Every failure to see the whole row annihilator is in one of at most
its degree many kernels. The scalar annihilator may depend on the sampled
label vector. The row operator and row annihilator are fixed. -/
theorem bad_projection_count_le [Fintype K] [DecidableEq K]
    (T : Module.End K (Fin n → K)) (w : Fin n → K) (m : K[X]) (hm : m.Monic)
    (minimal : ∀ p : K[X], p ≠ 0 → p.natDegree < m.natDegree → polynomialRow T w p ≠ 0)
    (h : (Fin n → K) → K[X]) (monic : ∀ v, (h v).Monic)
    (dvd : ∀ v, h v ∣ m)
    (annihilates : ∀ (v : Fin n → K) (j : ℕ), polynomialRow T w (h v) ((T ^ j) v) = 0) :
    ((Finset.univ.filter fun v => h v ≠ m).card) ≤
      m.natDegree * (Fintype.card K ^ (n - 1)) := by
  classical
  let zeros (p : K[X]) := Finset.univ.filter fun v : Fin n → K =>
    polynomialRow T w (m /ₘ p) v = 0
  have cover : (Finset.univ.filter fun v => h v ≠ m) ⊆ (factors m).biUnion zeros := by
    intro v hv
    obtain ⟨p, hp, ⟨q, hq⟩⟩ :=
      proper_divisor_dvd_quotient hm (monic v) (dvd v) (Finset.mem_filter.mp hv).2
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hq.symm ▸ scalar_annihilator_multiples T w v (h v) (annihilates v) q⟩⟩
  calc
    _ ≤ ((factors m).biUnion zeros).card := Finset.card_le_card cover
    _ ≤ ∑ p ∈ factors m, (zeros p).card := Finset.card_biUnion_le
    _ = (factors m).card * Fintype.card K ^ (n - 1) := by
      have cardAt (p : K[X]) (hp : p ∈ factors m) :
          (zeros p).card = Fintype.card K ^ (n - 1) := by
        have ⟨nonzero, lower⟩ := quotient_nonzero_and_lower hm hp
        exact zero_count _ (minimal _ nonzero lower)
      rw [Finset.sum_congr rfl cardAt]
      simp
    _ ≤ _ := Nat.mul_le_mul_right _ (factors_card_le m)

end SqDH.ProjectionFailure

#print axioms SqDH.ProjectionFailure.bad_projection_count_le
