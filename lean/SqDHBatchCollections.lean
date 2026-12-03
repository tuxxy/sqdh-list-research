import SqDHUniformTargets
import SqDHThreeSlotSeed
import SqDHAdaptiveLabels

/-!
Use the first N accepted indices in the capped experiment. Their selection
depends on the targets and the fixed seed. The exact label fiber applies
to this stopping rule.
-/

namespace SqDH.BatchCollections

open SqDH.UniformTargets SqDH.ThreeSlotSeed SqDH.SeedComposition

variable {G : Type*} [DecidableEq G] {M : ℕ}

def acceptedIndices (A : Finset G) (targets : Fin M → G) : Finset (Fin M) :=
  Finset.univ.filter fun i => targets i ∈ A

def firstAccepted (N : ℕ) (A : Finset G) (targets : Fin M → G) : Finset (Fin M) :=
  ((acceptedIndices A targets).sort.take N).toFinset

theorem first_accepted_card (N : ℕ) (A : Finset G) (targets : Fin M → G) :
    (firstAccepted N A targets).card = min N (acceptedIndices A targets).card := by
  unfold firstAccepted
  have distinct : ((acceptedIndices A targets).sort.take N).Nodup :=
    (Finset.sort_nodup _ _).take
  rw [List.toFinset_card_of_nodup distinct, List.length_take, Finset.length_sort]

theorem selected_target_accepted (N : ℕ) (A : Finset G) (targets : Fin M → G)
    {i : Fin M} (h : i ∈ firstAccepted N A targets) : targets i ∈ A := by
  have seen := List.mem_of_mem_take (List.mem_toFinset.mp h)
  have original : i ∈ acceptedIndices A targets := by simpa using seen
  exact (Finset.mem_filter.mp original).2

/-- Failure of the actual prefix rule is the same event as fewer than
N accepting targets among the capped independent draws. -/
theorem prefix_failure_count [Fintype G] [Nonempty G] (N : ℕ) (A : Finset G)
    (μ : ℝ) (positive : 0 < N) (hμ : 0 < μ) (covered : μ / 4 ≤ density A)
    (cap : Nat.ceil (8 * (N : ℝ) / μ) ≤ M) :
    (N : ℝ) * ((Finset.univ.filter fun targets : Fin M → G =>
      (firstAccepted N A targets).card < N).card : ℝ) ≤
      2 * (Fintype.card (Fin M → G) : ℝ) := by
  classical
  have event_eq : (Finset.univ.filter fun targets : Fin M → G =>
      (firstAccepted N A targets).card < N) =
        Finset.univ.filter fun targets : Fin M → G => hits A targets < N := by
    ext targets
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, first_accepted_card, hits_eq_card,
      Nat.cast_lt]
    unfold acceptedIndices
    omega
  rw [event_eq]
  exact cap_failure_count A μ N positive hμ covered cap

theorem good_seed_prefix_failure_count [Fintype G] [AddCommGroup G]
    {S : Fin 3 → Type*} [∀ i, Fintype (S i)]
    (selected : ∀ i, G → Finset (S i)) (ω : (i : Fin 3) → S i)
    {B L : ℝ} (hB : 0 < B) (hL : 0 < L)
    (first : |slotSize selected ω 0 - B| ≤ B / 6)
    (second : |slotSize selected ω 1 - B| ≤ B / 6)
    (third : |slotSize selected ω 2 - L| ≤ L / 6)
    (collisions : (collisionCount selected ω : ℝ) ≤ B ^ 2 * L / 4)
    (N : ℕ) (positive : 0 < N)
    (cap : Nat.ceil (8 * (N : ℝ) / (B ^ 2 * L / Fintype.card G)) ≤ M) :
    (N : ℝ) * ((Finset.univ.filter fun targets : Fin M → G =>
      (firstAccepted N (acceptedTargets selected ω) targets).card < N).card : ℝ) ≤
      2 * (Fintype.card (Fin M → G) : ℝ) := by
  have yield := (yield_of_good_seed selected ω hB.le hL.le first second third collisions).1
  have qpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  refine prefix_failure_count N _ (B ^ 2 * L / Fintype.card G) positive (by positivity) ?_ cap
  unfold density
  convert div_le_div_of_nonneg_right yield qpos.le using 1
  ring

theorem selected_labels_fiber_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (a : K) (N : ℕ) (A : Finset K) (target : Fin M → K)
    (v : ↑(firstAccepted N A target) → K) :
    Nat.card {uv : (Fin M → K) × (Fin M → K) //
      (∀ i, uv.1 i + a * uv.2 i = target i) ∧
      (∀ i : ↑(firstAccepted N A target), uv.2 i = v i)} =
        Fintype.card K ^ (M - (firstAccepted N A target).card) := by
  simpa only [Fintype.card_fin] using
    SqDH.AdaptiveLabels.fixed_target_selected_fiber_card a target (firstAccepted N A) v

end SqDH.BatchCollections

#print axioms SqDH.BatchCollections.good_seed_prefix_failure_count
#print axioms SqDH.BatchCollections.selected_labels_fiber_card
