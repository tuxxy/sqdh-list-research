import Mathlib

/-!
Residual volume over sequential vertex-set deletions in a finite
edge-indexed multigraph. Each occurrence of parallel edges is a distinct
element of the edge type. The deleted sets are explicit inputs.
-/

open scoped BigOperators

namespace SqDH.GraphDeletion

variable {V E : Type*} [DecidableEq V]

def remaining (left right : E → V) (edges : Finset E) (ball : Finset V) : Finset E :=
  edges.filter fun e => left e ∉ ball ∧ right e ∉ ball

def boundary (left right : E → V) (edges : Finset E) (ball : Finset V) : ℕ :=
  (edges.filter fun e =>
    (left e ∈ ball ∧ right e ∉ ball) ∨ (left e ∉ ball ∧ right e ∈ ball)).card

/-- Sum of residual degrees of vertices in the deleted set, counted by
endpoints. Internal edges contribute twice and boundary edges once. -/
def volume (left right : E → V) (edges : Finset E) (ball : Finset V) : ℕ :=
  ∑ e ∈ edges, ((if left e ∈ ball then 1 else 0) + (if right e ∈ ball then 1 else 0))

theorem volume_add_remaining_le (left right : E → V) (edges : Finset E) (ball : Finset V) :
    volume left right edges ball + 2 * (remaining left right edges ball).card ≤
      2 * edges.card := by
  have hcard : (remaining left right edges ball).card =
      ∑ e ∈ edges, if left e ∉ ball ∧ right e ∉ ball then 1 else 0 := by
    rw [remaining, Finset.card_filter]
  rw [volume, hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _e ∈ edges, 2 := by
      apply Finset.sum_le_sum
      intro e _
      by_cases hl : left e ∈ ball <;> by_cases hr : right e ∈ ball <;> simp [hl, hr]
    _ = _ := by simp [Nat.mul_comm]

/-- Take the next breadth-first layer using the residual edge IDs. -/
def expand (left right : E → V) (edges : Finset E) (ball : Finset V) : Finset V :=
  (ball ∪ (edges.filter fun e => left e ∈ ball).image right) ∪
    (edges.filter fun e => right e ∈ ball).image left

/-- Expansion adds an incidence at the outside endpoint of each boundary
edge, preserving the incidences already present. -/
theorem volume_add_boundary_le_expanded (left right : E → V)
    (edges : Finset E) (ball : Finset V) :
    volume left right edges ball + boundary left right edges ball ≤
      volume left right edges (expand left right edges ball) := by
  have retain : ball ⊆ expand left right edges ball := fun v hv =>
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hv)))
  have addRight (e : E) (he : e ∈ edges) (h : left e ∈ ball) :
      right e ∈ expand left right edges ball :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,h⟩)))))
  have addLeft (e : E) (he : e ∈ edges) (h : right e ∈ ball) :
      left e ∈ expand left right edges ball :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,h⟩)))
  rw [volume, boundary, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  by_cases hl : left e ∈ ball
  · by_cases hr : right e ∈ ball
    · simp [hl, hr, retain hl, retain hr]
    · simp [hl, hr, retain hl, addRight e he hl]
  · by_cases hr : right e ∈ ball
    · simp [hl, hr, addLeft e he hr, retain hr]
    · simp [hl, hr]

def ballAt (left right : E → V) (edges : Finset E) (root : V) : ℕ → Finset V
  | 0 => {root}
  | k + 1 => expand left right edges (ballAt left right edges root k)

/-- A nonisolated root has a ball with boundary at most one eighth of its
volume at radius at most six times the base-two logarithm bound. -/
theorem exists_small_boundary_ball (left right : E → V) (edges : Finset E)
    (root : V) (nonisolated : 0 < volume left right edges {root}) :
    ∃ k ≤ 6 * (Nat.log 2 (2 * edges.card) + 1),
      8 * boundary left right edges (ballAt left right edges root k) ≤
        volume left right edges (ballAt left right edges root k) := by
  let bound := Nat.log 2 (2 * edges.card) + 1
  let v (k : ℕ) := volume left right edges (ballAt left right edges root k)
  let cut (k : ℕ) := boundary left right edges (ballAt left right edges root k)
  change ∃ k ≤ 6 * bound, 8 * cut k ≤ v k
  by_contra! bad
  have step (k : ℕ) (hk : k ≤ 6 * bound) : 9 * v k ≤ 8 * v (k + 1) := by
    have h := volume_add_boundary_le_expanded left right edges (ballAt left right edges root k)
    change v k + cut k ≤ v (k + 1) at h
    have hb := bad k hk
    omega
  have growth (r i : ℕ) (hi : r + i ≤ 6 * bound) :
      9 ^ i * v r ≤ 8 ^ i * v (r + i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := ih (by omega)
      rw [pow_succ, pow_succ]
      calc
        _ = 9 * (9 ^ i * v r) := by ring
        _ ≤ 9 * (8 ^ i * v (r + i)) := Nat.mul_le_mul_left _ h
        _ = 8 ^ i * (9 * v (r + i)) := by ring
        _ ≤ 8 ^ i * (8 * v (r + i + 1)) :=
          Nat.mul_le_mul_left _ (step (r + i) (by omega))
        _ = _ := by simp only [Nat.add_assoc, mul_assoc]
  have doubling (j : ℕ) (hj : j ≤ bound) : 2 ^ j ≤ v (6 * j) := by
    induction j with
    | zero => simpa [v, ballAt] using Nat.succ_le_of_lt nonisolated
    | succ j ih =>
      have h := growth (6 * j) 6 (by omega)
      norm_num [show (6 * j + 6) = 6 * (j + 1) by omega] at h
      have hd : 2 * v (6 * j) ≤ v (6 * (j + 1)) := by omega
      rw [pow_succ, mul_comm]
      exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans hd
  have hlimit := volume_add_remaining_le left right edges (ballAt left right edges root (6 * bound))
  change v (6 * bound) + _ ≤ _ at hlimit
  have hp := doubling bound le_rfl
  have hl : 2 * edges.card < 2 ^ bound := Nat.lt_pow_succ_log_self (by decide) _
  omega

structure Ledger (E : Type*) where
  residual : Finset E
  vertexVolume : ℕ
  cutEdges : ℕ

def trace (left right : E → V) (edges : Finset E) : List (Finset V) → Ledger E
  | [] => ⟨edges, 0, 0⟩
  | ball :: more =>
    let tail := trace left right (remaining left right edges ball) more
    ⟨tail.residual, volume left right edges ball + tail.vertexVolume,
      boundary left right edges ball + tail.cutEdges⟩

theorem trace_volume_le (left right : E → V) (edges : Finset E) (balls : List (Finset V)) :
    (trace left right edges balls).vertexVolume +
      2 * (trace left right edges balls).residual.card ≤ 2 * edges.card := by
  induction balls generalizing edges with
  | nil => simp [trace]
  | cons ball more ih =>
    have one := volume_add_remaining_le left right edges ball
    have tail := ih (remaining left right edges ball)
    simp only [trace]
    omega

def WithinBoundaryBudget (left right : E → V) (edges : Finset E) : List (Finset V) → Prop
  | [] => True
  | ball :: more =>
    8 * boundary left right edges ball ≤ volume left right edges ball ∧
      WithinBoundaryBudget left right (remaining left right edges ball) more

theorem trace_cut_le_quarter (left right : E → V) (edges : Finset E)
    (balls : List (Finset V)) (budget : WithinBoundaryBudget left right edges balls) :
    (trace left right edges balls).cutEdges ≤ edges.card / 4 := by
  have proportion : 8 * (trace left right edges balls).cutEdges ≤
      (trace left right edges balls).vertexVolume := by
    induction balls generalizing edges with
    | nil => simp [trace]
    | cons ball more ih =>
      obtain ⟨one,rest⟩ := budget
      have tail := ih (remaining left right edges ball) rest
      simp only [trace]
      omega
  have bound := trace_volume_le left right edges balls
  omega

theorem root_mem_ballAt (left right : E → V) (edges : Finset E) (root : V) (k : ℕ) :
    root ∈ ballAt left right edges root k := by
  induction k with
  | zero => simp [ballAt]
  | succ k ih =>
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ih)))

/-- Every chosen block is a residual breadth-first ball. Its own residual
edge count determines the logarithmic radius bound. -/
def IsBallTrace (left right : E → V) (edges : Finset E) : List (Finset V) → Prop
  | [] => edges = ∅
  | ball :: more =>
    (∃ (root : V) (k : ℕ), k ≤ 6 * (Nat.log 2 (2 * edges.card) + 1) ∧
      ball = ballAt left right edges root k) ∧
        IsBallTrace left right (remaining left right edges ball) more

/-- Delete residual balls until no edge remains. The construction provides
the boundary and radius certificates for every step. -/
theorem exists_ball_trace (left right : E → V) (edges : Finset E) :
    ∃ balls, IsBallTrace left right edges balls ∧ WithinBoundaryBudget left right edges balls := by
  classical
  induction hcard : edges.card using Nat.strong_induction_on generalizing edges with
  | ind n ih =>
    by_cases empty : edges = ∅
    · exact ⟨[], empty, trivial⟩
    have nonempty : edges.Nonempty := Finset.ne_empty_iff_nonempty.mp empty
    obtain ⟨e, he⟩ := nonempty
    let root := left e
    have positive (ball : Finset V) (hroot : root ∈ ball) :
        0 < volume left right edges ball := by
      have h := Finset.single_le_sum
        (s := edges) (f := fun f => (if left f ∈ ball then 1 else 0) +
          (if right f ∈ ball then 1 else 0 : ℕ)) (fun _ _ => Nat.zero_le _) he
      change (if root ∈ ball then 1 else 0) + _ ≤ volume left right edges ball at h
      rw [ite_eq_left hroot] at h
      omega
    obtain ⟨k, hk, hcut⟩ :=
      exists_small_boundary_ball left right edges root (positive {root} (by simp))
    let ball := ballAt left right edges root k
    let residual := remaining left right edges ball
    have shrink : residual.card < n := by
      have h := volume_add_remaining_le left right edges ball
      have hp := positive ball (root_mem_ballAt left right edges root k)
      change volume left right edges ball + 2 * residual.card ≤ 2 * edges.card at h
      omega
    obtain ⟨more, certificates, budgets⟩ := ih residual.card shrink residual rfl
    exact ⟨ball :: more, ⟨⟨root, k, hk, rfl⟩, certificates⟩, ⟨hcut, budgets⟩⟩

def internal (left right : E → V) (edges : Finset E) (ball : Finset V) : Finset E :=
  edges.filter fun e => left e ∈ ball ∧ right e ∈ ball

theorem edge_split_count (left right : E → V) (edges : Finset E) (ball : Finset V) :
    (internal left right edges ball).card + boundary left right edges ball +
      (remaining left right edges ball).card = edges.card := by
  simp only [internal, boundary, remaining, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _e ∈ edges, 1 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases hl : left e ∈ ball <;> by_cases hr : right e ∈ ball <;> simp [hl, hr]
    _ = _ := by simp

def kept [DecidableEq E] (left right : E → V) (edges : Finset E) : List (Finset V) → Finset E
  | [] => ∅
  | ball :: more =>
    internal left right edges ball ∪ kept left right (remaining left right edges ball) more

theorem kept_subset [DecidableEq E] (left right : E → V) (edges : Finset E)
    (balls : List (Finset V)) : kept left right edges balls ⊆ edges := by
  induction balls generalizing edges with
  | nil => exact Finset.empty_subset _
  | cons ball more ih =>
    exact Finset.union_subset (Finset.filter_subset _ _)
      ((ih _).trans (Finset.filter_subset _ _))

theorem kept_count [DecidableEq E] (left right : E → V) (edges : Finset E)
    (balls : List (Finset V)) :
    (kept left right edges balls).card + (trace left right edges balls).cutEdges +
      (trace left right edges balls).residual.card = edges.card := by
  induction balls generalizing edges with
  | nil => simp [kept, trace]
  | cons ball more ih =>
    let tailEdges := remaining left right edges ball
    have disjoint : Disjoint (internal left right edges ball) (kept left right tailEdges more) := by
      apply Finset.disjoint_left.mpr
      intro e a b
      exact (Finset.mem_filter.mp (kept_subset left right tailEdges more b)).2.1
        (Finset.mem_filter.mp a).2.1
    have one := edge_split_count left right edges ball
    have tail := ih tailEdges
    change (internal left right edges ball).card + _ + tailEdges.card = _ at one
    change (internal left right edges ball ∪ kept left right tailEdges more).card +
      (boundary left right edges ball + (trace left right tailEdges more).cutEdges) +
      (trace left right tailEdges more).residual.card = edges.card
    rw [Finset.card_union_of_disjoint disjoint]
    omega

theorem trace_residual_eq_empty (left right : E → V) (edges : Finset E)
    (balls : List (Finset V)) (certificate : IsBallTrace left right edges balls) :
    (trace left right edges balls).residual = ∅ := by
  induction balls generalizing edges with
  | nil => exact certificate
  | cons ball more ih => exact ih _ certificate.2

/-- The logarithmic-radius deletion leaves at least three quarters of
the edge IDs internal to their respective balls. -/
theorem exists_ball_trace_keeps_three_quarters [DecidableEq E]
    (left right : E → V) (edges : Finset E) :
    ∃ balls, IsBallTrace left right edges balls ∧
      WithinBoundaryBudget left right edges balls ∧
      3 * edges.card ≤ 4 * (kept left right edges balls).card := by
  obtain ⟨balls, valid, budget⟩ := exists_ball_trace left right edges
  have total := kept_count left right edges balls
  rw [trace_residual_eq_empty left right edges balls valid, Finset.card_empty] at total
  have cut := trace_cut_le_quarter left right edges balls budget
  exact ⟨balls, valid, budget, by omega⟩

end SqDH.GraphDeletion

#print axioms SqDH.GraphDeletion.trace_volume_le
#print axioms SqDH.GraphDeletion.trace_cut_le_quarter
#print axioms SqDH.GraphDeletion.exists_small_boundary_ball
#print axioms SqDH.GraphDeletion.exists_ball_trace
#print axioms SqDH.GraphDeletion.exists_ball_trace_keeps_three_quarters
