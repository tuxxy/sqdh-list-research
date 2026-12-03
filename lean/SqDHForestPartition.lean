import SqDHBallForest

/-!
Combine the predecessor forests of the residual balls. The budget counts
each original vertex at most once, because no residual edge has an endpoint
in a ball already deleted.
-/

open scoped BigOperators

namespace SqDH.ForestPartition

open SqDH.GraphDeletion SqDH.BallPaths SqDH.BallForest

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

def Covers (left right : E → V) (vertices : Finset V) (edges : Finset E) : Prop :=
  ∀ e ∈ edges, left e ∈ vertices ∧ right e ∈ vertices

theorem forest_internal (left right : E → V) (edges : Finset E) (root : V) (k : ℕ) :
    forest left right edges root k ⊆ internal left right edges (ballAt left right edges root k) := by
  classical
  intro e he
  obtain ⟨x, _, he⟩ := Finset.mem_biUnion.mp he
  by_cases hx : x.val = root
  · simp [hx] at he
  · have eq : e = parentEdge left right edges root k x hx := by simpa [hx] using he
    rw [eq]
    obtain ⟨edgeMem, adjacent, _⟩ := parent_spec left right edges root k x hx
    refine Finset.mem_filter.mpr ⟨edgeMem, ?_⟩
    rcases adjacent with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · exact ⟨hl ▸ (parent left right edges root k x hx).property, hr ▸ x.property⟩
    · exact ⟨hl ▸ x.property, hr ▸ (parent left right edges root k x hx).property⟩

/-- Every predecessor edge is charged to its child vertex, which is an
endpoint of a residual edge. An isolated root contributes zero. -/
theorem forest_card_le_covered (left right : E → V) (edges : Finset E) (root : V) (k : ℕ)
    (vertices : Finset V) (cover : Covers left right vertices edges) :
    (forest left right edges root k).card ≤ ((ballAt left right edges root k) ∩ vertices).card := by
  classical
  let ball := ballAt left right edges root k
  let charged : Finset ↑ball := ball.attach.filter fun x => x.val ∈ vertices
  have count : charged.card = (ball ∩ vertices).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_inter.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ eq
      exact Subtype.ext eq
    · intro v hv
      obtain ⟨hb, hvertices⟩ := Finset.mem_inter.mp hv
      exact ⟨⟨v,hb⟩, by simp [charged, hvertices], rfl⟩
  unfold forest
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ x ∈ ball.attach, (if x.val ∈ vertices then 1 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x.val = root
      · simp [hx]
      · obtain ⟨edgeMem, adjacent, _⟩ := parent_spec left right edges root k x hx
        have covered := cover (parentEdge left right edges root k x hx) edgeMem
        have seen : x.val ∈ vertices := by
          rcases adjacent with ⟨_, eq⟩ | ⟨_, eq⟩
          · exact eq ▸ covered.2
          · exact eq ▸ covered.1
        simp [hx, seen]
    _ = _ := by
      rw [← count]
      change _ = (ball.attach.filter fun x => x.val ∈ vertices).card
      rw [Finset.card_filter]

omit [DecidableEq V] [DecidableEq E] in
theorem walk_subset {left right : E → V} {s t : Finset E} (subset : s ⊆ t)
    {x y : V} {p : List E} (walk : Walk left right s x y p) : Walk left right t x y p := by
  induction walk with
  | nil => exact .nil
  | step _ e he adjacent ih => exact .step ih e (subset he) adjacent

def walkBound (N : ℕ) : ℕ := 12 * (Nat.log 2 (2 * N) + 1)

theorem walkBound_mono : Monotone walkBound := by
  intro a b hab
  have h := Nat.log_mono_right (b := 2) (Nat.mul_le_mul_left 2 hab)
  unfold walkBound
  omega

theorem exists_trace_forest (left right : E → V) (edges : Finset E)
    (vertices : Finset V) (cover : Covers left right vertices edges)
    (balls : List (Finset V)) (valid : IsBallTrace left right edges balls) :
    ∃ F : Finset E, F ⊆ kept left right edges balls ∧ F.card ≤ vertices.card ∧
      ∀ e ∈ kept left right edges balls, ∃ p,
        Walk left right F (left e) (right e) p ∧ p.length ≤ walkBound edges.card := by
  classical
  induction balls generalizing edges vertices with
  | nil => exact ⟨∅, Finset.empty_subset _, by simp, by simp [kept]⟩
  | cons ball more ih =>
    obtain ⟨⟨root,k, hk, rfl⟩, tailValid⟩ := valid
    let ball := ballAt left right edges root k
    let residual := remaining left right edges ball
    let tailVertices := vertices \ ball
    have tailCover : Covers left right tailVertices residual := by
      intro e he
      obtain ⟨orig, hl, hr⟩ := Finset.mem_filter.mp he
      exact ⟨Finset.mem_sdiff.mpr ⟨(cover e orig).1, hl⟩,
        Finset.mem_sdiff.mpr ⟨(cover e orig).2, hr⟩⟩
    obtain ⟨tailF, tailSub, tailCount, tailWalk⟩ :=
      ih residual tailVertices tailCover tailValid
    let firstF := forest left right edges root k
    refine ⟨firstF ∪ tailF, ?_, ?_, ?_⟩
    · exact Finset.union_subset_union (forest_internal left right edges root k) tailSub
    · calc
        _ ≤ firstF.card + tailF.card := Finset.card_union_le _ _
        _ ≤ (ball ∩ vertices).card + tailVertices.card :=
          Nat.add_le_add (forest_card_le_covered left right edges root k vertices cover) tailCount
        _ = _ := by
          change (ball ∩ vertices).card + (vertices \ ball).card = vertices.card
          rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
    · intro e he
      rcases Finset.mem_union.mp he with first | tail
      · obtain ⟨_, hl, hr⟩ := Finset.mem_filter.mp first
        obtain ⟨p, walk, len⟩ := forest_path_between left right edges root k ⟨left e, hl⟩ ⟨right e, hr⟩
        have bound : 2 * k ≤ walkBound edges.card := by unfold walkBound; omega
        exact ⟨p, walk_subset Finset.subset_union_left walk, len.trans bound⟩
      · obtain ⟨p, walk, len⟩ := tailWalk e tail
        have bound := walkBound_mono (Finset.card_le_card (Finset.filter_subset _ _)
          : residual.card ≤ edges.card)
        exact ⟨p, walk_subset Finset.subset_union_right walk, len.trans bound⟩

/-- Under the observed vertex budget, any requested number up to half
the observed edge count has disjoint pivot and forest sets and bounded
forest walks for all pivots. -/
theorem exists_short_pivots (left right : E → V) (edges : Finset E) (vertices : Finset V)
    (cover : Covers left right vertices edges) (vertexBudget : vertices.card ≤ edges.card / 4)
    (n : ℕ) (rows : n ≤ edges.card / 2) :
    ∃ (P F : Finset E), P.card = n ∧ Disjoint P F ∧ P ⊆ edges ∧ F ⊆ edges ∧
      ∀ e ∈ P, ∃ p, Walk left right F (left e) (right e) p ∧ p.length ≤ walkBound edges.card := by
  obtain ⟨balls, valid, _, keptCount⟩ := exists_ball_trace_keeps_three_quarters left right edges
  obtain ⟨F, sub, budget, walk⟩ := exists_trace_forest left right edges vertices cover balls valid
  let keep := kept left right edges balls
  have enough : n ≤ (keep \ F).card := by
    rw [Finset.card_sdiff_of_subset sub]
    change n ≤ keep.card - F.card
    change 3 * edges.card ≤ 4 * keep.card at keptCount
    omega
  obtain ⟨P, hp, hn⟩ := Finset.exists_subset_card_eq enough
  have pKeep : P ⊆ keep := hp.trans Finset.sdiff_subset
  have hdis : Disjoint P F :=
    Finset.disjoint_left.mpr fun e hP hF => (Finset.mem_sdiff.mp (hp hP)).2 hF
  exact ⟨P, F, hn, hdis, pKeep.trans (kept_subset left right edges balls),
    sub.trans (kept_subset left right edges balls), fun e he => walk e (pKeep he)⟩

end SqDH.ForestPartition

#print axioms SqDH.ForestPartition.forest_card_le_covered
#print axioms SqDH.ForestPartition.exists_trace_forest
#print axioms SqDH.ForestPartition.exists_short_pivots
