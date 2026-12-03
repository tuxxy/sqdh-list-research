import SqDHBallPaths

/-!
Use the first radius at which a vertex appears to pick a predecessor
edge. Every vertex can reach the root using the selected edge IDs, and
the number of selected IDs is bounded by the number of vertices.
-/

namespace SqDH.BallForest

open SqDH.GraphDeletion SqDH.BallPaths

variable {V E : Type*} [DecidableEq V]
variable (left right : E → V) (edges : Finset E) (root : V) (k : ℕ)

abbrev Node := {x : V // x ∈ ballAt left right edges root k}

theorem ballAt_mono : Monotone (ballAt left right edges root) :=
  monotone_nat_of_le_succ (fun _ _ h => Finset.mem_union.mpr
    (Or.inl (Finset.mem_union.mpr (Or.inl h))))

noncomputable def depth (x : Node left right edges root k) : ℕ :=
  Nat.find (show ∃ r, x.val ∈ ballAt left right edges root r from ⟨k, x.property⟩)

theorem depth_le (x : Node left right edges root k) :
    depth left right edges root k x ≤ k :=
  Nat.find_min' _ x.property

theorem depth_mem (x : Node left right edges root k) :
    x.val ∈ ballAt left right edges root (depth left right edges root k x) := by
  unfold depth
  exact Nat.find_spec (show ∃ r, x.val ∈ ballAt left right edges root r from ⟨k, x.property⟩)

theorem exists_predecessor (x : Node left right edges root k) (hx : x.val ≠ root) :
    ∃ (e : E) (y : Node left right edges root k), e ∈ edges ∧
      Joins left right e y.val x.val ∧
      depth left right edges root k y < depth left right edges root k x := by
  have seen := depth_mem left right edges root k x
  have leK := depth_le left right edges root k x
  cases d : depth left right edges root k x with
  | zero =>
    exact (hx (by simpa [d, ballAt] using seen)).elim
  | succ r =>
    have old : x.val ∉ ballAt left right edges root r := by
      intro old
      have h := Nat.find_min' (show ∃ s, x.val ∈ ballAt left right edges root s
        from ⟨k, x.property⟩) old
      change depth left right edges root k x ≤ r at h
      omega
    rw [d] at seen leK
    obtain ⟨e, he, y, hy, joined⟩ :=
      new_vertex_neighbor left right edges (ballAt left right edges root r) seen old
    let node : Node left right edges root k :=
      ⟨y, ballAt_mono left right edges root (by omega : r ≤ k) hy⟩
    have earlier : depth left right edges root k node ≤ r := Nat.find_min' _ hy
    exact ⟨e, node, he, joined, earlier.trans_lt (Nat.lt_succ_self _)⟩

noncomputable def parentEdge (x : Node left right edges root k) (hx : x.val ≠ root) : E :=
  Classical.choose (exists_predecessor left right edges root k x hx)

noncomputable def parent (x : Node left right edges root k) (hx : x.val ≠ root) :
    Node left right edges root k :=
  Classical.choose (Classical.choose_spec (exists_predecessor left right edges root k x hx))

theorem parent_spec (x : Node left right edges root k) (hx : x.val ≠ root) :
    parentEdge left right edges root k x hx ∈ edges ∧
      Joins left right (parentEdge left right edges root k x hx)
        (parent left right edges root k x hx).val x.val ∧
      depth left right edges root k (parent left right edges root k x hx) <
        depth left right edges root k x :=
  Classical.choose_spec (Classical.choose_spec (exists_predecessor left right edges root k x hx))

variable [DecidableEq E]

noncomputable def forest : Finset E := by
  classical
  exact (ballAt left right edges root k).attach.biUnion fun x =>
    if h : x.val = root then ∅ else {parentEdge left right edges root k x h}

theorem forest_card_le :
    (forest left right edges root k).card ≤ (ballAt left right edges root k).card := by
  classical
  unfold forest
  refine (Finset.card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _x ∈ (ballAt left right edges root k).attach, (1 : ℕ) := by
      refine Finset.sum_le_sum ?_
      intro x _
      split <;> simp
    _ = _ := by simp

theorem forest_subset : forest left right edges root k ⊆ edges := by
  classical
  intro e he
  obtain ⟨x, _, he⟩ := Finset.mem_biUnion.mp he
  by_cases hx : x.val = root
  · simp [hx] at he
  · have eq : e = parentEdge left right edges root k x hx := by simpa [hx] using he
    exact eq ▸ (parent_spec left right edges root k x hx).1

theorem walk_in_forest (x : Node left right edges root k) :
    ∃ path : List E, Walk left right (forest left right edges root k) root x.val path ∧
      path.length ≤ depth left right edges root k x := by
  classical
  induction hd : depth left right edges root k x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    by_cases hx : x.val = root
    · rw [hx]
      exact ⟨[], .nil, by simp⟩
    · let y := parent left right edges root k x hx
      let e := parentEdge left right edges root k x hx
      have ⟨_, adjacent, earlier⟩ := parent_spec left right edges root k x hx
      change depth left right edges root k y < depth left right edges root k x at earlier
      have he : e ∈ forest left right edges root k := by
        apply Finset.mem_biUnion.mpr
        exact ⟨x, Finset.mem_attach _ _, by simp [hx, e]⟩
      obtain ⟨path, walk, len⟩ := ih (depth left right edges root k y)
        (by simpa only [hd] using earlier) y rfl
      refine ⟨path ++ [e], .step walk e he adjacent, ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega

theorem forest_path_between (x y : Node left right edges root k) :
    ∃ path : List E, Walk left right (forest left right edges root k) x.val y.val path ∧
      path.length ≤ 2 * k := by
  obtain ⟨p, px, plen⟩ := walk_in_forest left right edges root k x
  obtain ⟨q, py, qlen⟩ := walk_in_forest left right edges root k y
  refine ⟨p.reverse ++ q, px.reverse.append py, ?_⟩
  simp only [List.length_append, List.length_reverse]
  have hx := depth_le left right edges root k x
  have hy := depth_le left right edges root k y
  omega

end SqDH.BallForest

#print axioms SqDH.BallForest.forest_card_le
#print axioms SqDH.BallForest.forest_subset
#print axioms SqDH.BallForest.forest_path_between
