import SqDHGraphDeletion

/-!
Extract walks from the same residual balls used in the deletion proof.
The walk records edge IDs and admits parallel edges. A shared predecessor
forest is an additional structure.
-/

namespace SqDH.BallPaths

open SqDH.GraphDeletion

variable {V E : Type*}

def Joins (left right : E → V) (e : E) (x y : V) : Prop :=
  (left e = x ∧ right e = y) ∨ (right e = x ∧ left e = y)

theorem Joins.symm {left right : E → V} {e : E} {x y : V}
    (h : Joins left right e x y) : Joins left right e y x := by
  rcases h with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact Or.inr ⟨hr, hl⟩
  · exact Or.inl ⟨hl, hr⟩

inductive Walk (left right : E → V) (edges : Finset E) (root : V) : V → List E → Prop
  | nil : Walk left right edges root root []
  | step {x y : V} {path : List E} (prev : Walk left right edges root x path)
      (e : E) (he : e ∈ edges) (joins : Joins left right e x y) :
      Walk left right edges root y (path ++ [e])

theorem new_vertex_neighbor [DecidableEq V] (left right : E → V) (edges : Finset E) (ball : Finset V)
    {x : V} (next : x ∈ expand left right edges ball) (fresh : x ∉ ball) :
    ∃ e ∈ edges, ∃ y ∈ ball, Joins left right e y x := by
  rcases Finset.mem_union.mp next with la | ra
  · rcases Finset.mem_union.mp la with old | fromLeft
    · exact (fresh old).elim
    · obtain ⟨e, he, hx⟩ := Finset.mem_image.mp fromLeft
      obtain ⟨residual, hy⟩ := Finset.mem_filter.mp he
      exact ⟨e, residual, left e, hy, Or.inl ⟨rfl, hx⟩⟩
  · obtain ⟨e, he, hx⟩ := Finset.mem_image.mp ra
    obtain ⟨residual, hy⟩ := Finset.mem_filter.mp he
    exact ⟨e, residual, right e, hy, Or.inr ⟨rfl, hx⟩⟩

theorem walk_from_root [DecidableEq V] (left right : E → V) (edges : Finset E) (root : V)
    (k : ℕ) {x : V} (hx : x ∈ ballAt left right edges root k) :
    ∃ path : List E, Walk left right edges root x path ∧ path.length ≤ k := by
  induction k generalizing x with
  | zero =>
    have eq : x = root := by simpa [ballAt] using hx
    subst x
    exact ⟨[], .nil, by simp⟩
  | succ k ih =>
    by_cases old : x ∈ ballAt left right edges root k
    · obtain ⟨p, walk, len⟩ := ih old
      exact ⟨p, walk, len.trans (Nat.le_succ _)⟩
    · obtain ⟨e, he, y, hy, joins⟩ :=
        new_vertex_neighbor left right edges (ballAt left right edges root k) hx old
      obtain ⟨p, walk, len⟩ := ih hy
      exact ⟨p ++ [e], .step walk e he joins, by simpa using Nat.succ_le_succ len⟩

theorem Walk.append {left right : E → V} {edges : Finset E} {root x y : V}
    {p q : List E} (first : Walk left right edges root x p)
    (second : Walk left right edges x y q) : Walk left right edges root y (p ++ q) := by
  induction second with
  | nil => simpa using first
  | step _ e he joins ih =>
    rw [← List.append_assoc]
    exact .step ih e he joins

theorem Walk.reverse {left right : E → V} {edges : Finset E} {root x : V}
    {p : List E} (walk : Walk left right edges root x p) :
    Walk left right edges x root p.reverse := by
  induction walk with
  | nil => exact .nil
  | step _ e he joins ih =>
    rw [List.reverse_append, List.reverse_singleton]
    exact Walk.append (.step .nil e he joins.symm) ih

theorem walk_between_of_mem_ball [DecidableEq V] (left right : E → V) (edges : Finset E) (root : V)
    (k : ℕ) {x y : V} (hx : x ∈ ballAt left right edges root k)
    (hy : y ∈ ballAt left right edges root k) :
    ∃ path : List E, Walk left right edges x y path ∧ path.length ≤ 2 * k := by
  obtain ⟨p, px, plen⟩ := walk_from_root left right edges root k hx
  obtain ⟨q, py, qlen⟩ := walk_from_root left right edges root k hy
  refine ⟨p.reverse ++ q, px.reverse.append py, ?_⟩
  simp only [List.length_append, List.length_reverse]
  omega

end SqDH.BallPaths

#print axioms SqDH.BallPaths.walk_from_root
#print axioms SqDH.BallPaths.walk_between_of_mem_ball
