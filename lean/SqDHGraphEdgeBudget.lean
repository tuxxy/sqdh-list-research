import Mathlib

/-!
Finite edge-ID accounting for the graph reduction. Parallel occurrences
remain distinct elements of `E`. This file verifies the count after the
graph partition and forest have been supplied; it does not construct the
bounded-radius partition or prove its runtime.
-/

namespace SqDH.GraphEdgeBudget

/-- If at most a quarter of observed edges cross deleted ball boundaries
and at most a quarter belong to the retained forest, at least half the
observed edge IDs are retained non-tree pivots. -/
theorem half_edges_are_pivots
    {E : Type*} [DecidableEq E]
    (observed kept cut forest : Finset E)
    (partition : observed = kept ∪ cut)
    (disjoint : Disjoint kept cut)
    (forest_kept : forest ⊆ kept)
    (cut_budget : cut.card ≤ observed.card / 4)
    (forest_budget : forest.card ≤ observed.card / 4) :
    observed.card / 2 ≤ (kept \ forest).card := by
  have hpart : observed.card = kept.card + cut.card := by
    rw [partition, Finset.card_union_of_disjoint disjoint]
  have hpivot : (kept \ forest).card = kept.card - forest.card := by
    exact Finset.card_sdiff_of_subset forest_kept
  omega

/-- Selecting any number of pivots up to half the observed edge count is
possible from the retained non-tree edges. -/
theorem exists_pivot_subset
    {E : Type*} [DecidableEq E]
    (observed kept cut forest : Finset E) (n : ℕ)
    (partition : observed = kept ∪ cut)
    (disjoint : Disjoint kept cut)
    (forest_kept : forest ⊆ kept)
    (cut_budget : cut.card ≤ observed.card / 4)
    (forest_budget : forest.card ≤ observed.card / 4)
    (hn : n ≤ observed.card / 2) :
    ∃ pivots : Finset E, pivots ⊆ kept \ forest ∧ pivots.card = n := by
  have hcard : n ≤ (kept \ forest).card :=
    hn.trans (half_edges_are_pivots observed kept cut forest
      partition disjoint forest_kept cut_budget forest_budget)
  exact Finset.exists_subset_card_eq hcard

end SqDH.GraphEdgeBudget

#print axioms SqDH.GraphEdgeBudget.half_edges_are_pivots
#print axioms SqDH.GraphEdgeBudget.exists_pivot_subset
