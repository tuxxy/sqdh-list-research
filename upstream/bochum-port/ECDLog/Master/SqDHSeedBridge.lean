import ECDLog.Master.SparseHashMoments
import ECDLog.EC.SingletonReadout
import SqDHSeedInterfaces

/-!
Use the actual affine seeds and numbered point words as the experiment
in the finite SqDH good-seed theorem.
-/

open scoped BigOperators

namespace ECDLog.Master.SqDHSeedBridge

open SparseHashMoments

variable {G : Type*} [Fintype G] {m h ℓ : ℕ} [Fact h.Prime]

def selectingSeeds (rep : G → Fin ℓ → Bool) (τ : Fin m → ℕ) (i : Fin m) (x : G) :
    Finset (AffineSeed h) :=
  Finset.univ.filter fun σ => hash σ (ofBits (rep x) : ZMod h) < τ i

noncomputable def slotMean (τ : Fin m → ℕ) (i : Fin m) : ℝ :=
  (Fintype.card G : ℝ) * ((τ i : ℝ) / h)

theorem slot_size_eq (rep : G → Fin ℓ → Bool) (τ : Fin m → ℕ) (ω : Seed m h) (i : Fin m) :
    SqDH.SeedComposition.slotSize (selectingSeeds rep τ) ω i =
      ((factorBase rep (ω i) (τ i)).ncard : ℝ) := by
  classical
  apply SqDH.SeedInterfaces.slot_size_eq_ncard
  intro x
  simp [selectingSeeds, factorBase, Finset.mem_filter]

theorem selectingSeeds_marginal (rep : G → Fin ℓ → Bool) (τ : Fin m → ℕ)
    (hτ : ∀ i, τ i ≤ h) (i : Fin m) (x : G) :
    ((selectingSeeds (h := h) rep τ i x).card : ℝ) / Fintype.card (AffineSeed h) =
      slotMean (G := G) (h := h) τ i / Fintype.card G := by
  have seedPos : (0 : ℝ) < Fintype.card (AffineSeed h) := by
    exact_mod_cast Fintype.card_pos (α := AffineSeed h)
  have pointPos : (0 : ℝ) < Fintype.card G := by
    let : Nonempty G := ⟨x⟩
    exact_mod_cast Fintype.card_pos (α := G)
  have single := affine_single_moment (ofBits (rep x) : ZMod h) (hτ i)
  rw [sum_hit] at single
  change ((selectingSeeds (h := h) rep τ i x).card : ℝ) = _ at single
  rw [single, slotMean]
  field_simp

theorem selectingSeeds_joint (rep : G → Fin ℓ → Bool) (injective : Function.Injective rep)
    (modulus : 2 ^ ℓ ≤ h) (τ : Fin m → ℕ) (hτ : ∀ i, τ i ≤ h)
    (i : Fin m) (x y : G) (distinct : x ≠ y) :
    (((selectingSeeds (h := h) rep τ i x ∩ selectingSeeds (h := h) rep τ i y).card : ℝ) /
      Fintype.card (AffineSeed h)) ≤
      (slotMean (G := G) (h := h) τ i / Fintype.card G) ^ 2 := by
  have seedPos : (0 : ℝ) < Fintype.card (AffineSeed h) := by
    exact_mod_cast Fintype.card_pos (α := AffineSeed h)
  have pointPos : (0 : ℝ) < Fintype.card G := by
    let : Nonempty G := ⟨x⟩
    exact_mod_cast Fintype.card_pos (α := G)
  have pair : (∑ σ : AffineSeed h, hit (hash σ (ofBits (rep x) : ZMod h) < τ i ∧
      hash σ (ofBits (rep y) : ZMod h) < τ i)) ≤
      (Fintype.card (AffineSeed h) : ℝ) * ((τ i : ℝ) / h) ^ 2 :=
    affine_pair_moment
      (fun he => distinct (residueWord_injective rep injective modulus he)) (hτ i)
  rw [sum_hit] at pair
  have eq : selectingSeeds (h := h) rep τ i x ∩ selectingSeeds (h := h) rep τ i y =
      Finset.univ.filter (fun σ : AffineSeed h =>
        hash σ (ofBits (rep x) : ZMod h) < τ i ∧ hash σ (ofBits (rep y) : ZMod h) < τ i) := by
    ext σ
    simp [selectingSeeds]
  have ratio : slotMean (G := G) (h := h) τ i / Fintype.card G = (τ i : ℝ) / h := by
    unfold slotMean
    field_simp
  rw [eq, ratio]
  exact (div_le_iff₀ seedPos).mpr (by simpa only [mul_comm] using pair)

/-- At least three quarters of uniform affine product seeds obey both
finite concentration bounds, with the actual variance and pair moments. -/
theorem good_affine_seed_count [AddCommGroup G]
    (hm : 0 < m) (rep : G → Fin ℓ → Bool) (injective : Function.Injective rep)
    (modulus : 2 ^ ℓ ≤ h) (τ : Fin m → ℕ) (hτ : ∀ i, τ i ≤ h)
    {Lmin : ℝ} (hLmin : 0 < Lmin) (large : 32 * (m : ℝ) ^ 3 ≤ Lmin)
    (lower : ∀ i, Lmin ≤ slotMean (G := G) (h := h) τ i)
    (rare : ((∏ i, slotMean (G := G) (h := h) τ i) / Fintype.card G) *
      ∏ i, (1 + 1 / slotMean (G := G) (h := h) τ i) ≤ 1 / 32) :
    3 * (Fintype.card (Seed m h) : ℝ) ≤
      4 * ((Finset.univ.filter fun ω : Seed m h =>
        (∀ i, |((factorBase rep (ω i) (τ i)).ncard : ℝ) - slotMean (G := G) (h := h) τ i| ≤
          slotMean (G := G) (h := h) τ i / (2 * (m : ℝ))) ∧
        (SqDH.SeedComposition.collisionCount (selectingSeeds rep τ) ω : ℝ) ≤
          (∏ i, slotMean (G := G) (h := h) τ i) / 4).card : ℝ) := by
  classical
  have variance (i : Fin m) :
      (∑ ω : Seed m h, (SqDH.SeedComposition.slotSize (selectingSeeds rep τ) ω i -
         slotMean (G := G) (h := h) τ i) ^ 2) ≤
        (Fintype.card (Seed m h) : ℝ) * slotMean (G := G) (h := h) τ i := by
    simp_rw [slot_size_eq]
    refine (slot_factorBase_variance rep injective modulus τ hτ i).trans ?_
    change (Fintype.card (Seed m h) : ℝ) * (slotMean (G := G) (h := h) τ i *
      (1 - (τ i : ℝ) / h)) ≤ (Fintype.card (Seed m h) : ℝ) * slotMean (G := G) (h := h) τ i
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have nonnegative : (0 : ℝ) ≤ (τ i : ℝ) / h := by positivity
    have meanNonnegative := hLmin.le.trans (lower i)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show 1 - (τ i : ℝ) / h ≤ 1 by linarith) meanNonnegative
  have good := SqDH.SeedComposition.good_seed_of_slot_bounds hm (selectingSeeds (h := h) rep τ)
    (slotMean (G := G) (h := h) τ) hLmin large lower
    (fun i x => (selectingSeeds_marginal rep τ hτ i x).le)
    (selectingSeeds_joint rep injective modulus τ hτ) variance rare
  simpa only [slot_size_eq] using good

theorem witness_count_eq [AddCommGroup G]
    (rep : G → Fin ℓ → Bool) (τ : Fin m → ℕ) (ω : Seed m h) (target : G) :
    SqDH.SeedComposition.witnessCount (selectingSeeds rep τ) ω target =
      (slotDecompSet rep ω τ target).ncard := by
  classical
  apply SqDH.SeedInterfaces.witness_count_eq_ncard
  intro x
  simp [selectingSeeds, slotDecompSet, factorBase, Finset.mem_filter, and_comm]

/-- The first coordinate of the weighted curve network is exactly the
count used to define accepted targets in the finite seed experiment. -/
theorem curve_readout_count_eq {p b : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsShortNF] [W.IsElliptic]
    [Fact (ModulusFits (2 * b + 1) h)] [Fintype (EC.Points W)]
    (hp : 3 < p) (hpb : p < 2 ^ b)
    (ω : Seed m h) (τ : Fin m → ℕ) (target : EC.Points W) :
    (EC.SlotSingletonReadout.readout W hp hpb ω τ target).fst.val =
      SqDH.SeedComposition.witnessCount (selectingSeeds (EC.BoundedDecomposition.pointWord W b) τ)
        ω target := by
  rw [EC.SlotSingletonReadout.readout_count, witness_count_eq]

end ECDLog.Master.SqDHSeedBridge

#print axioms ECDLog.Master.SqDHSeedBridge.good_affine_seed_count
#print axioms ECDLog.Master.SqDHSeedBridge.curve_readout_count_eq
