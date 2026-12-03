# Square-Diffie–Hellman list research

This repository studies recovery of `[a²]G` from `P = [a]G` in a cyclic group of prime order `q`.

## The stated 2/5 exponent

The [asymmetric factor-base construction](notes/asymmetric-cycle-recovery.md) claims expected work `q^(2/(m+2)+o(1))` for fixed arity `m ≥ 3`, conditional on a fully charged weighted contraction cost of `q^o(1)`. At `m = 3`, this is `q^(2/5+o(1))`. The comparison with the symmetric `1/2` exponent is within the construction's stated cost model.

The construction uses two large factor bases as the vertices of a bipartite graph. Short cycles cancel their columns, leaving smaller factor-base columns for sparse recovery. The [construction note](notes/asymmetric-cycle-recovery.md) gives the sampling, cycle, recovery, success-probability, and charged-cost arguments.

Lean checks the [conditional 2/5 work bound](lean/SqDHTwoFifths.lean) for the stated trial model. Given the per-trial success and charge bounds, it proves that for every `ε > 0`, expected work is eventually at most `q^(2/5+ε)`. The Lean theorem takes the stage bounds as hypotheses. It charges contraction attempts using the rounded cap and composes the charge with geometric restarts.

Lean checks the finite collision expectation for independent slot seeds, given the single-point and pair membership bounds per slot. The seed composition combines it with the slot variance bounds. [Collision expectation](lean/SqDHCollisionLedger.lean) · [Good seed bound](lean/SqDHSeedComposition.lean)

For the graph step, Lean checks the sequence of balls with logarithmic radius, the count of edge IDs that stay inside their balls, and the short walks using one selected predecessor edge per vertex. It also checks the pivot count given the forest budget. Combining the per-ball results into a complete short cycle construction and proving its charged runtime remain open in Lean. [Ball deletion](lean/SqDHGraphDeletion.lean) · [Predecessor forest](lean/SqDHBallForest.lean) · [Pivot count](lean/SqDHGraphEdgeBudget.lean)

The finite singleton yield, batch concentration, conditional success composition, and residual label fibers are checked as separate steps. The complete trial still needs a proof connecting its sampling, sparse readout, and charged costs. [Singleton yield](lean/SqDHThreeSlotYield.lean) · [Batch concentration](lean/SqDHBatchConcentration.lean) · [Trial composition](lean/SqDHTrialComposition.lean) · [Residual label fibers](lean/SqDHAdaptiveCycleShear.lean)

The [secp256k1 ledger](lean/SqDHSecp256k1Ledger.lean) checks the integers in the conservative arity-three sample budget. A finite-size runtime estimate still requires a contractor bound. See the [concrete engine audit](notes/concrete-engine-cost-audit.md).

Run `python3 check.py SqDHTwoFifths` with the cached workspace dependencies to check the work theorem and its imports.
