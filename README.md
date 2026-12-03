# Square-Diffie–Hellman list research

This repository studies recovery of `[a²]G` from `P = [a]G` in a cyclic group of prime order `q`.

## The stated 2/5 exponent

The [asymmetric factor-base construction](notes/asymmetric-cycle-recovery.md) claims expected work `q^(2/(m+2)+o(1))` for fixed arity `m ≥ 3`, conditional on a fully charged weighted contraction cost of `q^o(1)`. At `m = 3`, this is `q^(2/5+o(1))`. The comparison with the symmetric `1/2` exponent is within the construction's stated cost model.

The construction uses two large factor bases as the vertices of a bipartite graph. Short cycles cancel their columns, leaving smaller factor-base columns for sparse recovery. The [construction note](notes/asymmetric-cycle-recovery.md) gives the sampling, cycle, recovery, success-probability, and charged-cost arguments.

Lean checks the [conditional 2/5 work bound](lean/SqDHTwoFifths.lean) for the stated trial model. Given the per-trial success and charge bounds, it proves that for every `ε > 0`, expected work is eventually at most `q^(2/5+ε)`. The Lean theorem takes the stage bounds as hypotheses. It charges contraction attempts using the rounded cap and composes the charge with geometric restarts.

Finite checks cover [unequal slot concentration](lean/SqDHAsymmetricSeedBounds.lean), [singleton yield](lean/SqDHThreeSlotYield.lean), [batch concentration](lean/SqDHBatchConcentration.lean), [conditional success composition](lean/SqDHTrialComposition.lean), [residual label fibers](lean/SqDHAdaptiveCycleShear.lean), and [pivot counts given a graph partition](lean/SqDHGraphEdgeBudget.lean). The tuple collision expectation, graph construction, and costs of the contractor and sparse readout still need to be connected to the stage bounds in Lean.

The [secp256k1 ledger](lean/SqDHSecp256k1Ledger.lean) checks the integers in the conservative arity-three sample budget. A finite-size runtime estimate still requires a contractor bound. See the [concrete engine audit](notes/concrete-engine-cost-audit.md).

Run `python3 check.py SqDHTwoFifths` with the cached workspace dependencies to check the work theorem and its imports.
