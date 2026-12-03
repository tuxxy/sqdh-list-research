# Square-Diffie–Hellman list research

This repository studies recovery of `[a²]G` from `P = [a]G` in a cyclic group of prime order `q`.

## The stated 2/5 exponent

The [asymmetric factor-base construction](notes/asymmetric-cycle-recovery.md) claims expected work `q^(2/(m+2)+o(1))` for fixed arity `m ≥ 3`, conditional on a fully charged weighted contraction cost of `q^o(1)`. At `m = 3`, this is `q^(2/5+o(1))`. The comparison with the symmetric `1/2` exponent is within the construction's stated cost model.

The construction uses two large factor bases as the vertices of a bipartite graph. Short cycles cancel their columns, leaving smaller factor-base columns for sparse recovery. The [construction note](notes/asymmetric-cycle-recovery.md) gives the sampling, cycle, recovery, success-probability, and charged-cost arguments.

Lean checks the conditional work bound for the stated trial model. Given the per-trial success and charge bounds, for every `ε > 0` the expected work is eventually at most `q^(2/5+ε)`. The work bound also covers integer hash thresholds and their effect on the attempt cap. [Work theorem](lean/SqDHTwoFifths.lean) · [Integer thresholds](lean/SqDHTwoFifthsThresholds.lean)

The actual affine hash moments instantiate the good seed bound. The first coordinate of the weighted curve readout is the same witness count used in the seed experiment. The independent target model checks the capped batch bound. [Affine seed and readout](upstream/bochum-port/ECDLog/Master/SqDHSeedBridge.lean) · [Target collection](lean/SqDHUniformTargets.lean)

Under the observed vertex budget, Lean constructs disjoint sets of pivots and forest edges. The signed walk matrix cancels both large blocks and bounds the total number of nonzero entries in the residual matrix. The indexed graph construction and its running time still require a cost proof. [Graph batch theorem](lean/SqDHGraphBatch.lean) · [Residual equations](lean/SqDHGraphResidualRows.lean)

The diagonal Gram operator preserves the column range except on at most an `r/q` fraction of its weights, where `r` is the matrix rank. A row outside the Gram row space forces a zero constant coefficient in any row annihilator. The randomized scalar recurrence recovery and full charged trial still require proofs. [Gram range](lean/SqDHGramRange.lean) · [Readout rows](lean/SqDHReadoutRows.lean) · [Trial composition](lean/SqDHTrialComposition.lean)

The [secp256k1 ledger](lean/SqDHSecp256k1Ledger.lean) checks the integers in the conservative arity-three sample budget. A finite-size runtime estimate still requires a contractor bound. See the [concrete engine audit](notes/concrete-engine-cost-audit.md).

Run `python3 check.py SqDHTwoFifthsThresholds` with the cached workspace dependencies to check the work theorem and its imports. Run `python3 check_upstream.py` after hydrating the upstream sources to check the affine seed and curve readout bridge.
