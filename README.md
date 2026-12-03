# Square-Diffie–Hellman list research

This directory collects the current investigation of probabilistic lists of candidate squared points. Input: \(P=[a]G\) in an odd prime-order group of order \(q\). Output: at most \(L\) points, containing \([a^2]G\) with probability \(\varepsilon\), at generation cost \(T\).

The [asymmetric factor-base construction](notes/asymmetric-cycle-recovery.md) gives cost `q^(2/(m+2)+o(1))` for fixed arity `m ≥ 3` with a fully charged `q^o(1)` weighted contractor. Graph cycles eliminate two large slot bases before the sparse solve. At arity three, this improves the earlier symmetric exponent from `1/2` to `2/5`. Lean checks the affine hash variance, the weighted singleton readout with distinct slot thresholds, and the cycle label transformation. The joint probability and complexity arguments are written mathematics. A concrete curve-size comparison still needs an estimate for the weighted contractor.

The [symmetric sparse-factor-base balance](notes/sparse-factor-base-balance.md) uses equal means and keeps uniquely decomposable targets, with fixed-arity cost `q^(2/(m+1)+o(1))` under the same contractor assumption. Tuple counts, finite seed concentration from explicit moment bounds and weighted singleton readout pass Lean.

**BN254-specific finding:** the [separate parameter audit](notes/bn254-optimization-audit.md) prioritizes pairing transfer to the finite-field DLP, followed by verified scalar recovery and `[a]P`. This uses a fixed public point in the other pairing group. It needs no SqDH oracle. The audit separates Ethereum's exact seed from other BN254 curves, established NFS cost models from a very recent conditional instruction model, and full single-input cost from reused preprocessing. The abstract injective-map reduction and checked singleton wrapper are Lean-checked; the actual BN254 pairing and NFS runtime are not instantiated in that proof. It establishes no practical attack or optimality result.

The earlier fixed-arity construction attains q^(2/m+o(1)), matching the exponent already stated upstream. At m=7 it improves our earlier dense reconstruction from 3/7 to 2/7. Its cost accounting retains all single-input work, including a potentially enormous fixed program/table construction cost S_m. The supporting rank counts, finite drift, inverse readout, and output-certificate identities are Lean-checked; the full coverage/runtime theorem remains external or written.

**Concrete-cost finding:** the certified final decomposition machine routes 256-bit queries through a huge precomputed decision tree. Its construction is hidden in the fixed asymptotic constants. See the [source-level engine audit](notes/concrete-engine-cost-audit.md); the literal machine does not give a usable full-setup 256-bit speedup. Separately, the inverse readout now has a [finite Boolean certificate checker](notes/finite-moment-certificates.md). For a nonsingular f-dimensional operator and certificate degree at most f, soundness and existence are proved using at most 2f moments. The checker verifies the recurrence equations; nonsingularity is a theorem hypothesis, not a property certified by that checker.

**Attribution:** Kaarelson's [pinned upstream README](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/README.md) already states p^(2/m+o(1)) for the complete discrete-log algorithm. Our 3/m-to-2/m comparison concerns our earlier dense reconstruction, not a new best exponent. The local finite certificates and checked recovery identities are separate additions.

Start with [sparse single-target recovery](notes/sparse-single-target-recovery.md), then [the underlying square-root barrier audit](notes/sqrt-barrier-audit.md). The separate [direct reconstruction](notes/direct-square-reconstruction.md) and [preprocessing cases](notes/preprocessing-cases.md) explore other approaches.

The newer [OpenAI releases literature review](notes/math-drops-literature-review.md)
and [Bochum algorithm audit](notes/bochum-subexponential-audit.md) identify
additional subexponential routes and their exact formalization boundaries.
The [target-labelled dependency construction](notes/target-labelled-dependency.md)
uses f+1 accepted rows and one nonzero dependency, avoiding the full-rank
requirement. Its point extraction and exact dot-product fiber count are
Lean-checked. The new [singular scalar-moment readout](notes/singular-moment-recovery.md)
recovers the required ratio without constructing that dependency, using
O(n nnz(C)+n²) field operations for n=f+1 rows. Its algebraic readout and
final candidate checker are Lean-checked; the projection probability,
recurrence-discovery algorithm and runtime composition remain external
or written arguments.

The new [bounded-fiber extraction](notes/bounded-fiber-extraction.md)
uses one weighted contraction on the existing decomposition network to
count and recover one or two witnesses. It introduces no extra wires.
The independent-slot factor-base count bounds preserve constant coverage
after rejecting larger fibers. Its modular decoder, quadratic readout and
finite coverage inequalities are Lean-checked. The stronger parsimonious
network composition and its Boolean count identity now also pass Lean
in a [25-module source slice](upstream/README.md) using the actual curve
encoding. The same slice now proves the weighted local-entry transformation
and exact decoding for singleton fibers. Its second-moment extension for
two witnesses and the full sampling/runtime composition remain written
mathematics. Weighted precision and entry costs still need comparison
against the original contractor before claiming a total-time speedup.

A separate [weighted isolation construction](notes/weighted-isolation-extraction.md)
reduces witness extraction to one count and at most 16/3 weighted
contractions in expectation. Its singleton-moment bound and square-zero
weight identities are Lean-checked. The extra hash-network cost may
outweigh the saved calls. It applies without the structured small-fiber
promise used by the one-call variant.

An [ordinary shifted-block construction](notes/orbit-block-squaring.md)
now has an exact checked success count on curves with order-three symmetry;
its cost remains square-root scale. The [dictionary replacement analysis](notes/dictionary-replacement-frontier.md)
explains why straightforward table search does not preserve the faster
decomposition exponent.

## Contents

- **commitments/** contains the supplied Pedersen commitment link, message and opening.
- **notes/asymmetric-cycle-recovery.md** contains the graph elimination proof, independent residual labels, and the fully charged fixed-arity cost balance.
- **lean/SqDHCycleLabelTransfer.lean** proves the exact residual label fiber counts and verifies the linear equations after a cycle combination.
- **lean/SqDHAsymmetricCost.lean** verifies the minimum real exponent in the stated collection, graph and sparse-solve cost model.
- **lean/SqDHSecp256k1Ledger.lean** certifies the integers for an explicit arity-three secp256k1 budget.
- **lean/SqDHBN254Parameters.lean** certifies the published integer parameter identities and proves exact multiplicative order 12 for `p` modulo `r`.
- **notes/bn254-optimization-audit.md**: exact Ethereum parameters, pairing transfer, tower NFS, descent, Frobenius orbits and separate setup/online cost cases.
- **lean/SqDHPairingTransfer.lean**: injective-map transport of verified target logarithms and a sound empty-or-singleton squared-point wrapper.
- **lean/SqDHSparseTuplePairs.lean**: explicit free-coordinate injection and equal-sum tuple-pair bounds for every specified difference set.
- **lean/SqDHSparseSeedBounds.lean**: finite concentration from explicit hash/collision moments, at least three quarters good seeds, balanced product/sum bounds, and singleton yield.
- **notes/broad-algorithm-literature-review.md**: multi-instance SqDH bounds, structured generic groups, preprocessing, separator solvers and differentiation-based extraction.
- **notes/algebraic-complexity-literature-review.md**: global-map rigidity, recurrence obstructions, algebraic solvers and the coefficient-test evaluator gap.
- **notes/sparse-factor-base-balance.md**: rare unique targets, unchanged-wire singleton readout and the fixed-arity 2/(m+1) cost balance.
- **upstream/README.md**: pinned provenance, checked parsimonious hash/EC decomposition extension and formalization boundaries.
- **check_upstream.py**: proof-only compiler for the local upstream source slice and axiom audit.
- **notes/math-drops-literature-review.md**: ETH, Euclidean tensor geometry, recent DLP papers, and the lookup-boundary transfer obstacle.
- **notes/bochum-subexponential-audit.md**: pinned December 2 paper, actual curve formalization, tensor interface and target-labelled extraction.
- **notes/target-labelled-dependency.md**: recovery from f+1 accepted rows, label independence and external sparse-kernel costs.
- **notes/singular-moment-recovery.md**: scalar-only singular recovery, success probability, batch restarts and charged sparse costs.
- **notes/weighted-isolation-extraction.md**: constant expected search-from-counting calls, with hash-network and precision costs retained.
- **notes/bounded-fiber-extraction.md**: one weighted contraction on the existing slot-base network, bounded-two recovery and constant-coverage batch analysis.
- **lean/SqDHTargetDependency.lean**: dependency-to-square-point identity, label shear and exact uniform dot-product fibers.
- **lean/SqDHSingularReadout.lean**: shifted-annihilator readout, point-row range bridge and unconditional checked-output correctness.
- **lean/SqDHRecurrenceOrder.lean**: declared-order reversal preserves the zero mode lost by trimming a connection polynomial.
- **lean/SqDHFiniteSingularCertificate.lean**: finite scalar-recurrence checking, a ratio theorem with an explicit spanning certificate, and a counterexample to using scalar probes alone.
- **lean/SqDHIsolatedWitness.lean**: singleton probability from moment bounds, hash-threshold mean bounds and dual-number witness aggregation.
- **lean/SqDHBoundedWitnesses.lean**: finite small-fiber coverage, local binomial weights, exact modular lifting and a checked one/two-witness decoder.
- **lean/SqDHOrbitBlock.lean**: exact N² successful shifts from an N-point block under the Eisenstein norm threshold.
- **lean/SqDHJZeroOrbit.lean**: coordinate identities for ordinate orbit keys on j=0 models.
- **lean/SqDHOrbitCollision.lean**: verified collision-to-square-point recovery and six-element orbit counts.
- **lean/SqDHDictionaryFrontier.lean**: finite incidence and full-cost bounds for fixed-dictionary row collection.
- **notes/orbit-block-squaring.md**: ordinary point-addition construction and its exact success/work tradeoff.
- **notes/dictionary-replacement-frontier.md**: sampled partial-sum tables and the missing fast restricted-pair-sum join.
- **lean/SqDHObliviousRelations.lean**: omitted-coordinate counts, exact rank-deficiency changes and progress counts for random-column relation collection.
- **lean/SqDHFiniteDrift.lean**: finite progress counts imply geometric decay of expected deficiency and failure fraction.
- **lean/SqDHDiagonalPreconditioning.lean**: full row span supplies a minor, determinant degree and the f/q bound on singular diagonal preconditioning.
- **lean/SqDHScalarRecurrence.lean**: finite Krylov-span membership, consistent normalized Hankel system and Boolean-checked inverse readout.
- **lean/SqDHCompiledThreshold.lean**: arithmetic audit of the upstream lookup threshold and full binary-tree leaf count.
- **notes/concrete-engine-cost-audit.md**: why the certified machine's finite-size setup costs remain prohibitive.
- **notes/finite-moment-certificates.md**: finite readout certification, verified early stopping and sparse-support refinements.
- **lean/SqDHRelationCertificates.lean**: transposed certificates and verified scalar-to-square-point correctness.
- **lean/SqDHLinearRelationInformation.lean**: when linear relations determine a square readout, they determine the corresponding scalar readout; this is not a coordinate-algorithm runtime bound.
- **notes/sparse-single-target-recovery.md**: the improved algorithm, full cost accounting, external algorithmic inputs and formalization boundaries.
- **lean/SqDHPreprocessedWalks.lean**: square labels along a public walk, endpoint recovery and singleton output.
- **lean/SqDHPowerTagLists.lean**: power-tag list bounds, weighted singleton contraction and inverse-exponent decoding.
- **lean/SqDHLandmarkFeatures.lean**: square-feature reconstruction from an explicit row-span assumption, including singular systems.
- **lean/SqDHQuadraticParity.lean**: exact quadratic cancellation, including the point-valued readout identity; literal evaluation has q terms.
- **notes/sqrt-barrier-audit.md**: fixed-arity sub-square-root route, inspected upstream verification evidence and concrete-cost limitations.
- **notes/direct-square-reconstruction.md**: structured Hankel reconstruction and the missing rank/approximation hypotheses.
- **notes/preprocessing-cases.md**: single-input versus reused square-labelled walk tables.
- **notes/other-research-connections.md**: sparse moments, parity, independently masked approximate kernels and the remaining evaluation problems.

- **lean/SqDHProbabilisticLists.lean**: actual point-valued candidate generator, exact cardinality and hit count, fixed-affine counting bound, partial baby-step/giant-step coverage, affine unblinding, wrong-error counts, and deterministic repeated-point selection.
- **lean/SemaevCoefficientBulkSchur.lean**: snapshot of the earlier checked bulk elimination, reciprocal identities, and Schur reconstruction work.
- **lean/SemaevCoefficientUniformInverse.lean**: snapshot of the earlier checked polynomial left-inverse and factorized reconstruction results.
- **lean/SemaevCoefficientSplitElimination.lean**: solution, kernel, and cokernel preservation under rectangular split elimination.
- **lean/SemaevCoefficientRankDrop.lean**: degree-accounting bounds for rank-drop targets of polynomial matrices.
- **lean/SemaevFiberReduction.lean**: injectivity below the one-variable grid degree threshold.
- **lean/SemaevMaskedIdeal.lean**: masked normal-kernel vanishing and witness uniqueness, with the mask-step hypothesis explicit.
- **notes/open-directions.md**: the power-tag readout target, nonlinear interpolation baseline, and an unformalized correspondence-degree derivation.
- **check.py**: type-checks these source files without writing Lean build artifacts or running ECC experiments.
- **manifest.json**: exact file hashes and origins.
- **validation/**: recorded Lean results and axiom checks.

## Actual probabilistic generator

Choose uniform \(r\in\mathbb F_q\). For \(t=1,\ldots,L\), with \(2L<q\), return
\[
  Q_t=[2r]P+[t^2-r^2]G.
\]
Only known scalars and the given points are used. Since
\[
  Q_t-[a^2]G=[t^2-(a-r)^2]G,
\]
the list succeeds precisely when \(a-r=\pm t\) for one of its entries. There are exactly \(L\) distinct output points and exactly \(2L\) successful random shifts, for every fixed \(a\). Thus \(\varepsilon=2L/q\).

The recurrence \(Q_{t+1}=Q_t+[2t+1]G\), with successive increments differing by \([2]G\), gives \(O(\log q+L)\) group operations and explicit output size \(L\). The algebra and finite counts are Lean-checked; the cost model is not formalized.

This is a calibration baseline, not a useful short-list attack. A fixed list of \(L\) affine expressions in the unknown scalar succeeds on at most \(2L\) inputs. This statement does not restrict arbitrary input-dependent coordinate algorithms. Partial baby-step/giant-step search supplies the separate familiar baseline: \(b+g\) work and \(b\) memory cover \(bg\) scalar values.

## Cleaning up a stronger list generator

For fresh private \(u\ne0,v\), query a generator on \(P'=uP+vG\). Unblind each candidate \(R\) as
\[
  u^{-2}\bigl(R-[2uv]P-[v^2]G\bigr).
\]
The true square becomes \([a^2]G\); a scalar error \(\delta\) becomes \(\delta/u^2\). The blinded input scalar \(ua+v\) is uniform and independent of \(u\). This allows arbitrarily structured error lists depending on the blinded input.

For \(N\) independent calls, deduplicate within each list, then return a point only if it is the unique point occurring in at least two different lists. For a generator of size at most \(L\) and uniform-input success at least \(\varepsilon\), correct-output probability is at least
\[
1-(1-\varepsilon)^N-N\varepsilon(1-\varepsilon)^{N-1}
-\frac{N(N-1)L^2}{q-1}.
\]
False-output probability is at most the last term. The Lean file checks the unblinding identities, finite error-count inequalities, and deterministic selection implication. The iid/binomial calculation and union bound are mathematical consequences not yet formalized in Lean.

Assumptions matter: the generator receives the blinded point, not the private mask; its random coins are independent; candidates are valid subgroup points. The success promise must hold for a fixed setup, or the setup must be resampled independently. An average guarantee over a shared setup need not amplify.

Taking \(N\) proportional to \(1/\varepsilon\) gives constant true-hit confidence, with a small worst-case wrong-repeat bound when \(L/\varepsilon\ll\sqrt q\). This is sufficient, not universally necessary. Masking and unblinding cost \(O(N(L+1)\log q)\) group operations, in addition to the generator calls and list matching. The weak affine baseline fails this useful parameter regime.

## Connection to the coefficient test

The earlier files prove reconstruction and elimination statements with explicit hypotheses. They do not generate the hidden multiplier, a relation, or a square point from the public input.

For the direct coefficient-based route, the current missing interface is an efficiently computable readout from \(P\) that biases candidate squared points toward \([a^2]G\), with generation, preprocessing, and output costs charged. Distinguishing a supplied candidate catalogue is not the same as generating it or obtaining the hidden object's authentic syndrome.

Relevant existing workspace notes:
- [Coefficient syndromes](../semaev-last-fall-lean/research/semaev-coefficient-syndrome-terminals.md)
- [Compact indicator extraction](../semaev-last-fall-lean/research/semaev-compact-indicator-extraction.md)

The coefficient rank-drop degree argument applies to expanded polynomial presentations, not unrestricted arithmetic circuits. Exact algebraic compression alone does not establish a faster algorithm.

## Checking

After a fresh clone, run `python3 hydrate_upstream.py` to fetch the pinned
public sources, verify their hashes and apply the local patch. The checkout
tracks original additions, the patch and the validation records. The
materialized dependency files are ignored by Git.

Requires the existing sibling **semaev-last-fall-lean** project and its cached Lean/Mathlib dependencies. This directory does not vendor that project.

Run **python3 check.py**. Optional arguments: **--project /path/to/semaev-last-fall-lean --lean /path/to/lean**.

The checker sends each source through Lean's stdin interface with the existing library search path. It performs proof checking only. Lean version: **4.37.0-rc1**; Mathlib revision: **31ce06eaadf4a200c0e1407c5f10953cf606b8f8**.

The SqDH files were checked without sorry; their audited main theorems use only propext, Classical.choice, and Quot.sound. Prior coefficient files were already checked; validation records distinguish the checks. The upstream search theorem's CI evidence is recorded separately from local Lean validation. External recurrence algorithms and full running-time bounds are not claimed as locally formalized.

## Primary references

- [Haitner and Segev, Tighter Concrete Security for the Simplest OT (2025)](https://cic.iacr.org/p/2/1/11/pdf), Section 3: explicit list-square-DH definition and reductions. This source supplies no unassisted fast generator.
- [Shoup, Lower Bounds for Discrete Logarithms and Related Problems](https://www.shoup.net/papers/dlbounds1.pdf): generic-group context. The adaptive generic list calibration discussed in this investigation is not a theorem formalized in these files.
- [Zhou, Labahn and Storjohann, A deterministic algorithm for inverting a polynomial matrix](https://cs.uwaterloo.ca/~glabahn/Papers/inverse.pdf): external complexity results relevant to the coefficient reconstruction work.
