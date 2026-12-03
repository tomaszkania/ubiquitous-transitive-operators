# Operators without invariant subspaces are quite ubiquitous

**Tomasz Kania**

[Read the paper (PDF)](paper/operators_without_invariant_subspaces.pdf) · [LaTeX source](paper/operators_without_invariant_subspaces.tex) · [Lean entry point](Ubiquitous.lean)

Let $H$ be a separable infinite-dimensional complex Hilbert space. An operator is *transitive* if its only closed invariant complex linear subspaces are zero and the whole space. The paper studies transitive operators in the closed contraction ball and in the full algebra of bounded operators.

## Reproducing the verification

Install [elan](https://lean-lang.org/install/) and run the following commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The project pins Lean **4.34.1** and mathlib revision **d13f23b723b8a846827a245b89c10fc7d3f11612**. Lake resolves the dependency revisions recorded in `lake-manifest.json`. The axiom audit examines the transitive dependencies of the formal theorems and admits only `propext`, `Classical.choice` and `Quot.sound`. GitHub Actions repeats the build and audit on pushes and pull requests.

To rebuild the paper with a full TeX Live installation and latexmk, run

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error operators_without_invariant_subspaces.tex
```

## Formal theorem index

| Paper | Lean declaration | Scope |
| --- | --- | --- |
| Theorem A | [`Ubiquitous.theoremA`](Ubiquitous/TheoremA.lean) | The transitive contractions are meagre and coanalytic in the WOT unit ball. Their complement is comeagre and analytic. |
| Theorem B | [`Ubiquitous.theoremB`](Ubiquitous/TheoremB.lean) | Strong-star and WOT density in the contraction ball, WOT Π⁰₃-hardness, and failure of Σ⁰₃ membership, on every separable infinite-dimensional complex Hilbert space. |
| Theorem B from existence | [`Ubiquitous.theoremB_of_transitive`](Ubiquitous/TheoremBFromSeed.lean) | Deduces the same conclusions from any one transitive operator. The unconditional declaration supplies one from the vendored proof. |
| Theorem C, finite model | [`word_model_bound`](Ubiquitous/SpaceabilityWords.lean), [`compact_endpoint_interpolation`](Ubiquitous/SpaceabilityUniform.lean), [`uniform_stage_tracking`](Ubiquitous/SpaceabilityTracking.lean) | Proves the two-sided finite tensor-word norm estimate and uniform polynomial interpolation bounds. |
| Theorem C, limit arguments | [`transitive_of_geometric_tail_interpolants`](Ubiquitous/SpaceabilityTailBudget.lean), [`spectralRadius_eq_zero_of_mem_polynomial_closure`](Ubiquitous/CommuteSpectrum.lean), [`isClosed_range_of_model_pairs`](Ubiquitous/WeakClosureCriteria.lean) | Gives criteria for transitivity, quasinilpotence and WOT-closedness. Their hypotheses must be established for the same infinite tower to deduce Theorem C. |

The declaration [`spaceability_of_finite_estimates`](Ubiquitous/SpaceabilityConclusion.lean) derives every assertion of Theorem C from explicit norm bounds, endpoint interpolation and vector-functional estimates for one family.

In this revision, Theorem C is partially formalised. [Statements.lean](Ubiquitous/Statements.lean) records its full target as `Claims.spaceability`. The general criteria above do not supply the subspace asserted by that target. The question whether the set of transitive contractions is Borel remains open in the paper.

## Mathematical dependencies

The category and coanalyticity arguments in Theorem A apply to the WOT unit ball independently of the invariant subspace problem. Theorem B starts with any transitive operator. Its two arguments use finite-dimensional approximation and a continuous reduction from the set of binary arrays with finite rows. Theorem C uses finer information about Claude’s construction. It modifies the block dimensions and perturbation tolerances to produce normalised powers of one operator.

The definitions in [Basic.lean](Ubiquitous/Basic.lean) specify the actual operator topologies. The strong-star topology records pointwise norm convergence for both an operator and its adjoint. The WOT contraction ball has the relative topology from mathlib’s `ContinuousLinearMapWOT`. The closedness target for Theorem C concerns the full operator algebra. The Banach-space isomorphism in that theorem uses the operator norm.

## Upstream proof and attribution

The [vendored Lean proof](vendor/anthropic/PROVENANCE.md) is Claude’s (Anthropic) construction of a transitive operator on complex ℓ². The repository includes its source at a fixed commit together with its original licence and notice. The new formalisation is in [Ubiquitous/](Ubiquitous/). Adaptations of the upstream proof identify their source in the file header. Section 6 of the paper discusses the Lean proofs and their scope.
