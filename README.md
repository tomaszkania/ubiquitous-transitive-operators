# A Hilbert space of operators without invariant subspaces

**Tomasz Kania**

[Read the paper (PDF)](paper/operators_without_invariant_subspaces.pdf) · [LaTeX source](paper/operators_without_invariant_subspaces.tex) · [Lean entry point](Ubiquitous.lean)

Let $H$ be a separable infinite-dimensional complex Hilbert space. An operator is *transitive* if its only closed invariant complex linear subspaces are zero and the whole space. The paper constructs a weak-operator closed subspace of the algebra of bounded operators, isomorphic to ℓ², whose non-zero members are transitive, and shows that the transitive contractions form a Π⁰₃-hard subset of the WOT contraction ball.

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
| Proposition 2.4 | [`Ubiquitous.theoremA`](Ubiquitous/TheoremA.lean) | The transitive contractions are meagre and coanalytic in the WOT unit ball. Their complement is comeagre and analytic. |
| Theorem 1.2 and Corollary 5.2 | [`Ubiquitous.theoremB`](Ubiquitous/TheoremB.lean) | Strong-star and WOT density in the contraction ball, WOT Π⁰₃-hardness, and failure of Σ⁰₃ membership, on every separable infinite-dimensional complex Hilbert space. |
| Theorem 1.2 from existence | [`Ubiquitous.theoremB_of_transitive`](Ubiquitous/TheoremBFromSeed.lean) | Deduces the same conclusions from any one transitive operator. The unconditional declaration supplies one from the vendored proof. |
| Theorem 1.1 | [`Ubiquitous.theoremC`](Ubiquitous/TheoremC.lean) | Constructs a WOT-closed linear subspace of the full operator algebra, Banach-isomorphic to ℓ². Its members commute pairwise and are quasinilpotent. Every nonzero member is transitive. |
| Proposition 2.4 (supplement) | [`Ubiquitous.theoremA_polish`](Ubiquitous/Supplements.lean) | The WOT contraction ball is compact and, for separable H, Polish ([proof](Ubiquitous/WOTCompact.lean)). The transitive contractions are meagre and coanalytic, and their complement is comeagre, dense and analytic. |
| Remark 4.4 | [`Ubiquitous.theoremB_sot`](Ubiquitous/Supplements.lean) | Π⁰₃-hardness and failure of Σ⁰₃ in the SOT contraction ball, via the adjoint reduction ([proof](Ubiquitous/StrongHardness.lean)). |
| Theorem 1.1, final clause | [`Ubiquitous.theoremC_ball`](Ubiquitous/Supplements.lean) | The unit ball of the subspace in Theorem 1.1 is WOT-compact, and its nonzero members are transitive contractions. |
| Lemma 2.1(i) | [`Ubiquitous.transitive_adjoint_iff`](Ubiquitous/TransitiveBasic.lean), [`Ubiquitous.transitive_affine_iff`](Ubiquitous/TransitiveBasic.lean), [`Ubiquitous.Density.transitive_similarity`](Ubiquitous/DensityWeak.lean) | Transitivity is invariant under adjoints, non-degenerate affine maps and similarities. |

For Theorem 1.1, the proof chooses the block dimensions and perturbation tolerances using the preceding finite stages. Two-sided norm estimates give the isomorphism with ℓ². Approximation of two consecutive powers transfers transitivity to every nonzero member. Vector functionals give WOT-closedness in the full algebra. These arguments use the same operator and the same family of normalised powers. [Adaptive choices](Ubiquitous/AdaptiveSchedule.lean) · [Model estimates](Ubiquitous/TensorPolicyBounds.lean) · [Consecutive powers](Ubiquitous/ScheduledEndpoint.lean) · [WOT closure](Ubiquitous/WeakClosurePolicy.lean) · [Assembly](Ubiquitous/TheoremC.lean)

Whether the set of transitive contractions is Borel remains open in the paper.

## Mathematical dependencies

The category and coanalyticity arguments in Proposition 2.4 (due to Eisner and to Grivaux, Matheron and Menet) apply to the WOT unit ball independently of the invariant subspace problem. Theorem 1.2 starts with any transitive operator. Its two arguments use finite-dimensional approximation and a continuous reduction from the set of binary arrays with finite rows. Theorem 1.1 uses finer information about Claude’s construction. It modifies the block dimensions and perturbation tolerances to produce normalised powers of one operator.

The definitions in [Basic.lean](Ubiquitous/Basic.lean) specify the actual operator topologies. The strong-star topology records pointwise norm convergence for both an operator and its adjoint. The WOT contraction ball has the relative topology from mathlib’s `ContinuousLinearMapWOT`. The closedness target for Theorem 1.1 concerns the full operator algebra. The Banach-space isomorphism in that theorem uses the operator norm.

## Upstream proof and attribution

The [vendored Lean proof](vendor/anthropic/PROVENANCE.md) is Claude’s (Anthropic) construction of a transitive operator on complex ℓ². The repository includes its source at a fixed commit together with its original licence and notice. The new formalisation is in [Ubiquitous/](Ubiquitous/). Adaptations of the upstream proof identify their source in the file header. Section 6 of the paper discusses the Lean proofs and their scope.
