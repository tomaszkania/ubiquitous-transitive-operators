import Ubiquitous.Basic
import Ubiquitous.HardnessRows
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.MetricSpace.Polish

/-! # Manuscript statements

These propositions spell out the targets of the density, complexity and
spaceability arguments. A definition of a target is distinct from its proof.
The theorem index in the README identifies the proved declarations.
-/

open TopologicalSpace
noncomputable section
namespace Ubiquitous.Claims

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Strong-star density relative to the norm-closed unit ball (Theorem B, first part). -/
def strongStarDensity : Prop :=
  letI : TopologicalSpace (Operator H) := strongStarTopology H
  Dense {T : {T : Operator H // ‖T‖ ≤ 1} | Transitive T.val}

/-- Every Π⁰₃ subset of a zero-dimensional Polish source reduces continuously
to the transitive contractions in the WOT ball (Theorem B, second part). -/
def hardness : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X],
    IsTopologicalBasis {s : Set X | IsClopen s} → ∀ A : Set X, IsPi03 A →
      ∃ f : X → WOTBall H, Continuous f ∧ f ⁻¹' transitiveContractions H = A

/-- Π⁰₃-hardness of the transitive contractions in the strong operator topology
(Remark 4.3 in the paper). -/
def sotHardness : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X],
    IsTopologicalBasis {s : Set X | IsClopen s} → ∀ A : Set X, IsPi03 A →
      ∃ f : X → SOTBall H, Continuous f ∧ f ⁻¹' transitiveContractionsSOT H = A

/-- The subspace in Theorem C is WOT-closed in the entire algebra; the Banach
space isomorphism uses the operator norm. -/
def spaceability : Prop :=
  ∃ M : Submodule ℂ (Operator H),
    @IsClosed _ (weakOperatorTopology H) (M : Set (Operator H)) ∧
    Nonempty ((lp (fun _ : ℕ => ℂ) 2) ≃L[ℂ] M) ∧
    (∀ S ∈ M, ∀ T ∈ M, Commute S T) ∧
    (∀ T ∈ M, spectralRadius ℂ T = 0) ∧
    ∀ T ∈ M, T ≠ 0 → Transitive T

end Ubiquitous.Claims
