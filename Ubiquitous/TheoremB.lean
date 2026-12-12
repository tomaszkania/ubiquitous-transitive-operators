import Ubiquitous.TheoremBFromSeed
import Ubiquitous.Seed

/-! # Theorem 1.2 and the density part of Corollary 5.2 on every separable infinite-dimensional Hilbert space -/
open TopologicalSpace
noncomputable section
namespace Ubiquitous
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Apply the existence theorem on the given separable infinite-dimensional
Hilbert space. -/
theorem theoremB [SeparableSpace H] (hinf : ¬FiniteDimensional ℂ H) :
    Claims.strongStarDensity H ∧ Dense (transitiveContractions H) ∧ Claims.hardness H ∧
      ¬ IsSigma03 (transitiveContractions H) := by
  obtain ⟨T,ht⟩ := exists_transitive_contraction_on H hinf
  exact theoremB_of_transitive hinf T.val.toCLM ht

end Ubiquitous
