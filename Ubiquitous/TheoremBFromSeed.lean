import Ubiquitous.DensityApproximation
import Ubiquitous.HardnessTheorem
import Ubiquitous.WeakFromStrong

/-! # Theorem 1.2 and the density part of Corollary 5.2 from any transitive operator

The density conclusion is the density of the class of transitive contractions.
It is not the statement of Proposition 5.1 for the scalar similarities of one
fixed operator. -/

open TopologicalSpace
noncomputable section
namespace Ubiquitous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Theorem 1.2 and the density part of Corollary 5.2 follow from any one transitive operator.
No property of the upstream tower occurs in the hypotheses. -/
theorem theoremB_of_transitive (hinf : ¬FiniteDimensional ℂ H)
    (T : Operator H) (hT : Transitive T) :
    Claims.strongStarDensity H ∧ Dense (transitiveContractions H) ∧ Claims.hardness H ∧
      ¬ IsSigma03 (transitiveContractions H) := by
  cases subsingleton_or_nontrivial H with
  | inl hs =>
    let := hs
    exact (hinf inferInstance).elim
  | inr hn =>
    let := hn
    have hd := Density.strongStarDensity_of_transitive hT hinf
    obtain ⟨hn3,hh⟩ := transitiveContractions_descriptive_lower_bound hinf T hT
    exact ⟨hd,wotDense_of_strongStarDensity hd,fun _ _ _ hb _ hs => hh hb hs,hn3⟩

end Ubiquitous
