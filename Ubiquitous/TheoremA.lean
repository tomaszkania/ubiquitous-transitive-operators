import Ubiquitous.Category
import Ubiquitous.CategoryUnitary
import Ubiquitous.FiniteTests
import Ubiquitous.Unitary
import Ubiquitous.UnitaryCorrection

/-! # Proposition 2.2 of the paper (Eisner; Grivaux–Matheron–Menet)

This also gives the meagreness part of Corollary 5.2. -/

open Filter MeasureTheory TopologicalSpace
noncomputable section
namespace Ubiquitous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

/-- Eisner's residuality conclusion on the weak operator contraction ball.
The proof uses the finite-test approximation by rank-one corrections. -/
theorem unitary_residual (hinf : ¬FiniteDimensional ℂ H) :
    {T : WOTBall H | T.val.toCLM ∈ unitary (Operator H)} ∈ residual (WOTBall H) := by
  apply unitary_residual_of_dense_tests
  intro x r _ hr
  exact dense_norm_test_of_correction hinf exists_norm_preserving_rankOne_correction x r hr

/-- Transitive contractions are WOT-meagre and coanalytic. -/
theorem theoremA (hinf : ¬FiniteDimensional ℂ H) :
    IsMeagre (transitiveContractions H) ∧ AnalyticSet (transitiveContractions H)ᶜ := by
  cases subsingleton_or_nontrivial H with
  | inl hs =>
    let := hs
    exact (hinf inferInstance).elim
  | inr hn =>
    let := hn
    exact ⟨isMeagre_transitiveContractions_of_unitary_residual hinf (unitary_residual hinf),
      analyticSet_compl_transitiveContractions⟩

end Ubiquitous
