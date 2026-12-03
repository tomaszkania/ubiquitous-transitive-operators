import Ubiquitous.Existence
import Ubiquitous.HilbertBasis
import Ubiquitous.DensityWeak

/-! # A transitive seed on any ambient separable Hilbert space -/

noncomputable section
namespace Ubiquitous

/-- Transport the upstream contraction along a unitary identification with ℓ². -/
theorem exists_transitive_contraction_on (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hinf : ¬FiniteDimensional ℂ H) : (transitiveContractions H).Nonempty := by
  obtain ⟨e⟩ := exists_equiv_l2 H hinf
  obtain ⟨T,ht⟩ := exists_transitive_contraction
  let S := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.val.toCLM.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  have hs : ‖S‖ ≤ 1 := by
    apply S.opNorm_le_bound zero_le_one
    intro x
    change ‖e.symm (T.val.toCLM (e x))‖ ≤ 1 * ‖x‖
    rw [e.symm.norm_map, one_mul, ← e.norm_map x]
    exact (T.val.toCLM.le_opNorm _).trans ((mul_le_mul_of_nonneg_right T.property (norm_nonneg _)).trans_eq (one_mul _))
  exact ⟨⟨ContinuousLinearMapWOT.ofCLM S,hs⟩,
    Density.transitive_similarity ht e.symm.toContinuousLinearEquiv⟩

end Ubiquitous
