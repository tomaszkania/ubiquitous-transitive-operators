import Ubiquitous.Statements
import Ubiquitous.DensityWeak

/-! # Unitary transport of the full spaceability statement -/

open Set Topology
noncomputable section
namespace Ubiquitous
variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ H] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

theorem wotContinuous_unitary_conjugation (e : H ≃ₗᵢ[ℂ] K) :
    @Continuous _ _ (weakOperatorTopology H) (weakOperatorTopology K)
      (e.toContinuousLinearEquiv.arrowCongr e.toContinuousLinearEquiv) := by
  letI : TopologicalSpace (Operator H) := weakOperatorTopology H
  apply continuous_induced_rng.mpr
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro x y
  have hw : Continuous (fun T : Operator H => ContinuousLinearMapWOT.ofCLM T) :=
    continuous_induced_dom
  convert (ContinuousLinearMapWOT.continuous_iff.mp hw (e.symm x) (e.symm y)) using 1
  funext T
  change inner ℂ y (e (T (e.symm x))) = inner ℂ (e.symm y) (T (e.symm x))
  rw [← e.inner_map_map (e.symm y) (T (e.symm x)),e.apply_symm_apply]

/-- Every part of Theorem 1.1 is invariant under unitary change of Hilbert space. -/
theorem spaceability_of_unitary_equiv (e : H ≃ₗᵢ[ℂ] K) (h : Claims.spaceability H) :
    Claims.spaceability K := by
  obtain ⟨M,hcl,⟨u⟩,hcomm,hq,htr⟩ := h
  let c := e.toContinuousLinearEquiv.arrowCongr e.toContinuousLinearEquiv
  let A := e.toContinuousLinearEquiv.conjContinuousAlgEquiv
  let N := M.map c.toLinearMap
  have heq : (N : Set (Operator K)) = c.symm ⁻¹' (M : Set (Operator H)) := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩
      change c.symm (c y) ∈ M
      simpa using hy
    · intro hx
      exact ⟨c.symm x,hx,c.apply_symm_apply x⟩
  have hclosed : @IsClosed _ (weakOperatorTopology K) (N : Set (Operator K)) := by
    rw [heq]
    exact @IsClosed.preimage _ _ (weakOperatorTopology K) (weakOperatorTopology H) c.symm
      (wotContinuous_unitary_conjugation e.symm) _ hcl
  refine ⟨N,hclosed,⟨u.trans (c.submoduleMap M)⟩,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (hcomm x hx y hy).map A.toAlgEquiv.toAlgHom
  · rintro _ ⟨x,hx,rfl⟩
    change spectralRadius ℂ (A x) = 0
    rw [spectralRadius_eq_of_unital,AlgEquiv.spectrum_eq (R := ℂ) A x,← spectralRadius_eq_of_unital]
    exact hq x hx
  · rintro _ ⟨x,hx,rfl⟩ hn
    apply Density.transitive_similarity (htr x hx _) e.toContinuousLinearEquiv
    exact fun h => hn (h ▸ c.map_zero)

end Ubiquitous
