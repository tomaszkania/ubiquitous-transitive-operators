import Ubiquitous.Statements

/-! # Passing from strong-star density to WOT density on the contraction ball -/

noncomputable section
namespace Ubiquitous
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem wotDense_of_strongStarDensity (h : Claims.strongStarDensity H) :
    Dense (transitiveContractions H) := by
  letI : TopologicalSpace (Operator H) := strongStarTopology H
  let F (t : {T : Operator H // ‖T‖ ≤ 1}) : WOTBall H := ⟨ContinuousLinearMapWOT.ofCLM t.val,t.property⟩
  have hc : Continuous F := by
    apply Continuous.subtype_mk
    apply ContinuousLinearMapWOT.continuous_iff.mpr
    intro x y
    have hc' : Continuous (fun t : Operator H => ((t : H → H),(t.adjoint : H → H))) :=
      continuous_induced_dom
    exact continuous_const.inner ((continuous_apply x).comp (hc'.fst.comp continuous_subtype_val))
  have hs : Function.Surjective F := fun t => ⟨⟨t.val.toCLM,t.property⟩,rfl⟩
  exact (hs.denseRange.dense_image hc h).mono (by rintro _ ⟨t,ht,rfl⟩; exact ht)

end Ubiquitous
