import Ubiquitous.Basic
import Minimal.Main

/-! # The external existence theorem on complex ℓ² -/

noncomputable section

namespace Ubiquitous

/-- The operator constructed in the upstream proof is already a contraction.
We use its norm bound at the limit step, before applying transitivity. -/
theorem exists_transitive_contraction :
    (transitiveContractions IspMinimal.ℓ2).Nonempty := by
  obtain ⟨J, hJ⟩ := IspMinimal.exists_embed IspMinimal.tower.K IspMinimal.tower.V
    IspMinimal.tower.rank_lt
  obtain ⟨T, hT⟩ := IspMinimal.tower.exists_limit J hJ
  exact ⟨⟨ContinuousLinearMapWOT.ofCLM T, hT.norm_le⟩, fun M hM hi =>
    IspMinimal.tower.no_invariant_subspace J hJ T hT M hM (fun _ hx => hi hx)⟩

end Ubiquitous
