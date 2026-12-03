import Ubiquitous.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Finite weak operator tests

Direct the finite subsets of the Hilbert space by inclusion. A correction whose
range is orthogonal to the current finite set eventually leaves each specified
matrix coefficient exactly fixed.
-/

open Filter Set Topology
open scoped InnerProductSpace
noncomputable section
namespace Ubiquitous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem exists_unit_orthogonal_finset (hH : ¬ Module.Finite ℂ H) (F : Finset H) :
    ∃ u : H, ‖u‖ = 1 ∧ ∀ y ∈ F, inner ℂ y u = 0 := by
  let V := Submodule.span ℂ (F : Set H)
  have hproper : V ≠ ⊤ := by
    intro ht
    apply hH
    apply Module.finite_def.mpr
    rw [← ht]
    exact Submodule.fg_span F.finite_toSet
  have hn : Vᗮ ≠ ⊥ := fun h => hproper ((Submodule.orthogonal_eq_bot_iff).mp h)
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let c : ℂ := ((‖v‖ : ℝ)⁻¹ : ℝ)
  refine ⟨c • v, ?_, ?_⟩
  · simp [c, norm_smul, norm_ne_zero_iff.mpr hv0]
  · intro y hy
    exact V.inner_right_of_mem_orthogonal (Submodule.subset_span hy) (Vᗮ.smul_mem c hv)

/-- A norm-preserving correction with one-dimensional range of the difference
gives WOT density of the contractions preserving the norm of a prescribed vector. -/
theorem dense_norm_test_of_correction (hH : ¬ Module.Finite ℂ H)
    (corr : ∀ (T : Operator H), ‖T‖ ≤ 1 → ∀ u : H, ‖u‖ = 1 → ∀ x : H,
      ∃ S : Operator H, ‖S‖ ≤ 1 ∧ ‖S x‖ = ‖x‖ ∧
        ∀ z, (S-T) z ∈ Submodule.span ℂ {u})
    (x : H) (r : ℝ) (hr : r < ‖x‖) :
    Dense {t : WOTBall H | r < ‖t.val.toCLM x‖} := by
  classical
  intro t
  choose u hu horth using exists_unit_orthogonal_finset hH
  choose S hS heq hspan using fun F : Finset H => corr t.val.toCLM t.property (u F) (hu F) x
  let seq (F : Finset H) : WOTBall H := ⟨ContinuousLinearMapWOT.ofCLM (S F), hS F⟩
  have hlim : Tendsto seq atTop (𝓝 t) := by
    apply tendsto_subtype_rng.mpr
    apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro z y
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({y} : Finset H)] with F hF
    have hy : y ∈ F := hF (Finset.mem_singleton_self y)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan F z)
    have hdiff : inner ℂ y ((S F - t.val.toCLM) z) = 0 := by
      rw [← hc, inner_smul_right, horth F y hy, mul_zero]
    change inner ℂ y (t.val.toCLM z) = inner ℂ y (S F z)
    exact (sub_eq_zero.mp (by simpa [inner_sub_right] using hdiff)).symm
  apply mem_closure_of_tendsto hlim
  apply Eventually.of_forall
  intro F
  change r < ‖S F x‖
  rwa [heq]

end Ubiquitous
