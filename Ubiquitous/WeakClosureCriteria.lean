import Ubiquitous.Basic
import Ubiquitous.WeakClosure
import Ubiquitous.WeakClosureFactorisation
import Ubiquitous.WeakClosureCompact

/-! # The combined global WOT-closure criterion

The parameter `U` below is the norm-continuous synthesis map `a ↦ ∑ aⱼ Bⱼ` of the
paper.  The criterion isolates the remaining model-specific work: construction of
approximate representing pairs, and decay of their two mixed terms in the dual norm.
-/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace Ubiquitous.WeakClosure

variable {M H : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A vector pair acts on the Hilbert parameter by evaluating the represented operator. -/
def coefficient (U : M →L[ℂ] Operator H) (x y : H) : M →L[ℂ] ℂ :=
  (InnerProductSpace.toDual ℂ H y).comp (U.flip x)

omit [CompleteSpace M] in
@[simp] theorem coefficient_apply (U : M →L[ℂ] Operator H) (x y : H) (m : M) :
    coefficient U x y m = ⟪y, U m x⟫_ℂ := rfl

/-- The two approximate-pair properties suffice for WOT-closedness in the original
operator space with its explicitly named WOT.  Exact factorisation and reflexivity
of the Hilbert parameter are proved, not additional inputs. -/
theorem isClosed_range_of_approximate_pairs (U : M →L[ℂ] Operator H)
    (hseed : ∀ φ : M →L[ℂ] ℂ, φ ≠ 0 → ∃ u v : ℕ → H,
      (∀ n, ‖u n‖ ≤ Real.sqrt ‖φ‖ ∧ ‖v n‖ ≤ Real.sqrt ‖φ‖ ∧
        ‖coefficient U (u n) (v n) - φ‖ ≤ ‖φ‖ / 4) ∧
      (∀ y, Tendsto (fun n => coefficient U (u n) y) atTop (𝓝 0)) ∧
      (∀ x, Tendsto (fun n => coefficient U x (v n)) atTop (𝓝 0))) :
    @IsClosed (Operator H) (weakOperatorTopology H) (range U) := by
  let i : M →L[ℂ] (H →WOT[ℂ] H) := ContinuousLinearMap.WOTofCLM.comp U
  let C := ((1 - Real.sqrt (1/2 : ℝ))^2)⁻¹
  have cont : Continuous fun p : H × H => coefficient U p.1 p.2 := by
    change Continuous fun p : H × H =>
      ContinuousLinearMap.compL ℂ M H ℂ (InnerProductSpace.toDual ℂ H p.2) (U.flip p.1)
    fun_prop
  have closed : IsClosed (range i) := by
    apply isClosed_hilbert_wot_range i C
    intro φ
    obtain ⟨x, y, he, hb⟩ := exact_vector_factorisation (coefficient U) cont
      (by intros; ext; simp [inner_add_right]) (by intros; ext; simp [inner_add_left]) hseed φ
    refine ⟨x,y, ?_, ?_⟩
    · intro m
      exact congrArg (fun f : M →L[ℂ] ℂ => f m) he
    · calc
        _ ≤ _ := hb
        _ = C * ‖φ‖ := by rw [div_pow, Real.sq_sqrt (norm_nonneg _)]; dsimp [C]; ring
  have eqRange : ContinuousLinearMapWOT.ofCLM ⁻¹' range i = range U := by
    ext T
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, congrArg ContinuousLinearMapWOT.toCLM hm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m, rfl⟩
  let : TopologicalSpace (Operator H) := weakOperatorTopology H
  exact eqRange ▸ (closed.preimage (continuous_induced_dom :
    Continuous (ContinuousLinearMapWOT.ofCLM : Operator H → (H →WOT[ℂ] H))))

/-- The version used in the paper.  Compact evaluation sets and bounded weakly null
approximate representing pairs are enough; there is no assumption about mixed terms. -/
theorem isClosed_range_of_compact_evaluations (U : M →L[ℂ] Operator H)
    (heval : ∀ x : H, ∃ K : Set H, IsCompact K ∧ ∀ m : M, ‖m‖ = 1 → U m x ∈ K)
    (hadj : ∀ y : H, ∃ K : Set H, IsCompact K ∧ ∀ m : M, ‖m‖ = 1 → (U m).adjoint y ∈ K)
    (hseed : ∀ φ : M →L[ℂ] ℂ, φ ≠ 0 → ∃ u v : ℕ → H,
      (∀ n, ‖u n‖ ≤ Real.sqrt ‖φ‖ ∧ ‖v n‖ ≤ Real.sqrt ‖φ‖ ∧
        ‖coefficient U (u n) (v n) - φ‖ ≤ ‖φ‖ / 4) ∧
      (∀ y : H, Tendsto (fun n => ⟪y,u n⟫_ℂ) atTop (𝓝 0)) ∧
      (∀ x : H, Tendsto (fun n => ⟪x,v n⟫_ℂ) atTop (𝓝 0))) :
    @IsClosed (Operator H) (weakOperatorTopology H) (range U) := by
  apply isClosed_range_of_approximate_pairs U
  intro φ hφ
  obtain ⟨u,v,hpair,hu,hv⟩ := hseed φ hφ
  refine ⟨u,v,hpair,?_,?_⟩
  · intro y
    obtain ⟨K,hK,hin⟩ := hadj y
    apply tendsto_zero_of_compact_inner_tests hK u (fun n => (hpair n).1) hu
    intro n m hm
    exact ⟨(U m).adjoint y, hin m hm, by rw [coefficient_apply, ContinuousLinearMap.adjoint_inner_left]⟩
  · intro x
    obtain ⟨K,hK,hin⟩ := heval x
    apply tendsto_zero_of_compact_inner_tests hK v (fun n => (hpair n).2.1) hv
    intro n m hm
    exact ⟨U m x, hin m hm, by rw [coefficient_apply, norm_inner_symm]⟩

/-- Perturbing the synthesis map by less than one eighth allows the approximate
pairs to be constructed entirely for the model arrows, as in the manuscript. -/
theorem isClosed_range_of_model_pairs (U V : M →L[ℂ] Operator H) (hnear : ‖U-V‖ ≤ 1/8)
    (heval : ∀ x : H, ∃ K : Set H, IsCompact K ∧ ∀ m : M, ‖m‖ = 1 → U m x ∈ K)
    (hadj : ∀ y : H, ∃ K : Set H, IsCompact K ∧ ∀ m : M, ‖m‖ = 1 → (U m).adjoint y ∈ K)
    (hmodel : ∀ φ : M →L[ℂ] ℂ, φ ≠ 0 → ∃ u v : ℕ → H,
      (∀ n, ‖u n‖ ≤ Real.sqrt ‖φ‖ ∧ ‖v n‖ ≤ Real.sqrt ‖φ‖ ∧
        ‖coefficient V (u n) (v n) - φ‖ ≤ ‖φ‖ / 8) ∧
      (∀ y : H, Tendsto (fun n => ⟪y,u n⟫_ℂ) atTop (𝓝 0)) ∧
      (∀ x : H, Tendsto (fun n => ⟪x,v n⟫_ℂ) atTop (𝓝 0))) :
    @IsClosed (Operator H) (weakOperatorTopology H) (range U) := by
  apply isClosed_range_of_compact_evaluations U heval hadj
  intro φ hφ
  obtain ⟨u,v,hpair,hu,hv⟩ := hmodel φ hφ
  refine ⟨u,v,?_,hu,hv⟩
  intro n
  obtain ⟨h₁,h₂,h₃⟩ := hpair n
  refine ⟨h₁,h₂,?_⟩
  have he : ‖coefficient U (u n) (v n) - coefficient V (u n) (v n)‖ ≤ ‖φ‖/8 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro m hm
    change ‖⟪v n, U m (u n)⟫_ℂ - ⟪v n, V m (u n)⟫_ℂ‖ ≤ _
    rw [← inner_sub_right]
    calc
      _ ≤ ‖v n‖ * ‖(U-V) m (u n)‖ := norm_inner_le_norm _ _
      _ ≤ ‖v n‖ * (‖(U-V) m‖ * ‖u n‖) := by gcongr; exact ((U-V) m).le_opNorm _
      _ ≤ ‖v n‖ * ((‖U-V‖ * ‖m‖) * ‖u n‖) := by gcongr; exact (U-V).le_opNorm _
      _ ≤ Real.sqrt ‖φ‖ * (((1/8 : ℝ) * 1) * Real.sqrt ‖φ‖) := by rw [hm]; gcongr
      _ = _ := by nlinarith [Real.sq_sqrt (norm_nonneg φ)]
  calc
    _ ≤ ‖coefficient U (u n) (v n) - coefficient V (u n) (v n)‖ +
        ‖coefficient V (u n) (v n) - φ‖ := by
      simpa only [dist_eq_norm] using dist_triangle (coefficient U (u n) (v n)) (coefficient V (u n) (v n)) φ
    _ ≤ _ := by linarith

end Ubiquitous.WeakClosure
