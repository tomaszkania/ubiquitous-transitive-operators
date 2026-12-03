import Ubiquitous.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic

/-! # Small-image orthonormal sequences in the adjoint range

For an injective Hilbert-space operator whose range is not closed, one can choose
orthogonal unit vectors with arbitrarily small images, each in the range of its
adjoint. This is the choice of directions in the continuous hardness reduction.
-/

noncomputable section

open Set Filter
open scoped InnerProductSpace Topology NNReal

namespace Ubiquitous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The extension step, allowing any finite-dimensional space of previously chosen
vectors in the adjoint range. -/
theorem exists_small_image_unit_orthogonal (A : Operator H) (hi : Function.Injective A)
    (hnc : ¬ IsClosed (range A)) (F : Submodule ℂ H) [FiniteDimensional ℂ F]
    (hF : F ≤ A.adjoint.range) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : H, z ∈ A.adjoint.range ∧ z ∈ Fᗮ ∧ ‖z‖ = 1 ∧ ‖A z‖ ≤ ε := by
  have hdense : closure (range A.adjoint) = univ := by
    have hk : A.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
    have hh := A.orthogonal_ker
    simp only [hk, Submodule.bot_orthogonal_eq_top] at hh
    exact congrArg (fun S : Submodule ℂ H => (S : Set H)) hh.symm
  let P := Fᗮ.starProjection
  have bad : ∃ z : H, z ∈ A.adjoint.range ∧ z ∈ Fᗮ ∧ ‖A z‖ < ε * ‖z‖ := by
    by_contra! lower
    have entry (z : H) (hz : z ∈ range A.adjoint) : ε * ‖P z‖ ≤ ‖A (P z)‖ := by
      apply lower (P z) _ (Fᗮ.starProjection_apply_mem z)
      change Fᗮ.starProjection z ∈ _
      rw [F.starProjection_orthogonal]
      exact A.adjoint.range.sub_mem hz (hF (F.starProjection_apply_mem z))
    have hb (z : H) : ε * ‖P z‖ ≤ ‖A (P z)‖ := by
      have hs : IsClosed {z : H | ε * ‖P z‖ ≤ ‖A (P z)‖} :=
        isClosed_le (continuous_const.mul P.continuous.norm) ((A.continuous.comp P.continuous).norm)
      exact (closure_minimal (fun z hz => entry z hz) hs) (by rw [hdense]; trivial : z ∈ closure (range A.adjoint))
    let G : Fᗮ →L[ℂ] H := A.comp Fᗮ.subtypeL
    let c : ℝ≥0 := ⟨ε⁻¹, (inv_pos.mpr hε).le⟩
    have hanti : AntilipschitzWith c G := by
      apply G.antilipschitz_of_bound
      intro z
      have hz := hb z
      rw [show P z = (z : H) from Fᗮ.starProjection_eq_self_iff.mpr z.property] at hz
      change ‖(z:H)‖ ≤ ε⁻¹ * ‖A z‖
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hε).mpr (by simpa [mul_comm] using hz)
    have heq : ((Fᗮ.map A.toLinearMap : Submodule ℂ H) : Set H) = range G := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩
      · rintro ⟨z,rfl⟩; exact ⟨z,z.property,rfl⟩
    have hc : IsClosed ((Fᗮ.map A.toLinearMap : Submodule ℂ H) : Set H) :=
      heq ▸ hanti.isClosed_range G.uniformContinuous
    have hc' := Submodule.isClosed_sup_finiteDimensional (Fᗮ.map A.toLinearMap) (F.map A.toLinearMap) hc
    rw [←Submodule.map_sup, sup_comm, Submodule.sup_orthogonal_of_hasOrthogonalProjection, Submodule.map_top] at hc'
    exact hnc hc'
  obtain ⟨z,hr,ho,hsmall⟩ := bad
  have hz : z ≠ 0 := by intro h; simp [h] at hsmall
  have hn := norm_pos_iff.mpr hz
  let c : ℂ := (‖z‖⁻¹ : ℝ)
  have hnc' : ‖c‖ = ‖z‖⁻¹ := by simp [c]
  refine ⟨c • z, A.adjoint.range.smul_mem c hr, Fᗮ.smul_mem c ho, ?_, ?_⟩
  · rw [norm_smul, hnc', inv_mul_cancel₀ hn.ne']
  · rw [map_smul, norm_smul, hnc', ←div_eq_inv_mul]
    exact (div_le_iff₀ hn).mpr hsmall.le

/-- A singular sequence in the range of the adjoint.  The bound uses the pairing
index of the hardness reduction. No density hypothesis on `range A` is necessary. -/
theorem exists_small_image_orthonormal_in_adjoint_range (A : Operator H)
    (hi : Function.Injective A) (hnc : ¬ IsClosed (range A)) :
    ∃ e : ℕ → H, Orthonormal ℂ e ∧ (∀ n, e n ∈ range A.adjoint) ∧
      ∀ n : ℕ, ‖A (e n)‖ ≤ (1/8 : ℝ)^(n+1) := by
  classical
  let P (p : ℕ × H) : Prop := p.2 ∈ A.adjoint.range ∧ ‖p.2‖ = 1 ∧ ‖A p.2‖ ≤ (1/8 : ℝ)^(p.1+1)
  let R (p q : ℕ × H) : Prop := p.1 < q.1 ∧ ⟪p.2,q.2⟫_ℂ = 0
  obtain ⟨f, hf, hrel⟩ := exists_seq_of_forall_finset_exists P R (by
    intro s hs
    let F := Submodule.span ℂ (Prod.snd '' (↑s : Set (ℕ × H)))
    let : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image Prod.snd)
    have hF : F ≤ A.adjoint.range := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,hp,rfl⟩; exact (hs p hp).1
    let k := s.sup Prod.fst + 1
    obtain ⟨z,hr,ho,hz,hb⟩ := exists_small_image_unit_orthogonal A hi hnc F hF
      (show 0 < (1/8 : ℝ)^(k+1) by positivity)
    refine ⟨(k,z),⟨hr,hz,hb⟩,?_⟩
    intro p hp
    refine ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp),?_⟩
    exact ho p.2 (Submodule.subset_span ⟨p,hp,rfl⟩))
  have hmono : StrictMono (fun n => (f n).1) := fun _ _ h => (hrel _ _ h).1
  refine ⟨fun n => (f n).2, ⟨fun n => (hf n).2.1, ?_⟩, fun n => (hf n).1, ?_⟩
  · intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact (hrel j k h).2
    · exact inner_eq_zero_symm.mp (hrel k j h).2
  · intro n
    apply ((hf n).2.2).trans
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    exact Nat.add_le_add_right (hmono.id_le n) 1

end Ubiquitous
