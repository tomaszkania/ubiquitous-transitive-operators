import Ubiquitous.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # A norm-preserving correction in one output direction

Given a contraction and a unit vector `u`, we keep the component of its image in
`uᗮ` fixed and choose its component along `u` so the result preserves the norm of
one prescribed vector. This is the finite interpolation used for the category argument.
-/

noncomputable section
namespace Ubiquitous
open scoped InnerProductSpace ComplexInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem exists_defect (A : Operator H) (hA : ‖A‖ ≤ 1) :
    ∃ D : Operator H, ∀ z, ‖A z‖ ^ 2 + ‖D z‖ ^ 2 = ‖z‖ ^ 2 := by
  have hAA : star A * A ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg A)).mp
    calc ‖star A * A‖ ≤ ‖star A‖ * ‖A‖ := norm_mul_le ..
         _ ≤ 1 := by rw [norm_star]; nlinarith [norm_nonneg A]
  let D := CFC.sqrt (1 - star A * A)
  have he : star D * D = 1 - star A * A := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq]
    exact CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hAA)
  refine ⟨D, fun z => ?_⟩
  have hz := congrArg (fun B : Operator H => (inner ℂ z (B z)).re) he
  change (inner ℂ z ((star D) (D z))).re =
    (inner ℂ z (z - (star A) (A z))).re at hz
  have self (w : H) : (inner ℂ w w).re = ‖w‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) w
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_sub_right, Complex.sub_re, self] at hz
  linarith

/-- A contraction can be made norm preserving on `x` by changing its image along `u`. -/
theorem exists_norm_preserving_rankOne_correction (T : Operator H) (hT : ‖T‖ ≤ 1)
    (u : H) (hu : ‖u‖ = 1) (x : H) :
    ∃ S : Operator H, ‖S‖ ≤ 1 ∧ ‖S x‖ = ‖x‖ ∧
      ∀ z, (S - T) z ∈ Submodule.span ℂ {u} := by
  let F := Submodule.span ℂ {u}
  have huF : u ∈ F := Submodule.subset_span (by simp)
  let A : Operator H := Fᗮ.starProjection * T
  have hA : ‖A‖ ≤ 1 := by
    apply A.opNorm_le_bound zero_le_one
    intro z
    calc ‖A z‖ ≤ ‖T z‖ := Fᗮ.norm_starProjection_apply_le _
         _ ≤ ‖T‖ * ‖z‖ := T.le_opNorm _
         _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
  obtain ⟨D, hD⟩ := exists_defect A hA
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℂ (D x)
  let S : Operator H := A + (g.comp D).smulRight u
  have hs (z : H) : S z = A z + g (D z) • u := rfl
  have hp (z : H) : ‖S z‖ ^ 2 = ‖A z‖ ^ 2 + ‖g (D z)‖ ^ 2 := by
    have ho : inner ℂ (A z) (g (D z) • u) = 0 := by
      rw [inner_smul_right]
      have hz : A z ∈ Fᗮ := Fᗮ.starProjection_apply_mem _
      rw [inner_eq_zero_symm.mp (hz u huF), mul_zero]
    simpa only [hs, sq, norm_smul, hu, mul_one] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  refine ⟨S, S.opNorm_le_bound zero_le_one (fun z => ?_), ?_, fun z => ?_⟩
  · have hb : ‖g (D z)‖ ≤ ‖D z‖ := (g.le_opNorm _).trans
        (by simpa using mul_le_mul_of_nonneg_right hg (norm_nonneg (D z)))
    rw [one_mul]
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (g (D z)), norm_nonneg (D z)]) hb,
      hp z, hD z, norm_nonneg (S z), norm_nonneg z]
  · have hh := hp x
    rw [hgx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hh
    nlinarith [hD x, norm_nonneg (S x), norm_nonneg x]
  · change S z - T z ∈ F
    rw [hs]
    change (Fᗮ.starProjection (T z) + g (D z) • u - T z) ∈ F
    rw [Submodule.starProjection_orthogonal_val]
    convert F.sub_mem (F.smul_mem (g (D z)) huF) (F.starProjection_apply_mem (T z)) using 1
    abel

end Ubiquitous
