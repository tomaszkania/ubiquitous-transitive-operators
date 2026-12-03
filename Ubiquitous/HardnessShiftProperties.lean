import Ubiquitous.HardnessShiftContinuity
import Ubiquitous.HardnessFactors

/-! # Bounds, invariance, and coordinate ranges for the factor I - 2 W -/

noncomputable section

namespace Ubiquitous

open Function Set Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The factor encoding finite rows. -/
def successorFactor {e : ℕ × ℕ → H} (he : Orthonormal ℂ e) (ω : BinaryArray) : Operator H :=
  1 - (2 : ℂ) • successorShift he ω

/-- The displacement of the identity lies in the closed span of the given
family, also when the family is not complete in H. -/
theorem successorFactor_sub_mem {e : ℕ × ℕ → H} (he : Orthonormal ℂ e)
    (ω : BinaryArray) (x : H) : successorFactor he ω x - x ∈
      (Submodule.span ℂ (range e)).topologicalClosure := by
  let v := (onSynthesis (he.comp edgeSource (edgeSource_injective ω))).adjoint x
  let ht := (he.comp edgeTarget (edgeTarget_injective ω)).orthogonalFamily
  have hw : successorShift he ω x ∈ (Submodule.span ℂ (range e)).topologicalClosure := by
    change ht.linearIsometry v ∈ (Submodule.span ℂ (range e)).topologicalClosure
    refine mem_closure_of_tendsto (ht.hasSum_linearIsometry v) (.of_forall ?_)
    intro s
    apply Submodule.sum_mem
    intro t _
    exact (Submodule.span ℂ (range e)).smul_mem (v t) (Submodule.subset_span ⟨edgeTarget t,rfl⟩)
  have heq : successorFactor he ω x - x = -(2 : ℂ) • successorShift he ω x := by
    simp [successorFactor, sub_eq_add_neg, add_comm]
  rw [heq]
  exact Submodule.smul_mem _ _ hw

theorem successorFactor_norm_le {e : ℕ × ℕ → H} (he : Orthonormal ℂ e) (ω : BinaryArray) :
    ‖successorFactor he ω‖ ≤ 3 := by
  have hone : ‖(1 : Operator H)‖ ≤ 1 := (ContinuousLinearMap.id ℂ H).opNorm_le_bound zero_le_one (by simp)
  apply (norm_sub_le _ _).trans
  rw [norm_smul]
  norm_num
  linarith [successorShift_norm_le_one he ω]

theorem successorFactor_adjoint_coordinate_range {A : Operator H} {e : ℕ × ℕ → H}
    (he : Orthonormal ℂ e) (ha : ∀ i, e i ∈ range A.adjoint) (ω : BinaryArray) (i : ℕ × ℕ) :
    ∃ f, A.adjoint f = (successorFactor he ω).adjoint (e i) := by
  have hs : (successorShift he ω).adjoint (e i) ∈ A.adjoint.range := by
    by_cases h : i ∈ range (@edgeTarget ω)
    · obtain ⟨t,rfl⟩ := h
      rw [successorShift_adjoint_edge]
      exact ha _
    · rw [successorShift_adjoint_non_target he i h]
      exact Submodule.zero_mem _
  show (successorFactor he ω).adjoint (e i) ∈ A.adjoint.range
  simp only [successorFactor, map_sub, map_smulₛₗ, sub_apply,
    smul_apply, ContinuousLinearMap.adjoint_one,
    one_apply_eq_self]
  apply Submodule.sub_mem _ (ha _)
  exact Submodule.smul_mem _ _ hs

theorem successorFactor_fix_of_orthogonal {e : ℕ × ℕ → H} (he : Orthonormal ℂ e)
    (ω : BinaryArray) {z : H} (hz : ∀ i, inner ℂ (e i) z = 0) : successorFactor he ω z = z := by
  simp [successorFactor, successorShift_of_orthogonal he ω hz]

theorem continuous_successorFactor_adjoint {e : ℕ × ℕ → H} (he : Orthonormal ℂ e) (z : H) :
    Continuous (fun ω => (successorFactor he ω).adjoint z) := by
  simp only [successorFactor, map_sub, map_smulₛₗ, sub_apply,
    smul_apply, ContinuousLinearMap.adjoint_one, one_apply_eq_self]
  exact continuous_const.sub ((continuous_successorShift_adjoint he z).const_smul _)

end Ubiquitous
