import Ubiquitous.Basic
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The Baire-category argument for contractions

The open tests express approximate attainment of the norm at a single vector. Dense open
tests for a countable dense sequence suffice. Taking adjoints supplies the coisometry tests. -/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace Ubiquitous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The superlevel sets of evaluation norm on the WOT ball are open. -/
theorem isOpen_wotBall_norm_test (x : H) (r : ℝ) (hr : 0 ≤ r) :
    IsOpen {T : WOTBall H | r < ‖T.val.toCLM x‖} := by
  have hw := ContinuousLinearMapWOT.continuous_iff.mp
    (continuous_subtype_val : Continuous (Subtype.val : WOTBall H → (H →WOT[ℂ] H)))
  have heq : {T : WOTBall H | ‖T.val.toCLM x‖ ≤ r} =
      ⋂ v : H, {T : WOTBall H | ‖inner ℂ v (T.val.toCLM x)‖ ≤ ‖v‖ * r} := by
    ext T
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h v
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    · intro h
      by_contra! hbad
      have hh := h (T.val.toCLM x)
      rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at hh
      exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left hbad (hr.trans_lt hbad))
  have hclosed : IsClosed {T : WOTBall H | ‖T.val.toCLM x‖ ≤ r} := by
    rw [heq]
    exact isClosed_iInter fun v => isClosed_le (hw x v).norm continuous_const
  convert! hclosed.isOpen_compl using 1
  ext T
  simp

private def adjointBall (T : WOTBall H) : WOTBall H :=
  ⟨star T.val, by
    change ‖ContinuousLinearMap.adjoint T.val.toCLM‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact T.property⟩

private theorem adjointBall_involutive : Function.Involutive (adjointBall (H := H)) :=
  fun T => Subtype.ext (star_star T.val)

private theorem continuous_adjointBall : Continuous (adjointBall (H := H)) := by
  apply Continuous.subtype_mk
  exact continuous_star.comp continuous_subtype_val

/-- The adjoint homeomorphism of the contraction ball. -/
def wotBallAdjoint : WOTBall H ≃ₜ WOTBall H where
  toFun := adjointBall
  invFun := adjointBall
  left_inv := adjointBall_involutive
  right_inv := adjointBall_involutive
  continuous_toFun := continuous_adjointBall
  continuous_invFun := continuous_adjointBall

/-- Density of every open norm-attainment test gives residuality of the unitary operators. -/
theorem unitary_residual_of_dense_tests [SeparableSpace H]
    (hd : ∀ (x : H) (r : ℝ), 0 ≤ r → r < ‖x‖ → Dense {t : WOTBall H | r < ‖t.val.toCLM x‖}) :
    {t : WOTBall H | t.val.toCLM ∈ unitary (Operator H)} ∈ residual (WOTBall H) := by
  classical
  let d := TopologicalSpace.denseSeq H
  let test (n : ℕ) (q : ℚ) : Set (WOTBall H) :=
    {t | (0 ≤ (q : ℝ) ∧ (q : ℝ) < ‖d n‖) → (q : ℝ) < ‖t.val.toCLM (d n)‖}
  have tests (n : ℕ) (q : ℚ) : test n q ∈ residual _ := by
    by_cases h : 0 ≤ (q : ℝ) ∧ (q : ℝ) < ‖d n‖
    · apply mem_of_superset (residual_of_dense_open (isOpen_wotBall_norm_test (d n) q h.1)
        (hd _ _ h.1 h.2))
      exact fun _ ht _ => ht
    · apply mem_of_superset (univ_mem (f := residual _))
      exact fun _ _ ht => (h ht).elim
  let isom : Set (WOTBall H) := {t | ∀ x : H, ‖t.val.toCLM x‖ = ‖x‖}
  have hIso : isom ∈ residual (WOTBall H) := by
    have hall : (⋂ n : ℕ, ⋂ q : ℚ, test n q) ∈ residual _ :=
      countable_iInter_mem.mpr fun n => countable_iInter_mem.mpr (tests n)
    apply mem_of_superset hall
    intro t ht
    have hn (n : ℕ) : ‖t.val.toCLM (d n)‖ = ‖d n‖ := by
      apply le_antisymm
      · calc ‖t.val.toCLM (d n)‖ ≤ ‖t.val.toCLM‖ * ‖d n‖ := t.val.toCLM.le_opNorm _
             _ ≤ 1 * ‖d n‖ := mul_le_mul_of_nonneg_right t.property (norm_nonneg _)
             _ = _ := one_mul _
      · by_contra! hbad
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hbad
        have memtest := mem_iInter.mp (mem_iInter.mp ht n) q
        exact (not_lt_of_ge hq1.le) (memtest ⟨(norm_nonneg _).trans hq1.le, hq2⟩)
    exact congrFun ((denseRange_denseSeq H).equalizer t.val.toCLM.continuous.norm continuous_norm
      (funext hn))
  let e : WOTBall H ≃ₜ WOTBall H := wotBallAdjoint
  have hCoiso : e ⁻¹' isom ∈ residual _ := by
    change isom ∈ Filter.map e (residual _)
    rwa [e.residual_map_eq]
  apply mem_of_superset (inter_mem hIso hCoiso)
  rintro t ⟨ht, hs⟩
  apply Unitary.mem_iff.mpr
  refine ⟨t.val.toCLM.norm_map_iff_adjoint_comp_self.mp ht, ?_⟩
  have hs' : ∀ x : H, ‖(t.val.toCLM.adjoint) x‖ = ‖x‖ := hs
  have hh := t.val.toCLM.adjoint.norm_map_iff_adjoint_comp_self.mp hs'
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
  simpa only [ContinuousLinearMap.adjoint_adjoint] using hh

end Ubiquitous
