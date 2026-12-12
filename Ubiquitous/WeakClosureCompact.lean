import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! # Uniform estimates on compact evaluation sets

A bounded weakly null sequence tends uniformly to zero when paired with a norm-compact
set.  This converts compactness of the evaluation maps in the proof of Theorem 1.1 into
the vanishing mixed terms required for the exact-factorisation argument. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace Ubiquitous.WeakClosure

/-- The uniform-on-compact part of the mixed-term estimate. The inner product is
linear in the second variable in mathlib. -/
theorem eventually_small_inner_on_compact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {K : Set H} (hK : IsCompact K) (w : ℕ → H)
    {B : ℝ} (hb : ∀ n, ‖w n‖ ≤ B) (hw : ∀ x : H, Tendsto (fun n => ⟪x,w n⟫_ℂ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ K, ‖⟪z,w n⟫_ℂ‖ ≤ ε := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  let r := ε / (2 * (B+1))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨t, _, hfinite, hcover⟩ := hK.finite_cover_balls hr
  have ht : ∀ᶠ n in atTop, ∀ x ∈ t, ‖⟪x,w n⟫_ℂ‖ < ε/2 := by
    apply (eventually_all_finite hfinite).mpr
    intro x _
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp (hw x) (ε/2) (by positivity))
  filter_upwards [ht] with n hn
  intro z hz
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hcover hz)
  obtain ⟨hx', hzx⟩ := mem_iUnion.mp hx
  have hd : ‖z-x‖ ≤ r := by
    have hdist := Metric.mem_ball.mp hzx
    rw [dist_eq_norm] at hdist
    exact hdist.le
  have hhalf : r*B ≤ ε/2 := by
    calc
      _ ≤ r * (B+1) := by gcongr; linarith
      _ = ε/2 := by dsimp [r]; field_simp
  calc
    _ = ‖⟪z-x,w n⟫_ℂ + ⟪x,w n⟫_ℂ‖ := by rw [inner_sub_left, sub_add_cancel]
    _ ≤ ‖⟪z-x,w n⟫_ℂ‖ + ‖⟪x,w n⟫_ℂ‖ := norm_add_le _ _
    _ ≤ (r*B) + ε/2 := add_le_add ((norm_inner_le_norm _ _).trans
        (mul_le_mul hd (hb n) (norm_nonneg _) hr.le)) (hn x hx').le
    _ ≤ ε := by linarith

/-- Uniform compact testing controls the *operator norm* of continuous linear forms,
not only their pointwise values. -/
theorem tendsto_zero_of_compact_inner_tests {H M : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup M] [NormedSpace ℂ M]
    {K : Set H} (hK : IsCompact K) (w : ℕ → H) {B : ℝ} (hb : ∀ n, ‖w n‖ ≤ B)
    (hw : ∀ x : H, Tendsto (fun n => ⟪x,w n⟫_ℂ) atTop (𝓝 0))
    (forms : ℕ → (M →L[ℂ] ℂ))
    (htest : ∀ n m, ‖m‖ = 1 → ∃ z ∈ K, ‖forms n m‖ ≤ ‖⟪z,w n⟫_ℂ‖) :
    Tendsto forms atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_small_inner_on_compact hK w hb hw (half_pos hε)] with n hn
  rw [dist_zero_right]
  apply lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le ?_) (half_lt_self hε)
  intro m hm
  obtain ⟨z,hz,hbound⟩ := htest n m hm
  exact hbound.trans (hn z hz)

end Ubiquitous.WeakClosure
