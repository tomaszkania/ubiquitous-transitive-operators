import Ubiquitous.Basic
import Mathlib.Analysis.Normed.Operator.Completeness

/-! # Extending coherent operators from finite levels
Uniformly bounded operators that stabilise on a dense union have a unique
strong limit. Norm estimates on that union pass to the ambient Hilbert space.
-/

open Filter Set Topology
noncomputable section
namespace Ubiquitous
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- A uniformly bounded sequence which stabilises on a dense set has a
bounded strong limit. The limit has the same bound. -/
theorem exists_strong_limit_of_stable (D : ℕ → Operator H) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n, ‖D n‖ ≤ C) {s : Set H} (hs : Dense s)
    (hst : ∀ y ∈ s, ∃ N, ∀ n ≥ N, D n y = D N y) :
    ∃ B : Operator H, ‖B‖ ≤ C ∧ ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (B x)) := by
  have hc (x : H) : CauchySeq (fun n => D n x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hc1 : 0 < 2*(C+1) := by linarith
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hs x) (ε/(2*(C+1))) (div_pos hε hc1)
    obtain ⟨N,hN⟩ := hst y hy
    refine ⟨N,fun m hm n hn => ?_⟩
    have hdist (k : ℕ) : dist (D k x) (D k y) ≤ C*dist x y := by
      simpa only [dist_eq_norm, ← map_sub] using (D k).le_of_opNorm_le (hb k) (x-y)
    have h := dist_triangle (D m x) (D m y) (D n x)
    rw [hN m hm, ← hN n hn, dist_comm (D n y) (D n x)] at h
    have hδ := (lt_div_iff₀ hc1).mp hxy
    have hdm := hdist m
    rw [hN m hm, ← hN n hn] at hdm
    nlinarith [hdist n, dist_nonneg (x := x) (y := y)]
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hc x)
  have bounded : Bornology.IsBounded (range D) :=
    isBounded_iff_forall_norm_le.mpr ⟨C,fun _ ⟨n,he⟩ => he ▸ hb n⟩
  let B := ContinuousLinearMap.ofTendstoOfBoundedRange f D (tendsto_pi_nhds.mpr hf) bounded
  refine ⟨B,B.opNorm_le_bound hC (fun x => ?_),hf⟩
  exact le_of_tendsto (hf x).norm (Eventually.of_forall (fun n => (D n).le_of_opNorm_le (hb n) x))

/-- A uniform amalgamation estimate on a dense union bounds the global operator norm. -/
theorem norm_sub_le_of_dense_tests {s : Set H} (hs : Dense s) (T B : Operator H)
    {r : ℝ} (hr : 0 ≤ r) (ht : ∀ x ∈ s, ‖T x-B x‖ ≤ r*‖x‖) : ‖T-B‖ ≤ r := by
  apply (T-B).opNorm_le_bound hr
  let C := {x : H | ‖T x-B x‖ ≤ r*‖x‖}
  have hclosed : IsClosed C := isClosed_le (T.continuous.sub B.continuous).norm
    (continuous_const.mul continuous_norm)
  exact fun x => hclosed.closure_subset_iff.mpr ht (hs x)
end Ubiquitous
