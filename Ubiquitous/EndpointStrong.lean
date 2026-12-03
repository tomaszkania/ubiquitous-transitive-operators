import Ubiquitous.Basic

/-! # Strong convergence of the two-endpoint projections -/

noncomputable section
open Filter Topology
namespace Ubiquitous
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Unit-norm endpoint projections fix the previous level. Density of the
increasing family of levels gives strong convergence to the identity. -/
theorem strong_identity_of_fixed_stages {K : ℕ → Type*} (J : ∀ n, K n → H)
    (hd : ∀ x : H, ∀ δ : ℝ, 0 < δ → ∃ N, ∀ n ≥ N, ∃ v, ‖x-J n v‖ ≤ δ)
    (P : ℕ → Operator H) (hp : ∀ n, ‖P n‖ ≤ 1)
    (hfix : ∀ n v, P n (J n v) = J n v) :
    ∀ x : H, Tendsto (fun n => P n x) atTop (𝓝 x) := by
  intro x
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hd x (ε/3) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨v,hv⟩ := hN n hn
  rw [dist_eq_norm]
  have h1 : ‖P n x - P n (J n v)‖ ≤ ‖x-J n v‖ := by
    simpa [← map_sub] using (P n).le_of_opNorm_le (hp n) (x-J n v)
  rw [hfix n v] at h1
  have h2 := norm_add_le (P n x-J n v) (J n v-x)
  rw [sub_add_sub_cancel, norm_sub_rev (J n v) x] at h2
  linarith

end Ubiquitous
