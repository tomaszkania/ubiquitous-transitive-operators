import Ubiquitous.Canonical
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Operator-norm tracking of the transitive limit -/

open Filter Topology IspMinimal
noncomputable section
namespace Ubiquitous

/-- Operator norm control on the complete Hilbert space, with the original
tower's transitivity conclusion. Each finite operator acts on the whole
space by its canonical ampliation. -/
theorem norm_tracked_limit (a : Tower) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : ∀ n, a.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed a.V J) (L : Ampliations a.V)
    (hstep : ∀ n, ‖a.T (n+1)-L.up n (a.T n)‖ ≤ a.τ (n+1)) :
    ∃ T : Operator H, ‖T‖ ≤ 1 ∧ a.IsLimit J T ∧ Transitive T ∧
      ∀ n, ‖T - L.hat hJ n (a.T n)‖ ≤ 2*a.τ (n+1) := by
  let B (n : ℕ) := L.hat hJ n (a.T n)
  have step (n : ℕ) : ‖B (n+1)-B n‖ ≤ a.τ (n+1) := by
    change ‖L.hat hJ (n+1) _ - L.hat hJ n _‖ ≤ _
    rw [← L.hat_up hJ n]
    exact (L.hat_dist_le hJ _ _ _).trans (hstep n)
  have dist' (n : ℕ) : dist (B n) (B (n+1)) ≤ 1*(1/2:ℝ)^n := by
    rw [dist_comm,dist_eq_norm,one_mul]
    exact (step n).trans ((a.τ_half n).trans ((half_le_self (a.τ_pos n).le).trans (a.τ_le_pow n)))
  obtain ⟨T,hT⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) 1 (by norm_num) dist')
  have tail (n m : ℕ) (hm : n ≤ m) :
      ‖B m - B n‖ ≤ 2*a.τ (n+1)-2*a.τ (m+1) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have h := norm_add_le (B (m+1)-B m) (B m-B n)
      rw [sub_add_sub_cancel] at h
      linarith [step m, a.τ_half (m+1)]
  have track (n : ℕ) : ‖T-B n‖ ≤ 2*a.τ (n+1) := by
    apply le_of_tendsto (hT.sub tendsto_const_nhds).norm
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (tail n m hm).trans (sub_le_self _ (by have := a.τ_pos (m+1); positivity))
  have hnorm : ‖T‖ ≤ 1 := le_of_tendsto hT.norm (Eventually.of_forall fun n =>
    (L.exists_hat hJ n (a.T n)).choose_spec.1.trans (a.norm_T_le_one n))
  have hlim := a.isLimit_of_inter J hJ T hnorm (fun n v => by
    have act := L.hat_action hJ (a.T n) (le_refl n) v
    rw [L.iter_same] at act
    calc ‖T (J n v) - J n (a.T n v)‖ = ‖(T-B n) (J n v)‖ := by rw [← act]; rfl
         _ ≤ 2*a.τ (n+1)*‖J n v‖ := (T-B n).le_of_opNorm_le (track n) _
         _ = _ := by rw [(J n).norm_map])
  exact ⟨T,hnorm,hlim,fun M hM hi => a.no_invariant_subspace J hJ T hlim M hM (fun _ hx => hi hx),track⟩

end Ubiquitous
