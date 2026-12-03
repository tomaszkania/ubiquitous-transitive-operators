import Ubiquitous.Ampliation
import Minimal.Limit

/-! # Canonical ampliations on the completion of a tensor tower -/

open Filter Set Topology IspMinimal
noncomputable section
namespace Ubiquitous

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  [∀ n, CompleteSpace (K n)]
  {V : ∀ n, K n →ₗᵢ[ℂ] K (n+1)} {J : ∀ n, K n →ₗᵢ[ℂ] H}

theorem dense_stages (hJ : IsEmbed V J) : Dense (⋃ n, range (J n)) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hJ.dense x (ε/2) (half_pos hε)
  obtain ⟨v,hv⟩ := hN N le_rfl
  exact ⟨J N v,mem_iUnion.mpr ⟨N,⟨v,rfl⟩⟩,by simpa [dist_eq_norm] using hv.trans_lt (half_lt_self hε)⟩

/-- A compatible, uniformly bounded family of finite-level actions extends to
the completion, with exact agreement on every level. -/
theorem exists_coherent_ampliation (hJ : IsEmbed V J) (A : ∀ n, Operator (K n))
    (hA : ∀ n v, A (n+1) (V n v) = V n (A n v)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n, ‖A n‖ ≤ C) :
    ∃ B : Operator H, ‖B‖ ≤ C ∧ ∀ n v, B (J n v) = J n (A n v) := by
  let D (n : ℕ) := (J n).toContinuousLinearMap.comp ((A n).comp (adj (J n)))
  have hbD (n : ℕ) : ‖D n‖ ≤ C := by
    apply (D n).opNorm_le_bound hC
    intro x
    change ‖J n (A n (adj (J n) x))‖ ≤ C*‖x‖
    rw [(J n).norm_map]
    exact ((A n).le_of_opNorm_le (hb n) _).trans (mul_le_mul_of_nonneg_left (norm_adj_le _ _) hC)
  have he (k n : ℕ) (h : k ≤ n) (v : K k) :
      ∃ w : K n, J n w = J k v ∧ J n (A n w) = J k (A k v) := by
    induction n, h using Nat.le_induction with
    | base => exact ⟨v,rfl,rfl⟩
    | succ n _ ih =>
      obtain ⟨w,hw,ha⟩ := ih
      exact ⟨V n w,(hJ.comp n w).trans hw,by rw [hA,hJ.comp,ha]⟩
  have hag (k n : ℕ) (h : k ≤ n) (v : K k) : D n (J k v) = J k (A k v) := by
    obtain ⟨w,hw,ha⟩ := he k n h v
    change J n (A n (adj (J n) (J k v))) = _
    rw [← hw,adj_J,ha]
  obtain ⟨B,hB,hlim⟩ := exists_strong_limit_of_stable D hC hbD (dense_stages hJ) (by
    intro y hy
    obtain ⟨k,v,rfl⟩ := mem_iUnion.mp hy
    exact ⟨k,fun n hn => (hag k n hn v).trans (hag k k le_rfl v).symm⟩)
  refine ⟨B,hB,fun k v => tendsto_nhds_unique (hlim _) ?_⟩
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono (fun n hn => (hag k n hn v).symm))

/-- Discarding finitely many levels preserves the dense inductive limit. -/
theorem isEmbed_tail (hJ : IsEmbed V J) (b : ℕ) :
    IsEmbed (K := fun n => K (b+n)) (fun n => V (b+n)) (fun n => J (b+n)) where
  comp n := hJ.comp (b+n)
  dense x δ hδ := by
    obtain ⟨N,hN⟩ := hJ.dense x δ hδ
    exact ⟨N,fun n hn => hN (b+n) (by omega)⟩

end Ubiquitous
