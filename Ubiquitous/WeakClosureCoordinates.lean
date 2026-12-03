import Ubiquitous.WeakClosureCriteria
import Ubiquitous.SpaceabilitySpan

/-! # From finite coordinate witnesses to global weak operator closedness

Agreement on the coordinate vectors determines each functional on the Hilbert
parameter. Its Riesz vector may be cut off with arbitrarily small error.
-/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace Ubiquitous.WeakClosure
open Spaceability (Coefficients)

private theorem eq_of_single (f g : Coefficients →L[ℂ] ℂ)
    (h : ∀ i, f (lp.single 2 i 1) = g (lp.single 2 i 1)) : f = g := by
  ext a
  have ha := lp.hasSum_single (p := 2) (by simp) a
  have eq (i : ℕ) : f (lp.single 2 i (a i)) = g (lp.single 2 i (a i)) := by
    have e : lp.single 2 i (a i) = a i • (lp.single 2 i 1 : Coefficients) := by
      rw [← lp.single_smul]; simp
    rw [e, f.map_smul, g.map_smul, h]
  exact ((f.hasSum ha).congr_fun (fun i => (eq i).symm)).unique
    (g.hasSum ha)

private def truncation (a : Coefficients) (n : ℕ) : Coefficients :=
  ∑ i ∈ Finset.range (n+1), lp.single 2 i (a i)

private theorem truncation_apply (a : Coefficients) (n i : ℕ) :
    truncation a n i = if i ≤ n then a i else 0 := by
  unfold truncation
  rw [lp.coeFn_sum, Finset.sum_apply]
  simpa only [lp.coeFn_single, Finset.mem_range, Nat.lt_succ_iff] using
    Finset.sum_pi_single i (fun j => a j) (Finset.range (n+1))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Compact evaluations and weakly null witnesses for the finitely supported
coordinate functionals imply global WOT-closedness after a small perturbation.
The witnesses are required only on the countable family of model arrows. -/
theorem isClosed_range_of_coordinate_pairs (U V : Coefficients →L[ℂ] Operator H)
    (hnear : ‖U-V‖ ≤ 1/8)
    (heval : ∀ x : H, ∃ K : Set H, IsCompact K ∧ ∀ m : Coefficients, ‖m‖ = 1 → U m x ∈ K)
    (hadj : ∀ y : H, ∃ K : Set H, IsCompact K ∧ ∀ m : Coefficients, ‖m‖ = 1 → (U m).adjoint y ∈ K)
    (hfinite : ∀ (d : Coefficients) (n : ℕ), ∃ x y : ℕ → H,
      (∀ k, ‖x k‖ = 1 ∧ ‖y k‖ ≤ ‖d‖) ∧
      (∀ k i, ⟪y k,V (lp.single 2 i 1) (x k)⟫_ℂ = if i ≤ n then conj (d i) else 0) ∧
      (∀ v, Tendsto (fun k => ⟪v,x k⟫_ℂ) atTop (𝓝 0)) ∧
      (∀ v, Tendsto (fun k => ⟪v,y k⟫_ℂ) atTop (𝓝 0))) :
    @IsClosed (Operator H) (weakOperatorTopology H) (range U) := by
  apply isClosed_range_of_model_pairs U V hnear heval hadj
  intro φ hφ
  let R := InnerProductSpace.toDual ℂ Coefficients
  let d := R.symm φ
  have hR : R d = φ := R.apply_symm_apply _
  have hn : ‖d‖ = ‖φ‖ := R.symm.norm_map _
  have ht : Tendsto (truncation d) atTop (𝓝 d) :=
    (lp.hasSum_single (p := 2) (by simp) d).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have he := (Metric.tendsto_atTop.mp ht (‖φ‖/8) (by have := norm_pos_iff.mpr hφ; positivity))
  obtain ⟨n,hhh⟩ := he
  have hclose : ‖truncation d n - d‖ ≤ ‖φ‖/8 := by simpa only [dist_eq_norm] using (hhh n le_rfl).le
  obtain ⟨x,y,hb,hxy,hx,hy⟩ := hfinite d n
  let r := Real.sqrt ‖φ‖
  have hr : 0 < r := Real.sqrt_pos.mpr (norm_pos_iff.mpr hφ)
  have hrsq : r*r = ‖φ‖ := Real.mul_self_sqrt (norm_nonneg _)
  let a : ℂ := r
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hanorm : ‖a‖ = r := by simp [a, abs_of_pos hr]
  refine ⟨fun k => a • x k, fun k => a⁻¹ • y k, ?_, ?_, ?_⟩
  · intro k
    have hrep : coefficient V (a • x k) (a⁻¹ • y k) = R (truncation d n) := by
      apply eq_of_single
      intro i
      change ⟪a⁻¹ • y k, V (lp.single 2 i 1) (a • x k)⟫_ℂ =
        ⟪truncation d n, lp.single 2 i 1⟫_ℂ
      rw [map_smul, inner_smul_left, inner_smul_right, lp.inner_single_right,
        RCLike.inner_apply', truncation_apply, hxy]
      have hstar : conj a = a := by simp [a]
      simp only [map_inv₀, hstar, ← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_one]
      by_cases hi : i ≤ n <;> simp [hi]
    refine ⟨by rw [norm_smul, hanorm, (hb k).1, mul_one], ?_, ?_⟩
    · rw [norm_smul, norm_inv, hanorm]
      calc
        r⁻¹ * ‖y k‖ ≤ r⁻¹ * ‖d‖ := mul_le_mul_of_nonneg_left (hb k).2 (inv_nonneg.mpr hr.le)
        _ = r := by rw [hn, ← hrsq, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    · calc
        _ = ‖truncation d n - d‖ := by rw [hrep, ← hR, ← R.map_sub, R.norm_map]
        _ ≤ _ := hclose
  · intro v
    simpa [inner_smul_right] using (hx v).const_mul a
  · intro v
    simpa [inner_smul_right] using (hy v).const_mul a⁻¹

end Ubiquitous.WeakClosure
