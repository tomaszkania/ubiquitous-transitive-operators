import Ubiquitous.AdaptiveSchedule
import Ubiquitous.HistoryAmpliation
import Ubiquitous.SpaceabilityStageTransfer
import Ubiquitous.SpaceabilitySpan

/-! # Endpoint tests for the polynomials selected by the executed schedule -/

noncomputable section
open Filter Finset Polynomial IspMinimal
open scoped BigOperators Topology Polynomial NNReal
namespace Ubiquitous.Spaceability.Scheduled

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
  {J : ∀ n, policy.tower.K n →ₗᵢ[ℂ] V} (hJ : IsEmbed policy.tower.V J) (T : Operator V)
  (hT : ‖T‖ ≤ 1) (hnear : ∀ n, ‖T-policy.amplifications.hat hJ n (L n).T‖ ≤ 2*(L (n+1)).τ)

include hT hnear

private theorem selected_endpoint_test (a : Coefficients) (ha : ∀ i, ‖a i‖≤1)
    (hP : ∀ n, ‖∑ i ∈ range n, a i • aeval T (powerPolynomial i)‖ ≤ 3)
    (n : ℕ) (j : Fin n) (b : Bool) (hel : (requests (H n) (j,b)).eligible)
    (hpar : (fun i : Fin n => a i) ∈ coefficientParameters j (requests (H n) (j,b)).threshold) :
    let k := if b then exponent (L (j.val+1))+2 else exponent (L (j.val+1))+1
    ∃ Q : ℂ[X], X^2 ∣ Q ∧ secondOrderCost Q 3 ≤ Γ (n+1) ∧
      ‖aeval (∑ i ∈ range (n+1), a i • aeval T (powerPolynomial i)) Q -
        policy.endpointProjection hJ (n+1)*(policy.oldOperator hJ (n+1))^k‖ ≤ 2*(1/2:ℝ)^(n+1) := by
  let C := policy.coordinates n
  let r := requests (H n) (j,b)
  let aa := fun i : Fin n => a i
  let Q := r.interpolant (C.ε : ℂ) aa
  let p := X^(r.m r.j+1)*r.target
  let k := if b then exponent (L (j.val+1))+2 else exponent (L (j.val+1))+1
  let w := fun i : ℕ => a i / (normaliser (L (i+1)) : ℂ)
  let m := fun i : ℕ => exponent (L (i+1))
  let S := C.S
  let Φ := policy.coordinateHat hJ n
  let δ := (1/2:ℝ)^(n+1)
  have hQ : X^2 ∣ Q := r.interpolant_sq_dvd hel _ _
  have hQΓ : firstOrderCost Q 4 ≤ Γ (n+1) := selected_cost n (j,b) aa hpar
  have heval (i : ℕ) : a i • aeval T (powerPolynomial i) = w i • T^(m i) := by
    rw [powerPolynomial_apply,smul_smul]; rfl
  have hpref (h : ℕ) : (∑ i ∈ range h, a i • aeval T (powerPolynomial i)) = powerPrefix w m h T := by
    simp only [heval,powerPrefix]
  let τ : ℝ≥0 := ⟨(L (n+1)).τ, (L (n+1)).τ_pos.le⟩
  have hτ : τ ≤ 1 := by
    change (L (n+1)).τ ≤ 1
    linarith [(L (n+1)).norm_T,norm_nonneg (L (n+1)).T]
  letI : Nontrivial (L n).K := Module.nontrivial_of_finrank_pos (R := ℂ)
    (by rw [(L n).block.finrank_eq]; exact (L n).one_le_q)
  have hlocal := r.plan.estimate hel (L n).K (L n).T (L n).block.pow_eq_zero
    (by linarith [(L n).norm_T,(L n).τ_pos]) C.d (by have := C.two_le_d; omega)
    τ hτ C.u C.multipliers C.S C.norm_coordinate_operator_le C.dist_le
    (C.ε : ℂ) (by exact_mod_cast C.pos.ne') C.power_eq aa hpar
  have hlocal' : ‖aeval (aeval S (∑ i : Fin n, monomial (r.m i) (aa i/r.c i))) Q -
      sepOp C.d (aeval (L n).T p) (aeval (L n).T p)‖ ≤ (r.plan.constant:ℝ)*(L (n+1)).τ := hlocal
  have hterms : (∑ i : Fin n, monomial (r.m i) (aa i/r.c i)) =
      ∑ i : Fin n, monomial (m i) (w i) := by simp [r,w,m,aa]
  rw [hterms] at hlocal'
  have hf := hlocal'.trans (selected_interpolation_error n (j,b))
  have hΦ (A) : ‖Φ A‖ ≤ ‖A‖ := (policy.norm_coordinateHat hJ n A).le
  have hm (i : ℕ) (_ : i≤n) : (L (n+1)).q ≤ m i+m n := by
    have hh := policy.top_exponent_pos i
    change (L (n+1)).q ≤ ((L (i+1)).q-1)+((L (n+1)).q-1)
    change 0 < (L (i+1)).q-1 at hh
    omega
  have hsl : prefixSlope w m (n+1) ≤ beta (H (n+1)) := prefix_slope_le a ha (n+1)
  have hdist : ‖T-Φ S‖ ≤ 2*(L (n+1+1)).τ := by
    change ‖T-policy.coordinateHat hJ n C.S‖ ≤ _
    rw [policy.coordinateHat_new]
    exact hnear _
  have htrack : Γ (n+1)*prefixSlope w m (n+1)*‖T-Φ S‖ ≤ δ := by
    apply le_trans _ (prefix_tolerance (n+1))
    apply mul_le_mul (mul_le_mul_of_nonneg_left hsl (zero_le_one.trans (Γ_one_le _))) hdist (norm_nonneg _)
    apply mul_nonneg (zero_le_one.trans (Γ_one_le _))
    unfold beta
    exact sum_nonneg (fun i _ => div_nonneg (Nat.cast_nonneg _) (normaliser_pos _).le)
  have htest := transfer_amplified_finite_prefix Φ hΦ m w n (L (n+1)).q T S _ hT C.norm_coordinate_operator_le
    C.coordinate_operator_nilpotent hm Q hQ (Γ_one_le _) (show δ ≤ 1 from pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)) hQΓ
    ((hpref (n+1)) ▸ hP (n+1)) htrack hf
  have hp : p = X^k := by
    change X^(r.m j+1)*r.target = X^k
    rw [target_power]
    cases b <;> rfl
  have htarget : Φ (sepOp C.d (aeval (L n).T p) (aeval (L n).T p)) =
      policy.endpointProjection hJ (n+1)*(policy.oldOperator hJ (n+1))^k := by
    rw [sepOp_eq_endpointProjection_mul_lift C.d (by have := C.two_le_d; omega), map_mul,
      ← aeval_lift, ← aeval_algHom_apply Φ, hp, map_pow, aeval_X]
    change policy.coordinateHat hJ n _ * (policy.coordinateHat hJ n (lift C.d (L n).T))^k = _
    rw [policy.coordinateHat_endpoint,policy.coordinateHat_old] <;> rfl
  refine ⟨Q,hQ,htest.1,?_⟩
  rw [hpref,← htarget]
  exact htest.2

/-- The endpoint tests for every normalised coefficient sequence, with the
same actual tower, projections, monomials and post-step budgets. -/
theorem scheduled_endpoint_tests (a : Coefficients) (ha : ‖a‖=1)
    (hP : ∀ n, ‖∑ i ∈ range n, a i • aeval T (powerPolynomial i)‖ ≤ 3) :
    ∃ m, 0<m ∧ ∀ k, k=m ∨ k=m+1 → ∀ᶠ n in atTop,
      ∃ q : ℂ[X], X^2 ∣ q ∧ secondOrderCost q 3 ≤ Γ n ∧
        ‖aeval (∑ i ∈ range n, a i • aeval T (powerPolynomial i)) q -
          policy.endpointProjection hJ n*(policy.oldOperator hJ n)^k‖ ≤ 2*(1/2:ℝ)^n := by
  classical
  have hb (i : ℕ) : ‖a i‖≤1 := (lp.norm_apply_le_norm (by norm_num) a i).trans_eq ha
  have hn : ∃ i, a i≠0 := by
    by_contra! hz
    have h : a=0 := by ext i; exact hz i
    simpa [h] using ha
  obtain ⟨i,_,hi⟩ := eventual_requests a hn hb
  refine ⟨exponent (L (i+1))+1, by omega,?_⟩
  intro k hk
  have hb' : ∃ b : Bool, k = if b then exponent (L (i+1))+2 else exponent (L (i+1))+1 := by
    rcases hk with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨b,hb'⟩ := hb'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hi
  apply eventually_atTop.mpr
  refine ⟨N+1,fun s hs => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
  obtain ⟨j,hj,hvalid⟩ := hN n (by omega)
  obtain ⟨he,hp⟩ := hvalid b
  have h := selected_endpoint_test hJ T hT hnear a hb hP n j b he hp
  simpa only [hb',hj] using h

end Ubiquitous.Spaceability.Scheduled
