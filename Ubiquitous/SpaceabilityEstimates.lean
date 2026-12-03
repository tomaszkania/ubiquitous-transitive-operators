import Ubiquitous.Spaceability
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.GCongr

/-! # Norm estimates and limits in the spaceability argument -/

noncomputable section

namespace Ubiquitous.Spaceability

open Polynomial Filter
open scoped Polynomial Topology

/-- The factorisation of the auxiliary endpoint variable is valid in a
noncommutative algebra, since evaluations at a single element commute. -/
theorem extract_endpoint_variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (S y : A) (m l : ℕ) (ε : K) (hε : ε ≠ 0) (hS : S^(m*l) = ε • y) (h : K[X]) :
    ε⁻¹ • (aeval S (X^m*h))^l = y * (aeval S h)^l := by
  have hcomm : Commute (S^m) (aeval S h) := by
    have H := (Commute.all (X ^ m : K[X]) h).map (aeval S)
    simpa using H
  rw [map_mul, map_pow, aeval_X, hcomm.mul_pow, ← pow_mul, hS, smul_mul_assoc, smul_smul,
    inv_mul_cancel₀ hε, one_smul]

/-- The interpolation equality transfers from polynomial congruences to
actual evaluation at any nilpotent operator (or element of an algebra). -/
theorem finite_nilpotent_interpolation {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (t : A) (m l d : ℕ) (ht : t^d=0) (hm : m%2=1) (hd : m+1≤d)
    (h p : K[X]) (hh : h.eval 0 ≠ 0) (hp : X^(m+1) ∣ p) :
    ∃ (cs : List K), cs.length = d-(m+1) ∧
      aeval t p = aeval t (endpointJet m (X^m*h) (X*h^l) (m+1) cs) ∧
      aeval t p = aeval t (endpointJet m (X^m*h) (-(X*h^l)) (m+1) cs) := by
  obtain ⟨cs, tail, hlen, hplus, hminus⟩ := finite_endpoint_interpolation m l d hm hd h p hh hp
  refine ⟨cs, hlen, ?_, ?_⟩
  · simpa [ht] using congrArg (aeval t) hplus
  · simpa [ht] using congrArg (aeval t) hminus

/-- A second-order polynomial test needs only the two mixed products of
the discrepancy; no bound on its rate of norm convergence is required. -/
theorem mixed_power_estimate {A : Type*} [NormedRing A] [NormOneClass A]
    (U S : A) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hU : ‖U‖ ≤ C) (hS : ‖S‖ ≤ C)
    (hleft : ‖(U-S)*U‖ ≤ D) (hright : ‖S*(U-S)‖ ≤ D) (n : ℕ) :
    ‖U^(n+2)-S^(n+2)‖ ≤ ((n:ℝ)+2)*C^n*D := by
  induction n with
  | zero =>
    have he : U^2-S^2=(U-S)*U+S*(U-S) := by noncomm_ring
    simpa using calc
      ‖U^2-S^2‖ ≤ ‖(U-S)*U‖+‖S*(U-S)‖ := by rw [he]; apply norm_add_le
      _ ≤ 2*D := by linarith
  | succ n ih =>
    have he : U^(n+1+2)-S^(n+1+2) =
        (U^(n+2)-S^(n+2))*U+S^(n+1)*(S*(U-S)) := by
      rw [show n+1+2=n+2+1 by omega, pow_succ U, pow_succ S,
        show S^(n+2)=S^(n+1)*S from pow_succ _ _]
      noncomm_ring
    calc
      ‖U^(n+1+2)-S^(n+1+2)‖ ≤ ‖U^(n+2)-S^(n+2)‖*‖U‖+‖S^(n+1)‖*‖S*(U-S)‖ := by
        rw [he]; exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (((n:ℝ)+2)*C^n*D)*C+C^(n+1)*D := by
        apply add_le_add
        · exact mul_le_mul ih hU (norm_nonneg _) (by positivity)
        · exact mul_le_mul ((norm_pow_le S _).trans (pow_le_pow_left₀ (norm_nonneg S) hS _))
            hright (norm_nonneg _) (pow_nonneg hC _)
      _ = ((n.succ : ℝ)+2)*C^n.succ*D := by push_cast; rw [pow_succ]; ring

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A polynomial sequence approximating an endpoint compression in norm
converges strongly as soon as the endpoint projections tend strongly to the
identity and the compressed operators converge in norm. -/
theorem strongPolynomialLimit_of_endpoint_compressions (U B : Operator H)
    (q : ℕ → ℂ[X]) (E V : ℕ → Operator H)
    (hsmall : Tendsto (fun n => aeval U (q n) - E n * V n) atTop (𝓝 0))
    (hV : Tendsto V atTop (𝓝 B)) (hE : ∀ x, Tendsto (fun n => E n x) atTop (𝓝 x))
    (hbound : ∀ n, ‖E n‖ ≤ 1) : StrongPolynomialLimit U B := by
  refine ⟨q, fun x => ?_⟩
  have heval := (ContinuousLinearMap.apply ℂ H x).continuous
  have hs : Tendsto (fun n => (aeval U (q n) - E n * V n) x) atTop (𝓝 0) := by
    exact (heval.tendsto 0).comp hsmall
  have hv : Tendsto (fun n => V n x - B x) atTop (𝓝 0) := by
    simpa using ((heval.tendsto B).comp hV).sub_const (B x)
  have hEV : Tendsto (fun n => E n (V n x-B x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ‖V n x - B x‖) (fun n => ?_) ?_
    · exact ((E n).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg (V n x - B x)))
    · simpa using hv.norm
  have h := (hs.add hEV).add (hE (B x))
  convert h using 1
  · funext n
    simp only [sub_apply, mul_apply_eq_comp, map_sub]
    abel
  · simp

end Ubiquitous.Spaceability
