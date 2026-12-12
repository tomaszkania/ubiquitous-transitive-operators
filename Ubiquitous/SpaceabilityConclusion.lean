import Ubiquitous.SpaceabilitySpan
import Ubiquitous.SpaceabilityTailBudget
import Ubiquitous.CommuteSpectrum
import Ubiquitous.WeakClosureCoordinates
import Ubiquitous.WeakClosureEvaluation
import Ubiquitous.Statements
import Mathlib.Topology.Algebra.Polynomial

/-! # From finite tower estimates to the spaceability conclusion

Endpoint interpolation is tested on each finite coefficient prefix. The
second-order coefficient bounds and the mixed-product estimate transfer
these tests to the convergent operator series. -/

noncomputable section

namespace Ubiquitous.Spaceability

open Polynomial Filter Set
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The polynomial associated to the first n coordinates of a coefficient vector. -/
def prefixPolynomial (b : ℕ → ℂ[X]) (a : Coefficients) (n : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range n, a i • b i

private theorem eval_prefix (b : ℕ → ℂ[X]) (a : Coefficients) (n : ℕ) (T : Operator H) :
    aeval T (prefixPolynomial b a n) = ∑ i ∈ Finset.range n, a i • aeval T (b i) := by
  simp [prefixPolynomial]

private theorem synthesis_near (A B : ℕ → Operator H) (U V : Coefficients →L[ℂ] Operator H)
    (hU : ∀ a : Coefficients, HasSum (fun i => a i • B i) (U a))
    (hV : ∀ a : Coefficients, HasSum (fun i => a i • A i) (V a))
    (hAB : ∀ s : Finset ℕ, (∑ i ∈ s, ‖B i - A i‖ ^ 2) ≤ (1/8 : ℝ)^2) : ‖U - V‖ ≤ 1/8 := by
  apply (U-V).opNorm_le_bound (by norm_num)
  intro a
  have hu := ((hU a).tendsto_sum_nat.sub (hV a).tendsto_sum_nat).norm
  have hv := ((lp.hasSum_single (p := 2) (by norm_num) a).tendsto_sum_nat.norm).const_mul (1/8:ℝ)
  exact le_of_tendsto_of_tendsto' hu hv (fun n => perturbation_bound A B (by norm_num) hAB a (Finset.range n))

private theorem synthesis_single (A : ℕ → Operator H) (V : Coefficients →L[ℂ] Operator H)
    (hV : ∀ a : Coefficients, HasSum (fun i => a i • A i) (V a)) (i : ℕ) : V (lp.single 2 i 1) = A i := by
  rw [← (hV (lp.single 2 i 1)).tsum_eq, tsum_eq_single i]
  · simp
  · intro j hj
    change ((lp.single 2 i 1 : Coefficients) j) • A j = 0
    rw [lp.single_apply_ne 2 i 1 hj,zero_smul]

private theorem coefficientNorm_le (a : Coefficients) (s : Finset ℕ) : coefficientNorm a s ≤ ‖a‖ := by
  have hsq : (coefficientNorm a s)^2 ≤ ‖a‖^2 := by
    rw [coefficientNorm_sq]
    simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) a s
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg a)).mp hsq

private theorem square_error_bound (A B : ℕ → Operator H) (e : ℕ → ℝ) (he : Summable e)
    (hsum : ∑' i, e i ≤ 1/8) (h : ∀ i, ‖B i-A i‖ ≤ e i) (s : Finset ℕ) :
    ∑ i ∈ s, ‖B i-A i‖^2 ≤ (1/8:ℝ)^2 := by
  have hfin (s : Finset ℕ) : ∑ i ∈ s, ‖B i-A i‖ ≤ 1/8 :=
    (Finset.sum_le_sum (fun i _ => h i)).trans ((he.sum_le_tsum s (fun i _ => (norm_nonneg _).trans (h i))).trans hsum)
  have hi (i) : ‖B i-A i‖ ≤ 1/8 := by simpa using hfin {i}
  calc _ ≤ ∑ i ∈ s, (1/8:ℝ)*‖B i-A i‖ := Finset.sum_le_sum (fun i _ => by
           rw [pow_two]; exact mul_le_mul_of_nonneg_right (hi i) (norm_nonneg _))
       _ = (1/8:ℝ) * ∑ i ∈ s, ‖B i-A i‖ := (Finset.mul_sum ..).symm
       _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left (hfin s) (by norm_num)

set_option maxHeartbeats 800000 in
/-- Two-sided bounds and finite tests for the model and the endpoints imply
all five assertions about the subspace in Theorem 1.1. Compactness of the
evaluation sets follows from the finite evaluation tail estimates. -/
theorem spaceability_of_finite_estimates [Nontrivial H] (T : Operator H) (hT : Transitive T)
    (hρ : spectralRadius ℂ T = 0) (b : ℕ → ℂ[X]) (hb : ∀ i, (b i).coeff 0 = 0)
    (A t E : ℕ → Operator H) (ht : Tendsto t atTop (𝓝 T))
    (hE : ∀ x, Tendsto (fun n => E n x) atTop (𝓝 x)) (hEn : ∀ n, ‖E n‖ ≤ 1)
    (hmodel : ∀ (a : ℕ → ℂ) (s : Finset ℕ), coefficientNorm a s ≤ ‖∑ i ∈ s, a i • A i‖ ∧
      ‖∑ i ∈ s, a i • A i‖ ≤ 2 * coefficientNorm a s)
    (e : ℕ → ℝ) (he : Summable e) (hsum : ∑' i, e i ≤ 1/8)
    (hpert : ∀ i, ‖aeval T (b i)-A i‖ ≤ e i)
    (hpairs : ∀ (d : Coefficients) (n : ℕ), ∃ x y : ℕ → H,
      (∀ j, ‖x j‖ = 1 ∧ ‖y j‖ ≤ ‖d‖) ∧
      (∀ j i, inner ℂ (y j) (A i (x j)) = if i ≤ n then conj (d i) else 0) ∧
      (∀ v, Tendsto (fun j => inner ℂ v (x j)) atTop (𝓝 0)) ∧
      (∀ v, Tendsto (fun j => inner ℂ v (y j)) atTop (𝓝 0)))
    (htail : ∀ x : H, ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ n (a : Coefficients), ‖a‖ = 1 → ∀ᶠ j in atTop,
        ‖(∑ i ∈ Finset.range j, a i • (aeval T (b i)) x) -
          ∑ i ∈ Finset.range n, a i • (aeval T (b i)) x‖ ≤ r n ∧
        ‖(∑ i ∈ Finset.range j, conj (a i) • (aeval T (b i)).adjoint x) -
          ∑ i ∈ Finset.range n, conj (a i) • (aeval T (b i)).adjoint x‖ ≤ r n)
    (Γ : ℕ → ℝ) (hΓ : ∀ n, 0 < Γ n)
    (hprod : ∀ i j, ‖aeval T (b i) * aeval T (b j)‖ ≤ geometricProductBudget Γ (max i j))
    (hend : ∀ a : Coefficients, ‖a‖ = 1 →
      (∀ n, ‖∑ i ∈ Finset.range n, a i • aeval T (b i)‖ ≤ 3) →
      ∃ m, 0 < m ∧ ∀ k, k = m ∨ k = m+1 →
      ∀ᶠ n in atTop, ∃ q : ℂ[X], X^2 ∣ q ∧
        secondOrderCost q 3 ≤ Γ n ∧
        ‖aeval (∑ i ∈ Finset.range n, a i • aeval T (b i)) q-E n*(t n)^k‖ ≤ 2*(1/2:ℝ)^n) :
    Claims.spaceability H := by
  let B (i : ℕ) : Operator H := aeval T (b i)
  have hAB := square_error_bound A B e he hsum hpert
  obtain ⟨U,hU,hUbound,_,hiso⟩ := exists_closed_synthesis B (by norm_num : (0:ℝ) < 1-1/8)
    (by norm_num : (0:ℝ) < 2+1/8) (perturbed_finite_bounds A B (by norm_num) hmodel hAB)
  obtain ⟨V,hV,_,_,_⟩ := exists_closed_synthesis A zero_lt_one (by norm_num : (0:ℝ) < 2)
    (fun a s => by simpa only [one_mul] using hmodel a s)
  have hc (a : Coefficients) (ha : ‖a‖ = 1) (i : ℕ) : ‖a i‖ ≤ 1 :=
    (lp.norm_apply_le_norm (by norm_num) a i).trans_eq ha
  have heval (a : Coefficients) (x : H) : HasSum (fun i => a i • B i x) (U a x) := by
    let F := ContinuousLinearMap.apply ℂ H x
    simpa [F] using F.hasSum (hU a)
  have hadj (a : Coefficients) (x : H) : HasSum (fun i => conj (a i) • (B i).adjoint x) ((U a).adjoint x) := by
    let F := ContinuousLinearMap.apply ℂ H x
    let R : Operator H →L⋆[ℂ] Operator H := ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    simpa [F,R,map_smulₛₗ] using F.hasSum (R.hasSum (hU a))
  have hclosed : @IsClosed _ (weakOperatorTopology H) (range U) := by
    apply WeakClosure.isClosed_range_of_coordinate_pairs U V (synthesis_near A B U V hU hV hAB)
    · intro x
      obtain ⟨r, hr, h⟩ := htail x
      apply WeakClosure.compact_evaluation_of_tail_bounds _ (fun i => B i x) (fun a i => a i) hc r hr
      intro n a ha
      exact le_of_tendsto (((heval a x).tendsto_sum_nat.sub_const _).norm) ((h n a ha).mono fun _ hz => hz.1)
    · intro x
      obtain ⟨r, hr, h⟩ := htail x
      apply WeakClosure.compact_evaluation_of_tail_bounds _ (fun i => (B i).adjoint x) (fun a i => conj (a i))
        (fun a ha i => by simpa using hc a ha i) r hr
      intro n a ha
      exact le_of_tendsto (((hadj a x).tendsto_sum_nat.sub_const _).norm) ((h n a ha).mono fun _ hz => hz.2)
    · simpa only [synthesis_single A V hV] using hpairs
  have hpoly (a : Coefficients) : Tendsto (fun n => aeval T (prefixPolynomial b a n)) atTop (𝓝 (U a)) := by
    simpa only [eval_prefix] using (hU a).tendsto_sum_nat
  refine ⟨U.range, hclosed, hiso, ?_, ?_, ?_⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨c,rfl⟩
    exact commute_of_polynomial_limits (prefixPolynomial b a) (prefixPolynomial b c) (hpoly a) (hpoly c)
  · rintro _ ⟨a,rfl⟩
    exact spectralRadius_eq_zero_of_polynomial_limit hρ (prefixPolynomial b a)
      (fun n => by simp [prefixPolynomial, finsetSum_coeff, hb]) (hpoly a)
  · rintro _ ⟨a,rfl⟩ hn
    have ha : a ≠ 0 := by rintro rfl; exact hn (map_zero U)
    let c : ℂ := ((‖a‖⁻¹ : ℝ) : ℂ)
    have hp := norm_pos_iff.mpr ha
    have hcn : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hp.ne')
    have hunit : ‖c • a‖ = 1 := by
      rw [norm_smul, show ‖c‖ = ‖a‖⁻¹ by rw [show c = ((‖a‖⁻¹ : ℝ) : ℂ) by rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)], inv_mul_cancel₀ hp.ne']
    let u := c • a
    have hpref (n : ℕ) : ‖∑ i ∈ Finset.range n, u i • B i‖ ≤ 3 := by
      have hcn' := (coefficientNorm_le u (Finset.range n)).trans_eq hunit
      have hh := (perturbed_finite_bounds A B (by norm_num) hmodel hAB u (Finset.range n)).2
      linarith
    obtain ⟨m,hm,hend'⟩ := hend u hunit hpref
    have hcomm (i j : ℕ) : Commute (u i • B i) (u j • B j) :=
      (((Commute.all (b i) (b j)).map (aeval T)).smul_left (u i)).smul_right (u j)
    have hproduct := scaled_product_bound B u (hc u hunit) (geometricProductBudget Γ) hprod
    have hnorm : ‖U u‖ ≤ 3 := by
      have hh := (hUbound u).2
      rw [hunit] at hh
      linarith
    have hsc : U u = c • U a := U.map_smul c a
    apply (transitive_smul_iff (U a) hcn).mp
    rw [← hsc]
    apply transitive_of_geometric_tail_interpolants _ (U u) T hT (hU u) hcomm Γ hΓ hproduct
      E t hnorm m hm _ ht hE hEn
    intro k hk
    filter_upwards [hend' k hk] with n hn
    obtain ⟨q,hq,hcost,hendq⟩ := hn
    exact ⟨q,hq,hpref n,hcost,hendq⟩

end Ubiquitous.Spaceability
