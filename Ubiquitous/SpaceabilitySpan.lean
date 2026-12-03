import Ubiquitous.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

/-!
# The closed Hilbertian span of the perturbed top powers

This module passes from the finite two-sided estimate for the model operators
and a square-summable norm perturbation to the actual infinite synthesis map.
Its target may be any complex Banach space, in particular the Banach algebra
of bounded operators on a Hilbert space.
-/

noncomputable section

namespace Ubiquitous.Spaceability

open Filter Set
open scoped ENNReal NNReal Topology

abbrev Coefficients := lp (fun _ : ℕ => ℂ) 2

/-- The Euclidean norm of a finite coefficient family, written as an `lp` norm. -/
def coefficientNorm (a : ℕ → ℂ) (s : Finset ℕ) : ℝ :=
  ‖∑ i ∈ s, lp.single (E := fun _ : ℕ => ℂ) 2 i (a i)‖

theorem coefficientNorm_sq (a : ℕ → ℂ) (s : Finset ℕ) :
    coefficientNorm a s ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have h := lp.norm_sum_single (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num) a s
  simpa [coefficientNorm] using h

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The finite Cauchy--Schwarz estimate for the error in the model sequence. -/
theorem perturbation_bound (A B : ℕ → Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hAB : ∀ s : Finset ℕ, (∑ i ∈ s, ‖B i - A i‖ ^ 2) ≤ δ^2)
    (a : ℕ → ℂ) (s : Finset ℕ) :
    ‖(∑ i ∈ s, a i • B i) - ∑ i ∈ s, a i • A i‖ ≤ δ * coefficientNorm a s := by
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  calc
    ‖∑ i ∈ s, a i • (B i - A i)‖ ≤ ∑ i ∈ s, ‖a i • (B i - A i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖a i‖ * ‖B i - A i‖ := by simp [norm_smul]
    _ ≤ δ * coefficientNorm a s := by
      have hs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖B i - A i‖)
      rw [← coefficientNorm_sq] at hs
      have hs' := hs.trans (mul_le_mul_of_nonneg_left (hAB s) (sq_nonneg _))
      have hn : 0 ≤ coefficientNorm a s := norm_nonneg _
      nlinarith [mul_nonneg hδ hn, sq_nonneg ((∑ i ∈ s, ‖a i‖ * ‖B i - A i‖) - δ * coefficientNorm a s)]

/-- The finite estimates survive a sufficiently small square-summable
perturbation, with the constants printed in the paper. -/
theorem perturbed_finite_bounds (A B : ℕ → Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmodel : ∀ (a : ℕ → ℂ) (s : Finset ℕ), coefficientNorm a s ≤ ‖∑ i ∈ s, a i • A i‖ ∧
      ‖∑ i ∈ s, a i • A i‖ ≤ 2 * coefficientNorm a s)
    (hAB : ∀ s : Finset ℕ, (∑ i ∈ s, ‖B i - A i‖ ^ 2) ≤ δ^2)
    (a : ℕ → ℂ) (s : Finset ℕ) :
    (1-δ)*coefficientNorm a s ≤ ‖∑ i ∈ s, a i • B i‖ ∧
    ‖∑ i ∈ s, a i • B i‖ ≤ (2+δ)*coefficientNorm a s := by
  obtain ⟨hl,hu⟩ := hmodel a s
  have hdiff := perturbation_bound A B hδ hAB a s
  have hl' := norm_sub_norm_le (∑ i ∈ s, a i • A i) (∑ i ∈ s, a i • B i)
  rw [norm_sub_rev] at hl'
  have hu' := norm_sub_norm_le (∑ i ∈ s, a i • B i) (∑ i ∈ s, a i • A i)
  constructor <;> linarith

/-- Finite upper and lower bounds imply convergence of all the coefficient
series and a continuous linear isomorphism of `ℓ²` onto the closed range. -/
theorem exists_closed_synthesis [CompleteSpace Y] (B : ℕ → Y) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hb : ∀ (a : ℕ → ℂ) (s : Finset ℕ), c * coefficientNorm a s ≤ ‖∑ i ∈ s, a i • B i‖ ∧
      ‖∑ i ∈ s, a i • B i‖ ≤ C * coefficientNorm a s) :
    ∃ U : Coefficients →L[ℂ] Y, (∀ a : Coefficients, HasSum (fun i => a i • B i) (U a)) ∧
      (∀ a, c*‖a‖ ≤ ‖U a‖ ∧ ‖U a‖ ≤ C*‖a‖) ∧ IsClosed (range U) ∧
      Nonempty (Coefficients ≃L[ℂ] U.range) := by
  have hsingle (a : Coefficients) : HasSum (fun i : ℕ => lp.single 2 i (a i)) a :=
    lp.hasSum_single (by norm_num) a
  have hs (a : Coefficients) : Summable (fun i => a i • B i) := by
    apply summable_iff_vanishing_norm.mpr
    intro ε hε
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (hsingle a).summable (ε/C) (div_pos hε hC)
    refine ⟨s, fun t ht => ((hb a t).2).trans_lt ?_⟩
    have h := mul_lt_mul_of_pos_left (hs t ht) hC
    simpa [coefficientNorm, mul_div_cancel₀ _ hC.ne', mul_comm C] using h
  let L : Coefficients →ₗ[ℂ] Y := {
    toFun := fun a => ∑' i, a i • B i
    map_add' := by
      intro a b
      simpa only [lp.coeFn_add, Pi.add_apply, add_smul] using (hs a).tsum_add (hs b)
    map_smul' := by
      intro c a
      simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_smul, RingHom.id_apply] using
        ((hs a).hasSum.const_smul c).tsum_eq }
  have hbounds (a : Coefficients) : c*‖a‖ ≤ ‖L a‖ ∧ ‖L a‖ ≤ C*‖a‖ := by
    have hl := (hs a).hasSum.norm
    have ht := (hsingle a).norm
    constructor
    · exact le_of_tendsto_of_tendsto' (ht.const_mul c) hl fun s => (hb a s).1
    · exact le_of_tendsto_of_tendsto' hl (ht.const_mul C) fun s => (hb a s).2
  let U := L.mkContinuous C fun a => (hbounds a).2
  have anti : AntilipschitzWith (⟨c⁻¹, inv_nonneg.mpr hc.le⟩ : ℝ≥0) U := by
    apply U.antilipschitz_of_bound
    intro a
    change ‖a‖ ≤ c⁻¹ * ‖L a‖
    calc
      ‖a‖ = c⁻¹ * (c * ‖a‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * ‖L a‖ := mul_le_mul_of_nonneg_left (hbounds a).1 (inv_nonneg.mpr hc.le)
  have hclosed := anti.isClosed_range U.uniformContinuous
  exact ⟨U, fun a => (hs a).hasSum, hbounds, hclosed, ⟨U.equivRange anti.injective hclosed⟩⟩

end Ubiquitous.Spaceability
