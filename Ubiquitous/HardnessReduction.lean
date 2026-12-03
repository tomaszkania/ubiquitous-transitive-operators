import Ubiquitous.HardnessRows
import Ubiquitous.HardnessFactors

/-! # Composition of the row-finiteness and factor-reversal reductions -/

noncomputable section

namespace Ubiquitous

open Function Set TopologicalSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A uniformly bounded family of reversed products gives a continuous
reduction into the contraction ball. Injectivity of the second factor is
needed only at arrays with finite rows. -/
theorem factorFamily_reduction {A : Operator H} (hA : Transitive A) (ha : A ≠ 0)
    (X Z : BinaryArray → Operator H)
    (hX : ∀ y, Continuous (fun p => (X p).adjoint y))
    (hZ : ∀ x, Continuous (fun p => Z p x))
    (hf : ∀ p, (Z p).comp (X p) = A)
    (hd : ∀ p, DenseRange (X p) ↔ p ∈ finiteRows)
    (hi : ∀ p ∈ finiteRows, Injective (Z p))
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ p, ‖(X p).comp (Z p)‖ ≤ R) :
    ∃ B : BinaryArray → WOTBall H, Continuous B ∧ B ⁻¹' transitiveContractions H = finiteRows := by
  let r : ℂ := (((R+1)⁻¹ : ℝ) : ℂ)
  have hpos : 0 < R + 1 := by linarith
  have hr : r ≠ 0 := by exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')
  have hcontract (p) : ‖r • (X p).comp (Z p)‖ ≤ 1 := by
    rw [norm_smul]
    have hnorm : ‖r‖ = (R + 1)⁻¹ := by rw [show r = (((R+1)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    rw [hnorm]
    calc (R+1)⁻¹ * ‖(X p).comp (Z p)‖ ≤ (R+1)⁻¹ * (R+1) := by
           apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
           linarith [hbound p]
         _ = 1 := inv_mul_cancel₀ hpos.ne'
  let B : BinaryArray → WOTBall H := fun p =>
    ⟨ContinuousLinearMapWOT.ofCLM (r • (X p).comp (Z p)), hcontract p⟩
  refine ⟨B, ?_, ?_⟩
  · have hc := continuousWOT_reversed_product X Z hX hZ
    apply Continuous.subtype_mk
    exact hc.const_smul r
  · ext p
    change Transitive (r • (X p).comp (Z p)) ↔ p ∈ finiteRows
    rw [transitive_smul_iff _ hr]
    constructor
    · intro h
      have hx : X p ≠ 0 := by
        intro he
        apply ha
        rw [← hf p, he]
        ext x
        simp
      exact (hd p).1 (denseRange_left_factor_of_transitive hx h)
    · intro hp
      exact (transitive_reversed_product_iff_denseRange hA ha (hf p) (hi p hp)).2 ((hd p).2 hp)

omit [CompleteSpace H] in
/-- Explicit composition with the universal reduction from any second-countable
space with a clopen basis. -/
theorem pi03Hard_of_row_reduction (B : BinaryArray → WOTBall H) (hB : Continuous B)
    (hpre : B ⁻¹' transitiveContractions H = finiteRows)
    {P : Type*} [TopologicalSpace P] [SecondCountableTopology P]
    (hb : IsTopologicalBasis {s : Set P | IsClopen s}) {s : Set P} (hs : IsPi03 s) :
    ∃ g : P → WOTBall H, Continuous g ∧ g ⁻¹' transitiveContractions H = s := by
  obtain ⟨f, hf, he⟩ := finiteRows_hard hb hs
  exact ⟨B ∘ f, hB.comp hf, by rw [Set.preimage_comp, hpre, he]⟩

end Ubiquitous
