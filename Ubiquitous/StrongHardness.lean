import Ubiquitous.HardnessTheorem
import Ubiquitous.TransitiveBasic
import Ubiquitous.Statements

/-! # Hardness in the strong operator topology

Remark 4.3 of the paper. The reduction `ω ↦ B_ω` of Proposition 4.2 is only
WOT-continuous, but its adjoint `ω ↦ B_ω* = c Z_ω* X_ω*` is SOT-continuous:
`ω ↦ Z_ω` is norm-continuous and `ω ↦ X_ω*` is pointwise continuous.
Since transitivity passes to adjoints, the adjoint family reduces the
finite-rows set to the transitive contractions in `(B₁, SOT)`. -/

noncomputable section

namespace Ubiquitous

open Function Set TopologicalSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The reversed product of the two factor families is transitive exactly on
arrays with finite rows. -/
theorem factorFamily_transitive_iff {A : Operator H} (hA : Transitive A) (ha : A ≠ 0)
    (X Z : BinaryArray → Operator H)
    (hf : ∀ p, (Z p).comp (X p) = A)
    (hd : ∀ p, DenseRange (X p) ↔ p ∈ finiteRows)
    (hi : ∀ p ∈ finiteRows, Injective (Z p)) (p : BinaryArray) :
    Transitive ((X p).comp (Z p)) ↔ p ∈ finiteRows := by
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

/-- The adjoints of the scaled reversed products give an SOT-continuous
reduction into the contraction ball. -/
theorem factorFamily_reduction_sot {A : Operator H} (hA : Transitive A) (ha : A ≠ 0)
    (X Z : BinaryArray → Operator H)
    (hX : ∀ y, Continuous (fun p => (X p).adjoint y))
    (hZ : Continuous Z)
    (hf : ∀ p, (Z p).comp (X p) = A)
    (hd : ∀ p, DenseRange (X p) ↔ p ∈ finiteRows)
    (hi : ∀ p ∈ finiteRows, Injective (Z p))
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ p, ‖(X p).comp (Z p)‖ ≤ R) :
    ∃ B : BinaryArray → SOTBall H, Continuous B ∧
      B ⁻¹' transitiveContractionsSOT H = finiteRows := by
  let r : ℂ := (((R+1)⁻¹ : ℝ) : ℂ)
  have hpos : 0 < R + 1 := by linarith
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')
  have hnorm : ‖r‖ = (R + 1)⁻¹ := by
    rw [show r = (((R+1)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos)]
  let C (p : BinaryArray) : Operator H := r • (X p).comp (Z p)
  have hcontract (p) : ‖(C p).adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    change ‖r • (X p).comp (Z p)‖ ≤ 1
    rw [norm_smul, hnorm]
    calc (R+1)⁻¹ * ‖(X p).comp (Z p)‖ ≤ (R+1)⁻¹ * (R+1) := by
           apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
           linarith [hbound p]
         _ = 1 := inv_mul_cancel₀ hpos.ne'
  let B : BinaryArray → SOTBall H := fun p => ⟨(C p).adjoint, hcontract p⟩
  refine ⟨B, ?_, ?_⟩
  · apply continuous_induced_rng.2
    apply continuous_pi
    intro y
    have heq : (fun p => ((B p).1 : H → H) y) =
        fun p => (starRingEnd ℂ r) • (Z p).adjoint ((X p).adjoint y) := by
      funext p
      change (C p).adjoint y = _
      rw [map_smulₛₗ, ContinuousLinearMap.adjoint_comp]
      rfl
    change Continuous (fun p => ((B p).1 : H → H) y)
    rw [heq]
    exact ((ContinuousLinearMap.adjoint.continuous.comp hZ).clm_apply (hX y)).const_smul _
  · ext p
    change Transitive (C p).adjoint ↔ p ∈ finiteRows
    rw [transitive_adjoint_iff]
    change Transitive (r • (X p).comp (Z p)) ↔ p ∈ finiteRows
    rw [transitive_smul_iff _ hr]
    exact factorFamily_transitive_iff hA ha X Z hf hd hi p

variable [Nontrivial H]

/-- The concrete reduction from the finite-rows set to transitive
contractions in the strong operator topology. -/
theorem transitiveContractionsSOT_row_reduction (hinf : ¬FiniteDimensional ℂ H)
    (T : Operator H) (ht : Transitive T) :
    ∃ B : BinaryArray → SOTBall H, Continuous B ∧
      B ⁻¹' transitiveContractionsSOT H = finiteRows := by
  obtain ⟨A, hA, hi, _, hn⟩ := exists_transitive_dense_nonclosed_range hinf T ht
  obtain ⟨v, hv, har, hsmall⟩ := exists_small_image_orthonormal_in_adjoint_range A hi hn
  let e := v ∘ Nat.pairEquiv
  have he : Orthonormal ℂ e := hv.comp Nat.pairEquiv Nat.pairEquiv.injective
  have ha : A ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx (hi (by simp))
  have hd := denseRange_successorFactor_iff he
  obtain ⟨Z, hZ, hfac, hinj, R, hR, hbound⟩ := factor_family_from_predecessors hi he
    (fun i => har (Nat.pairEquiv i)) (fun i => hsmall (Nat.pairEquiv i)) (predecessorVector he)
    (predecessorVector_inverse he) (continuous_predecessorVector he)
    (norm_sub_predecessorVector_le he) hd
  exact factorFamily_reduction_sot hA ha (successorFactor he) Z
    (continuous_successorFactor_adjoint he) hZ hfac hd hinj hR hbound

/-- Remark 4.3: from a single transitive operator, the transitive
contractions are Π⁰₃-hard and not Σ⁰₃ in the SOT contraction ball. -/
theorem transitiveContractionsSOT_descriptive_lower_bound (hinf : ¬FiniteDimensional ℂ H)
    (T : Operator H) (ht : Transitive T) :
    (¬ IsSigma03 (transitiveContractionsSOT H)) ∧
      ∀ {P : Type*} [TopologicalSpace P] [SecondCountableTopology P],
        IsTopologicalBasis {s : Set P | IsClopen s} →
        ∀ {s : Set P}, IsPi03 s →
          ∃ g : P → SOTBall H, Continuous g ∧ g ⁻¹' transitiveContractionsSOT H = s := by
  obtain ⟨B, hc, hr⟩ := transitiveContractionsSOT_row_reduction hinf T ht
  refine ⟨not_isSigma03_of_finiteRows_reduction hc hr, ?_⟩
  intro P _ _ hb s hs
  obtain ⟨f, hf, he⟩ := finiteRows_hard hb hs
  exact ⟨B ∘ f, hc.comp hf, by rw [Set.preimage_comp, hr, he]⟩

end Ubiquitous
