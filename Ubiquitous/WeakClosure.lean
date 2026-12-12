import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Tactic.Ring

/-! # Weak operator closedness from quantitative vector factorisation

The bidual argument in the proof of Proposition 3.12 (Theorem 1.1).  The first lemma is stated for any
separating family of continuous linear forms.  The second specialises it to mathlib's
weak operator topology on a Hilbert space, with the factorisation estimates expressed
in terms of pairs of Hilbert-space vectors. -/

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace

namespace Ubiquitous.WeakClosure

/-- If all dual functionals of a reflexive parameter space admit uniformly controlled
extensions, its image is closed in the topology tested by those extensions. The hypothesis
`hreflexive` is the canonical surjectivity definition of reflexivity. -/
theorem isClosed_range_of_controlled_extensions
    {M A : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    (i : M →L[ℂ] A) (bound : A → ℝ)
    (hseparate : ∀ a b : A, (∀ f : A →L[ℂ] ℂ, f a = f b) → a = b)
    (hreflexive : ∀ L : (M →L[ℂ] ℂ) →L[ℂ] ℂ, ∃ m : M, ∀ φ, L φ = φ m)
    (hext : ∀ φ : M →L[ℂ] ℂ, ∃ f : A →L[ℂ] ℂ,
      (∀ m, f (i m) = φ m) ∧ ∀ z, ‖f z‖ ≤ bound z * ‖φ‖) :
    IsClosed (range i) := by
  classical
  apply closure_subset_iff_isClosed.mp
  intro z hz
  have agree (f g : A →L[ℂ] ℂ) (h : ∀ m : M, f (i m) = g (i m)) : f z = g z := by
    have hs : range i ⊆ {a | f a = g a} := by
      rintro _ ⟨m, rfl⟩
      exact h m
    exact (closure_minimal hs (isClosed_eq f.continuous g.continuous)) hz
  choose ext hextends hbound using hext
  let eval : (M →L[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ext φ z
      map_add' := by
        intro φ ψ
        exact agree (ext (φ + ψ)) (ext φ + ext ψ) (by intro m; simp [hextends])
      map_smul' := by
        intro c φ
        exact agree (ext (c • φ)) (c • ext φ) (by intro m; simp [hextends]) }
  let L := eval.mkContinuous (bound z) (fun φ => hbound φ z)
  obtain ⟨m, hm⟩ := hreflexive L
  refine ⟨m, hseparate _ _ ?_⟩
  intro f
  have h := agree (ext (f.comp i)) f (by intro m; exact hextends (f.comp i) m)
  exact (hm (f.comp i)).symm.trans h

/-- The matrix coefficient associated to `x,y` as a WOT-continuous linear form.
Mathlib takes the inner product to be linear in its second variable. -/
def vectorFunctional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x y : H) : (H →WOT[ℂ] H) →L[ℂ] ℂ where
  toFun := fun A => ⟪y, A x⟫_ℂ
  map_add' := by intro A B; simp [inner_add_right]
  map_smul' := by intro c A; simp [inner_smul_right]
  cont := ContinuousLinearMapWOT.continuous_dual_apply x (InnerProductSpace.toDual ℂ H y)

/-- A parametrised subspace is closed for the global WOT (without restricting the
ambient operators to a ball).  The two analytic inputs are reflexivity of the
parameter space and a norm-controlled single-pair representation of its dual. -/
theorem isClosed_wot_range_of_vector_factorisation
    {M H : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (i : M →L[ℂ] (H →WOT[ℂ] H)) (C : ℝ)
    (hreflexive : ∀ L : (M →L[ℂ] ℂ) →L[ℂ] ℂ, ∃ m : M, ∀ φ, L φ = φ m)
    (hrep : ∀ φ : M →L[ℂ] ℂ, ∃ x y : H,
      (∀ m, ⟪y, i m x⟫_ℂ = φ m) ∧ ‖x‖ * ‖y‖ ≤ C * ‖φ‖) :
    IsClosed (range i) := by
  refine isClosed_range_of_controlled_extensions i
    (fun A => ‖A.toCLM‖ * C) ?_ hreflexive ?_
  · intro a b h
    apply ContinuousLinearMapWOT.ext_inner
    intro x y
    exact h (vectorFunctional x y)
  · intro φ
    obtain ⟨x, y, hxy, hb⟩ := hrep φ
    refine ⟨vectorFunctional x y, hxy, ?_⟩
    intro A
    change ‖⟪y, A.toCLM x⟫_ℂ‖ ≤ ‖A.toCLM‖ * C * ‖φ‖
    calc
      _ ≤ ‖y‖ * ‖A.toCLM x‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖A.toCLM‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.toCLM.le_opNorm x) (norm_nonneg _)
      _ = ‖A.toCLM‖ * (‖x‖ * ‖y‖) := by ring
      _ ≤ ‖A.toCLM‖ * (C * ‖φ‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := by ring

/-- The reflexivity hypothesis in the preceding lemma holds for the Hilbert parameter
space in Theorem 1.1, by two applications of the Fréchet–Riesz representation. -/
theorem hilbert_bidual_evaluation {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [CompleteSpace M] (L : (M →L[ℂ] ℂ) →L[ℂ] ℂ) :
    ∃ m : M, ∀ φ : M →L[ℂ] ℂ, L φ = φ m := by
  let d := InnerProductSpace.toDual ℂ M
  let f : M →L[ℂ] ℂ :=
    { toFun := fun x => star (L (d x))
      map_add' := by intro x y; simp
      map_smul' := by
        intro c x
        rw [d.map_smulₛₗ, map_smul]
        simp [smul_eq_mul]
      cont := continuous_star.comp (L.continuous.comp d.continuous) }
  obtain ⟨m, hm⟩ := d.surjective f
  refine ⟨m, ?_⟩
  intro φ
  obtain ⟨x, rfl⟩ := d.surjective φ
  have he : ⟪m, x⟫_ℂ = star (L (d x)) := by
    change d m x = f x
    rw [hm]
  change L (d x) = ⟪x, m⟫_ℂ
  calc
    _ = star (star (L (d x))) := (star_star _).symm
    _ = star ⟪m, x⟫_ℂ := congrArg star he.symm
    _ = _ := inner_conj_symm _ _

/-- WOT-closedness from the sole analytic input of quantitative vector factorisation
when the parameter space is Hilbert. -/
theorem isClosed_hilbert_wot_range {M H : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace M] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (i : M →L[ℂ] (H →WOT[ℂ] H)) (C : ℝ)
    (hrep : ∀ φ : M →L[ℂ] ℂ, ∃ x y : H,
      (∀ m, ⟪y, i m x⟫_ℂ = φ m) ∧ ‖x‖ * ‖y‖ ≤ C * ‖φ‖) :
    IsClosed (range i) :=
  isClosed_wot_range_of_vector_factorisation i C hilbert_bidual_evaluation hrep

end Ubiquitous.WeakClosure
