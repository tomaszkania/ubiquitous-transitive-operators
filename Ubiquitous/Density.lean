import Ubiquitous.DensityBlocks
import Ubiquitous.DensityOrbit
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Interpolating a finite orbit segment by a bounded similarity

An isomorphism between the spans of two finite independent families
extends to a bounded automorphism of the Hilbert space.  This makes it
possible to prescribe exact matrix columns of a similar operator
whenever the inputs together with their prescribed images are independent.
-/

noncomputable section
namespace Ubiquitous.Density

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Finite independent families of the same size can be carried to each
other by a bounded linear automorphism. -/
theorem exists_equiv_family {ι : Type*} [Finite ι] (u v : ι → H)
    (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v) :
    ∃ S : H ≃L[ℂ] H, ∀ i, S (u i) = v i := by
  classical
  let F := Submodule.span ℂ (Set.range u ∪ Set.range v)
  letI : FiniteDimensional ℂ F :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range u).union (Set.finite_range v))
  let u' (i : ι) : F := ⟨u i, Submodule.subset_span (Or.inl ⟨i,rfl⟩)⟩
  let v' (i : ι) : F := ⟨v i, Submodule.subset_span (Or.inr ⟨i,rfl⟩)⟩
  have hu' : LinearIndependent ℂ u' := LinearIndependent.of_comp F.subtype hu
  have hv' : LinearIndependent ℂ v' := LinearIndependent.of_comp F.subtype hv
  let b := Module.Basis.span hu'
  let c := Module.Basis.span hv'
  let e := b.equiv c (Equiv.refl ι)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  have hgu (i : ι) : g (u' i) = v' i := by
    have h := hg (b i)
    have he : e (b i) = c i := by simp only [e, Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [he] at h
    simpa [b,c] using h.symm
  let de := F.prodEquivOfIsTopCompl Fᗮ F.isTopCompl_orthogonal
  let extg := g.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℂ Fᗮ)
  refine ⟨(de.symm.trans extg).trans de, fun i => ?_⟩
  have hde : de.symm (u i) = (u' i, 0) := by
    apply de.symm_apply_eq.mpr
    change u i = (u' i : H) + ((0 : Fᗮ) : H)
    simp [u']
  change de (extg (de.symm (u i))) = v i
  rw [hde]
  change (g (u' i) : H) + 0 = v i
  simp [hgu, v']

/-- Exact interpolation of the actions on any independent collection of
prescribed pairs. The similarity uses one even-odd orbit segment for each pair. -/
theorem similarity_interpolates {T : Operator H} (hT : Transitive T)
    (hH : ¬ Module.Finite ℂ H) {x : H} (hx : x ≠ 0)
    {n : ℕ} (u v : Fin n → H) (huv : LinearIndependent ℂ (Sum.elim u v)) :
    ∃ S : H ≃L[ℂ] H, ∀ i, S (T (S.symm (u i))) = v i := by
  let k : Fin n ⊕ Fin n → ℕ := Sum.elim (fun i => 2*i.val) (fun i => 2*i.val+1)
  have hk : Function.Injective k := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => congr 1; apply Fin.ext; change 2*a.val = 2*b.val at hab; omega
      | inr b => change 2*a.val = 2*b.val+1 at hab; omega
    | inr a =>
      cases b with
      | inl b => change 2*a.val+1 = 2*b.val at hab; omega
      | inr b => congr 1; apply Fin.ext; change 2*a.val+1 = 2*b.val+1 at hab; omega
  let orbit (j : ℕ) := (T.toLinearMap^j) x
  have hfree : LinearIndependent ℂ (orbit ∘ k) := (orbit_linearIndependent hT hH hx).comp k hk
  obtain ⟨S, hS⟩ := exists_equiv_family _ _ hfree huv
  refine ⟨S, fun i => ?_⟩
  have he : S (orbit (2*i.val)) = u i := hS (.inl i)
  have ho : S (orbit (2*i.val+1)) = v i := hS (.inr i)
  rw [← he, S.symm_apply_apply]
  simpa [orbit, pow_succ', Module.End.mul_apply] using ho

end Ubiquitous.Density
