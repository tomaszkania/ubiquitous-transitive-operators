import Ubiquitous.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Elementary invariance properties of transitivity

This file records Lemma 2.2(i) of the paper: transitivity passes to the
adjoint, to similar operators and to non-degenerate affine images
`a • T + b • 1`. Similarity invariance is `Density.transitive_similarity`. -/

noncomputable section

open scoped InnerProductSpace

namespace Ubiquitous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The orthogonal complement of an invariant subspace is invariant under the adjoint. -/
theorem mapsTo_adjoint_orthogonal {T : Operator H} {M : Submodule ℂ H}
    (h : Set.MapsTo T (M : Set H) (M : Set H)) :
    Set.MapsTo T.adjoint (Mᗮ : Set H) (Mᗮ : Set H) := by
  intro x hx
  rw [SetLike.mem_coe, Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hx _ (h hu)

/-- A transitive operator has a transitive adjoint. -/
theorem Transitive.adjoint {T : Operator H} (hT : Transitive T) : Transitive T.adjoint := by
  intro M hM hi
  have : CompleteSpace M := hM.completeSpace_coe
  have hperp : Set.MapsTo T (Mᗮ : Set H) (Mᗮ : Set H) := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using mapsTo_adjoint_orthogonal hi
  rcases hT Mᗮ (Submodule.isClosed_orthogonal M) hperp with h | h
  · exact Or.inr (M.orthogonal_eq_bot_iff.mp h)
  · exact Or.inl (M.orthogonal_eq_top_iff.mp h)

/-- Lemma 2.2(i), first assertion: `T` is transitive if and only if `T*` is. -/
theorem transitive_adjoint_iff (T : Operator H) : Transitive T.adjoint ↔ Transitive T :=
  ⟨fun h => by simpa only [ContinuousLinearMap.adjoint_adjoint] using h.adjoint,
    Transitive.adjoint⟩

omit [CompleteSpace H] in
/-- Adding a scalar does not change the closed invariant subspaces. -/
theorem transitive_add_smul_one_iff (T : Operator H) (b : ℂ) :
    Transitive (T + b • (1 : Operator H)) ↔ Transitive T := by
  have hval (x : H) : (T + b • (1 : Operator H)) x = T x + b • x := by simp
  constructor
  · intro h M hM hi
    apply h M hM
    intro x hx
    change (T + b • (1 : Operator H)) x ∈ M
    rw [hval]
    exact M.add_mem (hi hx) (M.smul_mem b hx)
  · intro h M hM hi
    apply h M hM
    intro x hx
    have h1 : (T + b • (1 : Operator H)) x ∈ M := hi hx
    rw [hval] at h1
    simpa using M.sub_mem h1 (M.smul_mem b hx)

omit [CompleteSpace H] in
/-- Lemma 2.2(i), affine invariance: `a • T + b • 1` is transitive exactly when
`T` is, provided `a ≠ 0`. -/
theorem transitive_affine_iff (T : Operator H) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    Transitive (a • T + b • (1 : Operator H)) ↔ Transitive T := by
  rw [transitive_add_smul_one_iff, transitive_smul_iff T ha]

end Ubiquitous
