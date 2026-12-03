import Ubiquitous.DensityBlocks
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Realising a finite Hilbert-space model inside the original space -/

noncomputable section
namespace Ubiquitous.Density
universe u

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def diagonalIsometry (n : ℕ) : H →ₗᵢ[ℂ] Blocks n H where
  toFun := normalisedDiagonal n
  map_add' x y := by apply PiLp.ext; intro i; simp [normalisedDiagonal, smul_add]
  map_smul' c x := by apply PiLp.ext; intro i; exact smul_comm _ c x
  norm_map' := normalisedDiagonal_norm n

/-- Every finite-dimensional Hilbert space embeds isometrically in an
infinite-dimensional one of the same universe. -/
theorem exists_isometry_into_infinite {V W : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (hW : ¬ Module.Finite ℂ W) :
    Nonempty (V →ₗᵢ[ℂ] W) := by
  have hr : Module.rank ℂ V ≤ Module.rank ℂ W :=
    (Module.rank_lt_aleph0 ℂ V).le.trans (not_lt.mp (fun h => hW (Module.rank_lt_aleph0_iff.mp h)))
  obtain ⟨J,hJ⟩ := rank_le_iff_exists_linearMap.mp hr
  let e := LinearEquiv.ofInjective J hJ
  let b := (stdOrthonormalBasis ℂ (LinearMap.range J)).reindex (finCongr e.finrank_eq.symm)
  exact ⟨(LinearMap.range J).subtypeₗᵢ.comp
    (((stdOrthonormalBasis ℂ V).repr.trans b.repr.symm).toLinearIsometry)⟩

/-- An isometric realisation of `K` making a prescribed finite-dimensional
copy of `E` coincide with the original subspace, point by point. -/
theorem exists_isometry_fixing {V W : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (hW : ¬ Module.Finite ℂ W)
    (E : Submodule ℂ W) [FiniteDimensional ℂ E] (d : E →ₗᵢ[ℂ] V) :
    ∃ J : V →ₗᵢ[ℂ] W, ∀ x : E, J (d x) = x := by
  obtain ⟨j⟩ := exists_isometry_into_infinite (V := V) hW
  let F := E ⊔ LinearMap.range j.toLinearMap
  letI : FiniteDimensional ℂ F := by dsimp [F]; infer_instance
  let r : V →ₗᵢ[ℂ] F :=
    { toLinearMap := j.toLinearMap.codRestrict F (fun a =>
        Submodule.mem_sup_right (LinearMap.mem_range_self _ a))
      norm_map' := fun a => j.norm_map a }
  let f : E →ₗᵢ[ℂ] F :=
    { toLinearMap := E.subtype.codRestrict F (fun a => Submodule.mem_sup_left a.property)
      norm_map' := fun _ => rfl }
  let k := r.comp d
  let l := f.comp k.equivRange.symm.toLinearIsometry
  refine ⟨F.subtypeₗᵢ.comp (l.extend.comp r), fun x => ?_⟩
  have h := l.extend_apply (k.equivRange x)
  change ((l.extend (k x) : F) : W) = (x : W)
  change l.extend (k x) = f (k.equivRange.symm (k.equivRange x)) at h
  rw [h, k.equivRange.symm_apply_apply]
  rfl

end Ubiquitous.Density
