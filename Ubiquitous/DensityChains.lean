import Ubiquitous.DensityBlocks
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Uniform Jordan chains for an invertibly weighted block shift -/

noncomputable section
open Module
namespace Ubiquitous.Density

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- In slot `k` use the image of the standard algebraic basis under the
`k`-th power of the weight. -/
def chainBasis (e : F ≃L[ℂ] F) (n : ℕ) :
    Basis (Fin (finrank ℂ F) × Fin (n+1)) ℂ (Blocks n F) :=
  ((Pi.basis (fun k : Fin (n+1) => (finBasis ℂ F).map (e.toLinearEquiv^k.val))).reindex
    ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _))).map
    (WithLp.linearEquiv 2 ℂ (Fin (n+1) → F)).symm

theorem chainBasis_apply (e : F ≃L[ℂ] F) (n : ℕ)
    (i : Fin (finrank ℂ F)) (k l : Fin (n+1)) :
    chainBasis e n (i,k) l = if l = k then (e.toLinearEquiv^k.val) (finBasis ℂ F i) else 0 := by
  classical
  simp [chainBasis, Pi.basis_apply, Pi.single_apply, eq_comm]

theorem forward_chainBasis (e : F ≃L[ℂ] F) (n : ℕ) (i : Fin (finrank ℂ F)) (j : Fin n) :
    forward e.toContinuousLinearMap n (chainBasis e n (i,j.castSucc)) =
      chainBasis e n (i,j.succ) := by
  apply PiLp.ext
  intro l
  refine Fin.cases (by simp [chainBasis_apply, Ne.symm (Fin.succ_ne_zero j)]) (fun k => ?_) l
  by_cases hk : k = j
  · subst k
    simp [chainBasis_apply, pow_succ', LinearEquiv.mul_apply]
  · simp [chainBasis_apply, hk]

theorem forward_last_chainBasis (e : F ≃L[ℂ] F) (n : ℕ) (i : Fin (finrank ℂ F)) :
    forward e.toContinuousLinearMap n (chainBasis e n (i,Fin.last n)) = 0 := by
  apply PiLp.ext
  intro l
  refine Fin.cases (by simp) (fun k => ?_) l
  simp [chainBasis_apply]

open Filter Topology in
/-- In finite complex dimension the weight can be perturbed by an
arbitrarily small scalar translate to make all its Jordan chains full length. -/
theorem exists_equiv_near (A : F →L[ℂ] F) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : F ≃L[ℂ] F, ‖e.toContinuousLinearMap - A‖ < ε := by
  have h₁ : Metric.ball (0 : ℂ) ε ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε)
  have h₂ : (spectrum ℂ A.toLinearMap)ᶜ ∈ 𝓝[≠] (0 : ℂ) :=
    (nhdsNE_le_cofinite 0) (Module.End.finite_spectrum A.toLinearMap).compl_mem_cofinite
  obtain ⟨z,hz,hout⟩ := Filter.nonempty_of_mem (inter_mem h₁ h₂)
  have hu := (spectrum.notMem_iff.mp hout).neg
  let D := A - z • ContinuousLinearMap.id ℂ F
  have hD : IsUnit D.toLinearMap := by
    convert hu using 1
    ext t
    simp [D, Algebra.algebraMap_eq_smul_one]
  let e := (LinearEquiv.ofBijective D.toLinearMap ((Module.End.isUnit_iff _).mp hD)).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  have he : e.toContinuousLinearMap = D := by ext; rfl
  rw [he]
  have hdiff : D - A = -(z • ContinuousLinearMap.id ℂ F) := by dsimp [D]; abel
  rw [hdiff, norm_neg, norm_smul]
  calc
    _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
    _ < ε := by simpa [Metric.mem_ball] using hz

end Ubiquitous.Density
