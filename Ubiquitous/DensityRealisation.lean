import Ubiquitous.DensityEmbedding
import Ubiquitous.Basic

/-! # Orthogonal extensions of the finite block approximants -/

noncomputable section
namespace Ubiquitous.Density

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Realise `B` on the range of an isometric embedding and extend by zero. -/
def realise (J : K →ₗᵢ[ℂ] H) (B : Operator K) : Operator H :=
  J.toContinuousLinearMap.comp (B.comp J.toContinuousLinearMap.adjoint)

theorem adjoint_embedding_apply (J : K →ₗᵢ[ℂ] H) (z : K) :
    J.toContinuousLinearMap.adjoint (J z) = z :=
  DFunLike.congr_fun J.adjoint_comp_self z

@[simp] theorem realise_embedding (J : K →ₗᵢ[ℂ] H) (B : Operator K) (z : K) :
    realise J B (J z) = J (B z) := by
  change J (B (J.toContinuousLinearMap.adjoint (J z))) = _
  rw [adjoint_embedding_apply]

theorem realise_adjoint (J : K →ₗᵢ[ℂ] H) (B : Operator K) :
    (realise J B).adjoint = realise J B.adjoint := by
  ext x
  simp [realise, ContinuousLinearMap.adjoint_comp]

theorem realise_norm_le (J : K →ₗᵢ[ℂ] H) (B : Operator K) : ‖realise J B‖ ≤ ‖B‖ := by
  have hJ : ‖J.toContinuousLinearMap‖ ≤ 1 :=
    J.toContinuousLinearMap.opNorm_le_bound zero_le_one (by intro x; simp)
  have ha : ‖J.toContinuousLinearMap.adjoint‖ ≤ 1 := by simpa using hJ
  apply (realise J B).opNorm_le_bound (norm_nonneg _)
  intro x
  change ‖J (B (J.toContinuousLinearMap.adjoint x))‖ ≤ _
  rw [J.norm_map]
  apply (B.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (J.toContinuousLinearMap.adjoint.le_opNorm _).trans
    (by simpa using mul_le_mul_of_nonneg_right ha (norm_nonneg x))

theorem realise_pow_succ (J : K →ₗᵢ[ℂ] H) (B : Operator K) (k : ℕ) :
    (realise J B)^(k+1) = realise J (B^(k+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' _ (k+1), ih, pow_succ' B (k+1)]
    ext x
    change realise J B (J ((B^(k+1)) (J.toContinuousLinearMap.adjoint x))) = _
    rw [realise_embedding]
    rfl

theorem realise_finiteRank [FiniteDimensional ℂ K] (J : K →ₗᵢ[ℂ] H) (B : Operator K) :
    FiniteDimensional ℂ (LinearMap.range (realise J B).toLinearMap) := by
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range J.toLinearMap)
  rintro _ ⟨x, rfl⟩
  exact ⟨B (J.toContinuousLinearMap.adjoint x), rfl⟩

/-- Compress to a finite-dimensional subspace. -/
def compression (F : Submodule ℂ H) [FiniteDimensional ℂ F] (A : Operator H) : Operator F :=
  F.orthogonalProjectionOnto.comp (A.comp F.subtypeL)

theorem compression_adjoint (F : Submodule ℂ H) [FiniteDimensional ℂ F] (A : Operator H) :
    (compression F A).adjoint = compression F A.adjoint := by
  ext x
  simp [compression, ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto]

theorem compression_norm_le (F : Submodule ℂ H) [FiniteDimensional ℂ F]
    (A : Operator H) : ‖compression F A‖ ≤ ‖A‖ := by
  apply (compression F A).opNorm_le_bound (norm_nonneg _)
  intro x
  exact (F.norm_orthogonalProjectionOnto_apply_le (A x)).trans (A.le_opNorm (x : H))

/-- A finite-rank nilpotent model in the original Hilbert space, with the
forward and adjoint errors measured against the compressed operator. -/
theorem nilpotent_model (hinf : ¬ Module.Finite ℂ H) (A : Operator H)
    (F : Submodule ℂ H) [FiniteDimensional ℂ F] (n : ℕ) :
    ∃ B : Operator H, ‖B‖ ≤ ‖A‖ ∧ B^(n+1) = 0 ∧
      FiniteDimensional ℂ (LinearMap.range B.toLinearMap) ∧ ∀ x : F,
      ‖B x - (compression F A x : H)‖^2 = ‖compression F A x‖^2 / (n+1 : ℝ) ∧
      ‖B.adjoint x - (compression F A.adjoint x : H)‖^2 =
        ‖compression F A.adjoint x‖^2 / (n+1 : ℝ) := by
  let C := compression F A
  obtain ⟨J,hJ⟩ := exists_isometry_fixing hinf F (diagonalIsometry n)
  let D := forward C n
  refine ⟨realise J D, (realise_norm_le J D).trans
      ((forward_norm_le C n).trans (compression_norm_le F A)), ?_, realise_finiteRank J D, ?_⟩
  · rw [realise_pow_succ, forward_pow_eq_zero]
    ext x
    simp [realise]
  · intro x
    have h (z : F) : J (normalisedDiagonal n z) = (z : H) := hJ z
    have he := normalisedDiagonal_errors C n x
    constructor
    · rw [← h x, realise_embedding, ← h (C x), ← J.map_sub, J.norm_map]
      exact he.1
    · rw [realise_adjoint, ← h x, realise_embedding, ← compression_adjoint,
        ← h (C.adjoint x), ← J.map_sub, J.norm_map]
      exact he.2

end Ubiquitous.Density
