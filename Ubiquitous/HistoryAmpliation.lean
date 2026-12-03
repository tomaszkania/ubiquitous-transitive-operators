import Ubiquitous.AdaptiveHistory
import Ubiquitous.CoordinatesAlgebra
import Ubiquitous.EndpointProjection

/-! # Canonical ampliation of the coordinates of a history-dependent tower -/

noncomputable section
open IspMinimal
namespace Ubiquitous

namespace StepCoordinates
variable {n : ℕ} {a b : Level} {l : Link n a b} (c : StepCoordinates n a b l)

/-- Carry an arbitrary operator on the enlarged coordinate space to the
actual successor level. -/
def fromCoordinates : Operator (Pw c.d a.K) →ₐ[ℂ] Operator b.K :=
  c.repr.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom

theorem fromCoordinates_apply (A : Operator (Pw c.d a.K)) (x : b.K) :
    c.fromCoordinates A x = c.repr.symm (A (c.repr x)) := rfl

theorem norm_fromCoordinates (A : Operator (Pw c.d a.K)) : ‖c.fromCoordinates A‖ = ‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [fromCoordinates_apply,c.repr.symm.norm_map,← c.repr.norm_map x]
    exact A.le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h := (c.fromCoordinates A).le_opNorm (c.repr.symm x)
    simpa [fromCoordinates_apply] using h

theorem fromCoordinates_operator : c.fromCoordinates c.S = b.T := by
  ext x
  rw [c.fromCoordinates_apply, ← c.operator_eq, c.repr.symm_apply_apply]

theorem fromCoordinates_lift (A : Operator a.K) :
    c.fromCoordinates (lift c.d A) = c.diagonal A := by ext x; rfl

theorem fromCoordinates_endpoint : c.fromCoordinates (Eminus c.d a.K+Eplus c.d a.K) = c.endpoint := by
  ext x; rfl

theorem norm_coordinate_operator_le : ‖c.S‖ ≤ 1 := by
  rw [← c.norm_fromCoordinates, c.fromCoordinates_operator]
  linarith [b.norm_T,b.τ_pos]

theorem coordinate_operator_nilpotent : c.S^b.q=0 := by
  apply c.repr.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv.injective
  change c.fromCoordinates (c.S^b.q) = c.fromCoordinates 0
  rw [map_pow,c.fromCoordinates_operator,b.block.pow_eq_zero,map_zero]

end StepCoordinates

namespace HistoryPolicy
variable (P : HistoryPolicy)

/-- Repetition of a level operator on all copies of that level. -/
def amplifications : Ampliations P.tower.V where
  up n := (P.coordinates n).diagonal
  zero_eq n := (P.coordinates n).diagonal_zero
  dist_le n := (P.coordinates n).diagonal_dist
  intertwine n := (P.coordinates n).diagonal_embed

def algebraAmplifications : Ampliations.AlgebraMaps P.amplifications where
  hom n := (P.coordinates n).diagonalHom
  agrees _ _ := rfl

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : ∀ n, P.tower.K n →ₗᵢ[ℂ] H} (hJ : IsEmbed P.tower.V J)

/-- Pull back through the chosen coordinates and amplify to the Hilbert-space limit. -/
def coordinateHat (n : ℕ) : Operator (Pw (P.coordinates n).d (P.level n).K) →ₐ[ℂ] Operator H :=
  (P.amplifications.hatHom P.algebraAmplifications hJ (n+1)).comp (P.coordinates n).fromCoordinates

theorem norm_coordinateHat (n : ℕ) (A : Operator (Pw (P.coordinates n).d (P.level n).K)) :
    ‖P.coordinateHat hJ n A‖ = ‖A‖ := by
  change ‖P.amplifications.hat hJ (n+1) ((P.coordinates n).fromCoordinates A)‖ = _
  exact (P.amplifications.norm_hat hJ (n+1) ((P.coordinates n).fromCoordinates A)).trans
    ((P.coordinates n).norm_fromCoordinates A)

theorem coordinateHat_new (n : ℕ) :
    P.coordinateHat hJ n (P.coordinates n).S = P.amplifications.hat hJ (n+1) (P.level (n+1)).T := by
  change P.amplifications.hat hJ (n+1) ((P.coordinates n).fromCoordinates _) = _
  rw [StepCoordinates.fromCoordinates_operator]

theorem coordinateHat_old (n : ℕ) (A : Operator (P.level n).K) :
    P.coordinateHat hJ n (lift (P.coordinates n).d A) = P.amplifications.hat hJ n A := by
  change P.amplifications.hat hJ (n+1) ((P.coordinates n).fromCoordinates _) = _
  rw [StepCoordinates.fromCoordinates_lift]
  exact P.amplifications.hat_up hJ n A

/-- A prefix of length `n+1` is compared with the old operator at level `n`. -/
def oldOperator : ℕ → Operator H
  | 0 => P.amplifications.hat hJ 0 (P.level 0).T
  | n+1 => P.amplifications.hat hJ n (P.level n).T

def endpointProjection : ℕ → Operator H
  | 0 => 1
  | n+1 => P.amplifications.hat hJ (n+1) (P.coordinates n).endpoint

theorem coordinateHat_endpoint (n : ℕ) :
    P.coordinateHat hJ n (Eminus (P.coordinates n).d (P.level n).K + Eplus (P.coordinates n).d (P.level n).K) =
      P.endpointProjection hJ (n+1) := by
  change P.amplifications.hat hJ (n+1) ((P.coordinates n).fromCoordinates _) = _
  rw [StepCoordinates.fromCoordinates_endpoint] <;> rfl

end HistoryPolicy
end Ubiquitous
