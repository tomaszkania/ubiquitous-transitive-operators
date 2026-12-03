import Minimal.Slots
import Ubiquitous.Basic

/-! # The norm-preserving matrix-unit inclusion on the selected Hilbert slots -/

noncomputable section

namespace Ubiquitous.Spaceability

open IspMinimal

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Coordinate formula for every power of the truncated slot shift. -/
theorem shift_power_apply (d k : ℕ) (v : Pw d K) (j : Fin (d+1)) :
    (((shift d K)^k) v) j = if h : k ≤ j.val then v ⟨j.val-k, by omega⟩ else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    induction j using Fin.cases with
    | zero => simp
    | succ j =>
      rw [shift_apply_succ, ih]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_le_add_iff_right, Nat.add_sub_add_right]

/-- The top power of the slot shift acts from the first line to the last. -/
theorem shift_top_is_matrix_unit (d : ℕ) :
    (shift d K)^d = (sing (Fin.last d)).comp (prj 0) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro j
  rw [shift_power_apply]
  change _ = (sing (Fin.last d) (v 0)) j
  by_cases hj : j = Fin.last d
  · subst j; simp
  · have hj' : ¬d ≤ j.val := by
      intro h; apply hj; apply Fin.ext; simp; omega
    simp [hj', sing_apply, hj]

/-- The previous operator placed in the first-to-last corner. -/
def slotCorner (d : ℕ) (A : Operator K) : Operator (Pw d K) :=
  (sing (Fin.last d)).comp (A.comp (prj 0))

@[simp] theorem slotCorner_apply (d : ℕ) (A : Operator K) (x : Pw d K) :
    slotCorner d A x = sing (Fin.last d) (A (x 0)) := rfl

theorem norm_slotCorner (d : ℕ) (A : Operator K) : ‖slotCorner d A‖ = ‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro x
    rw [slotCorner_apply, norm_sing]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_apply_le x 0) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h := (slotCorner d A).le_opNorm ((sing (0 : Fin (d+1))) x)
    simpa [norm_sing] using h

@[simp] theorem slotCorner_smul (d : ℕ) (c : ℂ) (A : Operator K) :
    slotCorner d (c • A) = c • slotCorner d A := by ext x; simp

end Ubiquitous.Spaceability
