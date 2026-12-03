import Ubiquitous.SpaceabilityBlocks
import Ubiquitous.AdaptiveTower

/-! # Normalised top powers in the selected adaptive tower -/

noncomputable section

open IspMinimal

namespace Ubiquitous.Spaceability

/-- An isometric intertwining identifies the operator norms, even when the
two Hilbert spaces are represented by distinct Lean types. -/
theorem norm_eq_of_isometric_intertwining {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (A : Operator E) (B : Operator F)
    (h : ∀ x, e (A x) = B (e x)) : ‖A‖=‖B‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa [← h] using B.le_opNorm (e x)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    simpa [← h] using A.le_opNorm z

/-- The selected next level has exactly the first-to-last corner of the
normalised previous top power, expressed in the actual coordinate isometry
supplied by the adaptive block construction. -/
theorem selected_normalised_top_power {n : ℕ} {a b : Level} {l : Link n a b}
    (c : StepCoordinates n a b l) (x : b.K) :
    c.repr (((‖b.T^(b.q-1)‖ : ℂ)⁻¹ • (b.T^(b.q-1))) x) =
      slotCorner c.d (((‖a.T^(a.q-1)‖ : ℂ)⁻¹) • (a.T^(a.q-1))) (c.repr x) := by
  obtain ⟨v,hspan,hcoord⟩ := c.chain
  have ht := a.block.pow_eq_zero
  have hnil := yOp_pow_eq_zero a.T a.q ht c.u (b.τ:ℂ) c.multipliers.2.2.2
  have ht' := rectangular_slot_top_power c.d a.q a.one_le_q a.T ht c.u (b.τ:ℂ) (c.ε:ℂ) c.S
    hnil c.power_eq v hspan hcoord
  rw [← c.dim_eq] at ht'
  have hn := normalised_slot_top_power c.d (b.q-1) (a.q-1) c.ε b.τ c.pos b.τ_pos c.S a.T ht'
  have hp (k : ℕ) (z : b.K) : c.repr ((b.T^k) z) = (c.S^k) (c.repr z) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ' c.S, mul_apply_eq_comp, mul_apply_eq_comp, c.operator_eq, ih]
  have hnorm := norm_eq_of_isometric_intertwining c.repr (b.T^(b.q-1)) (c.S^(b.q-1)) (hp _)
  rw [← hn, smul_apply, smul_apply, hnorm, map_smul, hp]

end Ubiquitous.Spaceability
