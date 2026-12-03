import Minimal.Lemma2Setup
import Ubiquitous.SpaceabilityInterpolation
import Ubiquitous.SpaceabilityRectangular
import Ubiquitous.SpaceabilitySlots

/-! # Top powers on the concrete Hilbert-space blocks

The slot count here is `d+1`, as in the vendored formalisation. The top power
of its forward shift is exactly the first-to-last matrix unit. The last lemma
computes the surviving term of the top power in those same slot operators.
-/

noncomputable section

namespace Ubiquitous.Spaceability

open IspMinimal

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Multiplication by the top power discards the diagonal terms of `yOp`,
leaving precisely the tensor of the previous power with the slot matrix unit. -/
theorem lifted_top_power_yOp (d n : ℕ) (t : K →L[ℂ] K) (ht : t^(n+1)=0)
    (u : Fin (d+1) → ℂ) (η : ℂ) :
    (lift d t)^n * (yOp t u η)^d =
      η^d • ((sing (Fin.last d)).comp ((t^n).comp (prj 0))) := by
  let diag := coord (fun i : Fin (d+1) => u i • (1 : K →L[ℂ] K))
  have hy : yOp t u η = lift d t * diag + η • shift d K := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    simp [yOp_apply, diag, lift_apply, coord_apply, mul_apply_eq_comp]
  have hc : Commute (lift d t) (η • shift d K) := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    induction i using Fin.cases with
    | zero => simp [mul_apply_eq_comp, lift_apply]
    | succ j => simp [mul_apply_eq_comp, lift_apply]
  have hn : (lift d t)^(n+1) = 0 := by rw [lift_pow, ht, lift_zero]
  have ha (k : ℕ) (v : Pw d K) :
      ((η • shift d K)^k) v = η^k • (((shift d K)^k) v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ' (shift d K),mul_apply_eq_comp,mul_apply_eq_comp,
        smul_apply,ih,map_smul,smul_smul,pow_succ']
  rw [hy, top_power_removes_diagonal _ _ _ n hn hc]
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp,ha,map_smul,shift_top_is_matrix_unit,lift_pow,smul_apply]
  congr 1
  apply PiLp.ext
  intro i
  simp only [ContinuousLinearMap.comp_apply,prj_apply,lift_apply,sing_apply]
  split <;> simp_all

/-- The top power of the actual rectangular chain is a scalar times the
first-to-last corner of the previous top power. -/
theorem rectangular_slot_top_power (d q : ℕ) (hq : 1 ≤ q) (t : Operator K)
    (ht : t^q=0) (u : Fin (d+1) → ℂ) (η ε : ℂ) (S : Operator (Pw d K))
    (hynil : (yOp t u η)^(d+1)=0) (hS : S^q=ε • yOp t u η) (e : Pw d K)
    (hspan : Submodule.span ℂ (Set.range fun ij : Fin q × Fin (d+1) =>
      ((lift d t)^ij.1.val) (((yOp t u η)^ij.2.val) e)) = ⊤)
    (hcoord : ∀ i j : ℕ, i<q → (S^i) (((yOp t u η)^j) e) =
      ((lift d t)^i) (((yOp t u η)^j) e)) :
    S^(q*(d+1)-1) = ((ε*η)^d) • slotCorner d (t^(q-1)) := by
  have hx : (lift d t)^q=0 := by rw [lift_pow, ht, lift_zero]
  have hq' : q-1+1=q := by omega
  have hh := rectangular_top_power (lift d t) (yOp t u η) S q (d+1) hq (by omega) ε e
    (yOp_commute t u η) hx hynil hS hspan hcoord
  simp only [Nat.add_sub_cancel] at hh
  rw [hh, lifted_top_power_yOp d (q-1) t (by rwa [hq']) u η, smul_smul, mul_pow]
  rfl

/-- Positive real step scalars cancel under top-power normalisation. -/
theorem normalised_slot_top_power (d k j : ℕ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (S : Operator (Pw d K)) (t : Operator K)
    (h : S^k = (((ε : ℂ)*(η : ℂ))^d) • slotCorner d (t^j)) :
    ((‖S^k‖ : ℂ)⁻¹) • (S^k) = slotCorner d (((‖t^j‖ : ℂ)⁻¹) • (t^j)) := by
  let c : ℝ := (ε*η)^d
  have hc : 0 < c := pow_pos (mul_pos hε hη) _
  have hs : S^k = (c:ℂ) • slotCorner d (t^j) := by simpa [c] using h
  rw [hs, norm_smul, norm_slotCorner, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
    Complex.ofReal_mul, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hc.ne'),
    mul_one, slotCorner_smul]

end Ubiquitous.Spaceability
