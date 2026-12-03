import Ubiquitous.WeakClosureTower
import Ubiquitous.TensorPolicyBounds

/-! # Weak operator closure estimates on the chosen history-dependent tower -/

noncomputable section

open Set Filter IspMinimal
open scoped InnerProductSpace ComplexConjugate Topology

namespace Ubiquitous.WeakClosure
open Spaceability Spaceability.TensorWords

private theorem lift_adjoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (d : ℕ) (T : Operator E) : (lift d T).adjoint = lift d T.adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _ => (T.adjoint_inner_right (y i) (x i)).symm)

private theorem step_diagonal_adjoint {n : ℕ} {a b : Level} {l : Link n a b}
    (c : StepCoordinates n a b l) (T : Operator a.K) : (c.diagonal T).adjoint = c.diagonal T.adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply c.repr.injective
  have eq (F : Operator a.K) (z : b.K) : c.repr (c.diagonal F z) = lift c.d F (c.repr z) :=
    c.repr.apply_symm_apply _
  rw [transported_adjoint c.repr _ _ (eq T), eq, lift_adjoint]

private theorem levelTop_norm_le (a : Level) : ‖levelTop a‖ ≤ 1 := by
  let X := a.T^(a.q-1)
  change ‖(‖X‖ : ℂ)⁻¹ • X‖ ≤ 1
  by_cases h : X = 0
  · simp [h]
  · simp [norm_smul, norm_ne_zero_iff.mpr h]

variable (P : HistoryPolicy)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {J : ∀ n, (P.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed P.tower.V J)

/-- The actual normalised powers in the adaptive tower realise all finite
coordinate functionals by weakly null pairs. -/
theorem policy_coordinate_pairs :
    let A := policyModel (H := H) (J := J) P hJ
    ∀ (c : Coefficients) (n : ℕ), ∃ x y : ℕ → H,
      (∀ k, ‖x k‖ = 1 ∧ ‖y k‖ ≤ ‖c‖) ∧
      (∀ k i, ⟪y k,A i (x k)⟫_ℂ = if i ≤ n then conj (c i) else 0) ∧
      (∀ z, Tendsto (fun k => ⟪z,x k⟫_ℂ) atTop (𝓝 0)) ∧
      (∀ z, Tendsto (fun k => ⟪z,y k⟫_ℂ) atTop (𝓝 0)) := by
  choose W horth hW using fun n => exists_perpendicular_slot (P.coordinates n).d (P.coordinates n).two_le_d
    (P.coordinates n).repr (P.tower.V n) (P.coordinates n).embed_eq
  apply canonical_model_coordinate_pairs P.amplifications hJ (fun n => step_diagonal_adjoint (P.coordinates n))
    (fun n => (P.coordinates n).d) (fun n => (P.coordinates n).two_le_d) (policyChart P)
    (fun i => levelTop (P.level (i+1))) (fun _ _ hi => policyChart_iter_top P hi)
    W horth
  intro n F x
  exact hW n F (P.amplifications.up n F) (fun _ => (P.coordinates n).repr.apply_symm_apply _) x

/-- Each actual word mask loses the squared-amplitude factor 1/2 at the
next reference embedding, for both choices of endpoint. -/
private theorem policy_support_step (n : ℕ) (x : (P.level (n+1)).K) :
    let S := fun i => levelTop (P.level (i+1))
    ‖(S (n+1)).adjoint (S (n+1) ((P.link (n+1)).V x))‖ = ‖isq2‖*‖(S n).adjoint (S n x)‖ ∧
    ‖S (n+1) ((S (n+1)).adjoint ((P.link (n+1)).V x))‖ = ‖isq2‖*‖S n ((S n).adjoint x)‖ := by
  let S := fun i => levelTop (P.level (i+1))
  let c := P.coordinates (n+1)
  have e (z : (P.level (n+1+1)).K) : c.repr (S (n+1) z) = slotCorner c.d (S n) (c.repr z) :=
    selected_normalised_top_power c z
  have e' := transported_adjoint c.repr (S (n+1)) (slotCorner c.d (S n)) e
  have h := slot_support_norms c.d (by have := c.two_le_d; omega) (S n) x
  change ‖(S (n+1)).adjoint (S (n+1) ((P.link (n+1)).V x))‖ = _ ∧
    ‖S (n+1) ((S (n+1)).adjoint ((P.link (n+1)).V x))‖ = _
  constructor
  · rw [← c.repr.norm_map, e', e, c.embed_eq]; exact h.1
  · rw [← c.repr.norm_map, e, e', c.embed_eq]; exact h.2

/-- Every summable perturbation of the chosen model satisfies both uniform
finite-tail hypotheses used in the final assembly. -/
theorem policy_finite_evaluation_tails (B : ℕ → Operator H) (e : ℕ → ℝ) (he : Summable e)
    (hB : ∀ i, ‖B i-policyModel (H := H) (J := J) P hJ i‖ ≤ e i) :
    ∀ x : H, ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ n (a : Coefficients), ‖a‖=1 →
      ∀ᶠ j in atTop,
        ‖(∑ i ∈ Finset.range j, a i • B i x)-∑ i ∈ Finset.range n, a i • B i x‖ ≤ r n ∧
        ‖(∑ i ∈ Finset.range j, conj (a i) • (B i).adjoint x)-
          ∑ i ∈ Finset.range n, conj (a i) • (B i).adjoint x‖ ≤ r n := by
  let A := policyModel (H := H) (J := J) P hJ
  let S := fun i => levelTop (P.level (i+1))
  have hstar n (F : Operator (P.level n).K) : (P.amplifications.up n F).adjoint = P.amplifications.up n F.adjoint :=
    step_diagonal_adjoint (P.coordinates n) F
  have hh := canonical_supports_tendsto_zero P.amplifications hJ hstar S (fun n => levelTop_norm_le _)
    (policy_support_step P)
  have hf := model_factors_through_support_projections P.amplifications hJ hstar (fun n => (P.coordinates n).d)
    (policyChart P) S (fun _ _ hi => policyChart_iter_top P hi)
  apply finite_evaluation_tails A B (fun n => (A n).adjoint * A n)
    (fun n => A n * (A n).adjoint) 2 (by norm_num) _ hh.1 hh.2 hf.1 hf.2 e he hB
  intro a ha s
  have hbound := (policyModel_bounds (H := H) (J := J) P hJ a s).2
  have hnorm : coefficientNorm a s ≤ ‖a‖ := by
    have hsq : (coefficientNorm a s)^2 ≤ ‖a‖^2 := by
      rw [coefficientNorm_sq]
      simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) a s
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg a)).mp hsq
  rw [ha] at hnorm
  linarith

end Ubiquitous.WeakClosure
