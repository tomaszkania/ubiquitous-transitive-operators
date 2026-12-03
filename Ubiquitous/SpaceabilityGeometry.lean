import Ubiquitous.SpaceabilitySpan
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The finite Hilbert-space norm estimate for the normalised top powers

The estimate separates the two geometric facts about the matrix units: one
part has orthogonal ranges, and the adjoints of the complementary parts have
orthogonal ranges. The lower bound tests the sum at one unit vector.
-/

noncomputable section

namespace Ubiquitous.Spaceability

open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem weighted_norm_sq (a : ℕ → ℂ) (v : ℕ → H) (s : Finset ℕ)
    (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, a i • v i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 * ‖v i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hort : ⟪a j • v j, ∑ i ∈ s, a i • v i⟫_ℂ = 0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have hne : j ≠ i := fun e => hj (e ▸ hi)
      simp [inner_smul_left, inner_smul_right, hv j (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) hne]
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    calc
      _ = ‖a j • v j‖ ^ 2 + ‖∑ i ∈ s, a i • v i‖ ^ 2 := by
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hort
      _ = _ := by
        rw [ih (fun i hi l hl hne => hv i (Finset.mem_insert_of_mem hi) l (Finset.mem_insert_of_mem hl) hne),
          norm_smul, mul_pow]

/-- Contractions with orthogonal ranges satisfy the row estimate. -/
theorem orthogonal_range_sum_bound (A : ℕ → Operator H) (a : ℕ → ℂ) (s : Finset ℕ)
    (hn : ∀ i ∈ s, ‖A i‖ ≤ 1)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y, ⟪A i x, A j y⟫_ℂ = 0) :
    ‖∑ i ∈ s, a i • A i‖ ≤ coefficientNorm a s := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hact : (∑ i ∈ s, a i • A i) x = ∑ i ∈ s, a i • A i x := by simp
  rw [hact]
  have he := weighted_norm_sq a (fun i => A i x) s (fun i hi j hj hij => ho i hi j hj hij x x)
  have hsq : (∑ i ∈ s, ‖a i‖ ^ 2 * ‖A i x‖ ^ 2) ≤ (coefficientNorm a s * ‖x‖)^2 := by
    rw [mul_pow, coefficientNorm_sq, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hb : ‖A i x‖ ≤ ‖x‖ := ((A i).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hn i hi) (norm_nonneg x))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp (he.le.trans hsq)

/-- The two-sided estimate used in the paper. The witnesses `B` and `C` are
obtained by splitting each top matrix unit according to the next tensor slot. -/
theorem finite_model_bound [CompleteSpace H] (A B C : ℕ → Operator H) (a : ℕ → ℂ) (s : Finset ℕ)
    (hsplit : ∀ i ∈ s, A i = B i + C i)
    (hB : ∀ i ∈ s, ‖B i‖ ≤ 1) (hC : ∀ i ∈ s, ‖C i‖ ≤ 1)
    (hR : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y, ⟪B i x, B j y⟫_ℂ = 0)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y, ⟪(C i).adjoint x, (C j).adjoint y⟫_ℂ = 0)
    (z : H) (hz : ‖z‖ = 1) (hAz : ∀ i ∈ s, ‖A i z‖ = 1)
    (hOrth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪A i z, A j z⟫_ℂ=0) :
    coefficientNorm a s ≤ ‖∑ i ∈ s, a i • A i‖ ∧ ‖∑ i ∈ s, a i • A i‖ ≤ 2 * coefficientNorm a s := by
  constructor
  · have he := weighted_norm_sq a (fun i => A i z) s hOrth
    have hn : ‖(∑ i ∈ s, a i • A i) z‖ = coefficientNorm a s := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖(∑ i ∈ s, a i • A i) z‖ ^ 2 = coefficientNorm a s ^ 2
      rw [coefficientNorm_sq]
      simp only [sum_apply, smul_apply, he]
      exact Finset.sum_congr rfl fun i hi => by rw [hAz i hi]; ring
    rw [← hn]
    simpa [hz] using (∑ i ∈ s, a i • A i).le_opNorm z
  · have hbn := orthogonal_range_sum_bound B a s hB hR
    have hcn := orthogonal_range_sum_bound (fun i => (C i).adjoint) (fun i => conj (a i)) s
      (fun i hi => by simpa using hC i hi) hI
    have hconj : coefficientNorm (fun i => conj (a i)) s = coefficientNorm a s := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change coefficientNorm (fun i => conj (a i)) s ^ 2 = coefficientNorm a s ^ 2
      rw [coefficientNorm_sq,coefficientNorm_sq]; simp
    rw [hconj] at hcn
    have hsadj : (∑ i ∈ s, a i • C i).adjoint = ∑ i ∈ s, conj (a i) • (C i).adjoint := by simp [map_smulₛₗ]
    rw [← hsadj, LinearIsometryEquiv.norm_map] at hcn
    have eqsplit : (∑ i ∈ s, a i • A i) = (∑ i ∈ s, a i • B i) + ∑ i ∈ s, a i • C i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i hi => by rw [hsplit i hi, smul_add]
    rw [eqsplit]
    exact (norm_add_le _ _).trans (by linarith)

end Ubiquitous.Spaceability
