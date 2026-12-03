import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Nilpotent block approximants

On the Hilbertian sum of `n+1` copies of a Hilbert space, the forward
block shift with weight `A` is nilpotent, has norm at most `‖A‖`, and
approximates `A` on constant vectors. Its Hilbert-space adjoint has the
same approximation property for `A.adjoint`. The two squared error
identities below are exact.
-/

noncomputable section

open scoped BigOperators ComplexInnerProductSpace

namespace Ubiquitous.Density

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A Hilbertian sum with one more coordinate than the displayed index. -/
abbrev Blocks (n : ℕ) (H : Type*) := PiLp 2 (fun _ : Fin (n+1) => H)

private def assemble {n : ℕ} (L : Fin (n+1) → Blocks n H →L[ℂ] H) :
    Blocks n H →L[ℂ] Blocks n H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n+1) => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi L)

private theorem assemble_apply {n : ℕ} (L : Fin (n+1) → Blocks n H →L[ℂ] H)
    (x : Blocks n H) (i : Fin (n+1)) : assemble L x i = L i x := rfl

def forward (A : H →L[ℂ] H) (n : ℕ) : Blocks n H →L[ℂ] Blocks n H :=
  assemble (Fin.cons 0 (fun j : Fin n =>
    A.comp (PiLp.proj 2 (fun _ : Fin (n+1) => H) j.castSucc)))

def backward (A : H →L[ℂ] H) (n : ℕ) : Blocks n H →L[ℂ] Blocks n H :=
  assemble (Fin.snoc (fun j : Fin n =>
    A.comp (PiLp.proj 2 (fun _ : Fin (n+1) => H) j.succ)) 0)

@[simp] theorem forward_zero (A : H →L[ℂ] H) (n : ℕ) (x : Blocks n H) :
    forward A n x 0 = 0 := by simp [forward, assemble_apply]

@[simp] theorem forward_succ (A : H →L[ℂ] H) (n : ℕ) (x : Blocks n H) (i : Fin n) :
    forward A n x i.succ = A (x i.castSucc) := by simp [forward, assemble_apply]

@[simp] theorem backward_last (A : H →L[ℂ] H) (n : ℕ) (x : Blocks n H) :
    backward A n x (Fin.last n) = 0 := by simp [backward, assemble_apply]

@[simp] theorem backward_castSucc (A : H →L[ℂ] H) (n : ℕ) (x : Blocks n H) (i : Fin n) :
    backward A n x i.castSucc = A (x i.succ) := by simp [backward, assemble_apply]

/-- The first `k` coordinates vanish after `k` applications. -/
theorem forward_pow_apply_eq_zero (A : H →L[ℂ] H) (n k : ℕ)
    (x : Blocks n H) (i : Fin (n+1)) (hi : i.val < k) :
    ((forward A n)^k) x i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ']
    change forward A n (((forward A n)^k) x) i = 0
    revert hi
    refine Fin.cases (by simp) (fun j hj => ?_) i
    rw [forward_succ, ih j.castSucc (by simpa using hj), map_zero]

theorem forward_pow_eq_zero (A : H →L[ℂ] H) (n : ℕ) :
    (forward A n)^(n+1) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  exact forward_pow_apply_eq_zero A n (n+1) x i i.isLt

theorem forward_norm_le (A : H →L[ℂ] H) (n : ℕ) : ‖forward A n‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2 _ (forward A n x), PiLp.norm_sq_eq_of_L2 _ x,
    Fin.sum_univ_succ (fun i => ‖forward A n x i‖ ^ 2),
    Fin.sum_univ_castSucc (fun i => ‖x i‖ ^ 2)]
  simp only [forward_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, forward_succ]
  calc
    _ ≤ ∑ j : Fin n, ‖A‖^2 * ‖x j.castSucc‖^2 := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [mul_pow] using
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg _))).mpr
          (A.le_opNorm (x j.castSucc))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

theorem forward_adjoint [CompleteSpace H] (A : H →L[ℂ] H) (n : ℕ) :
    (forward A n).adjoint = backward A.adjoint n := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_right ℂ
  intro x
  rw [(forward A n).adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_succ (fun i => ⟪y i, forward A n x i⟫),
    Fin.sum_univ_castSucc (fun i => ⟪backward A.adjoint n y i, x i⟫)]
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- An unnormalised diagonal vector. Its norm is `√(n+1) ‖x‖`. -/
def diagonal (n : ℕ) (x : H) : Blocks n H := WithLp.toLp 2 (fun _ => x)

@[simp] theorem diagonal_apply (n : ℕ) (x : H) (i : Fin (n+1)) :
    diagonal n x i = x := rfl

theorem diagonal_norm_sq (n : ℕ) (x : H) :
    ‖diagonal n x‖^2 = (n+1 : ℝ) * ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [nsmul_eq_mul]

theorem forward_diagonal_error_sq (A : H →L[ℂ] H) (n : ℕ) (x : H) :
    ‖forward A n (diagonal n x) - diagonal n (A x)‖^2 = ‖A x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp

theorem adjoint_diagonal_error_sq [CompleteSpace H] (A : H →L[ℂ] H) (n : ℕ) (x : H) :
    ‖(forward A n).adjoint (diagonal n x) - diagonal n (A.adjoint x)‖^2 =
      ‖A.adjoint x‖^2 := by
  rw [forward_adjoint, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
  simp

private def scale (n : ℕ) : ℂ := ((Real.sqrt (n+1 : ℝ) : ℂ))⁻¹

private theorem scale_sq (n : ℕ) : ‖scale n‖^2 = (n+1 : ℝ)⁻¹ := by
  simp [scale, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (n+1 : ℝ))]

/-- The isometric diagonal embedding, used to identify the original
space with a subspace of each block model. -/
def normalisedDiagonal (n : ℕ) (x : H) : Blocks n H := diagonal n (scale n • x)

theorem normalisedDiagonal_norm (n : ℕ) (x : H) : ‖normalisedDiagonal n x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [normalisedDiagonal, diagonal_norm_sq, norm_smul, mul_pow, scale_sq]
  field_simp

theorem normalisedDiagonal_isometry (n : ℕ) : Isometry (normalisedDiagonal (H := H) n) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have h : normalisedDiagonal n x - normalisedDiagonal n y = normalisedDiagonal n (x-y) := by
    apply PiLp.ext
    intro i
    simp [normalisedDiagonal, smul_sub]
  rw [h, normalisedDiagonal_norm]

/-- Both squared errors are of order `1/(n+1)` on the same isometric
copy of the original Hilbert space. -/
theorem normalisedDiagonal_errors [CompleteSpace H] (A : H →L[ℂ] H) (n : ℕ) (x : H) :
    ‖forward A n (normalisedDiagonal n x) - normalisedDiagonal n (A x)‖^2 =
      ‖A x‖^2 / (n+1 : ℝ) ∧
    ‖(forward A n).adjoint (normalisedDiagonal n x) - normalisedDiagonal n (A.adjoint x)‖^2 =
      ‖A.adjoint x‖^2 / (n+1 : ℝ) := by
  constructor
  · unfold normalisedDiagonal
    rw [← A.map_smul, forward_diagonal_error_sq, A.map_smul, norm_smul, mul_pow, scale_sq]
    ring
  · unfold normalisedDiagonal
    rw [← A.adjoint.map_smul, adjoint_diagonal_error_sq, A.adjoint.map_smul, norm_smul,
      mul_pow, scale_sq]
    ring

end Ubiquitous.Density
