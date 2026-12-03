import Ubiquitous.SpaceabilityTailBudget
import Ubiquitous.SpaceabilityFiniteTop

/-! # Transport of a finite-block interpolant to the actual prefix -/

noncomputable section
open Filter Finset Polynomial
open scoped BigOperators Topology Polynomial
namespace Ubiquitous.Spaceability

section Powers
variable {A : Type*} [NormedRing A] [NormOneClass A]

private theorem power_lipschitz_succ (U S : A) {C : ℝ} (hC : 0 ≤ C)
    (hu : ‖U‖ ≤ C) (hs : ‖S‖ ≤ C) (n : ℕ) :
    ‖U^(n+1)-S^(n+1)‖ ≤ ((n:ℝ)+1)*C^n*‖U-S‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : U^(n+1+1)-S^(n+1+1) = (U^(n+1)-S^(n+1))*U+S^(n+1)*(U-S) := by
      rw [pow_succ U (n+1),pow_succ S (n+1)]; noncomm_ring
    rw [he]
    calc
      _ ≤ ‖U^(n+1)-S^(n+1)‖*‖U‖+‖S^(n+1)‖*‖U-S‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (((n:ℝ)+1)*C^n*‖U-S‖)*C+C^(n+1)*‖U-S‖ := by
        apply add_le_add
        · exact mul_le_mul ih hu (norm_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_right ((norm_pow_le S _).trans (pow_le_pow_left₀ (norm_nonneg S) hs _)) (norm_nonneg _)
      _ = _ := by push_cast; rw [pow_succ]; ring

private theorem power_lipschitz (U S : A) {C : ℝ} (hC : 0 ≤ C)
    (hu : ‖U‖ ≤ C) (hs : ‖S‖ ≤ C) (n : ℕ) :
    ‖U^n-S^n‖ ≤ (n:ℝ)*C^(n-1)*‖U-S‖ := by
  cases n with
  | zero => simp
  | succ n => simpa using power_lipschitz_succ U S hC hu hs n

variable [NormedAlgebra ℂ A]

def firstOrderCost (q : ℂ[X]) (C : ℝ) : ℝ :=
  ∑ i ∈ q.support, ‖q.coeff i‖ * (i:ℝ) * C^(i-1)

theorem polynomial_lipschitz (U S : A) (q : ℂ[X]) {C : ℝ} (hC : 0 ≤ C)
    (hu : ‖U‖ ≤ C) (hs : ‖S‖ ≤ C) :
    ‖aeval U q - aeval S q‖ ≤ firstOrderCost q C * ‖U-S‖ := by
  have he (V : A) : aeval V q = ∑ i ∈ q.support, q.coeff i • V^i := by
    calc
      _ = aeval V (∑ i ∈ q.support, monomial i (q.coeff i)) := congrArg _ q.as_sum_support
      _ = _ := by simp [aeval_monomial, Algebra.smul_def]
  rw [he, he, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [firstOrderCost, sum_mul]
  apply sum_le_sum
  intro i _
  rw [← smul_sub, norm_smul]
  exact (mul_le_mul_of_nonneg_left (power_lipschitz U S hC hu hs i) (norm_nonneg _)).trans_eq (by ring)

/-- Coefficients here include the normalising denominators of the monomials. -/
def powerPrefix (w : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) (S : A) : A :=
  ∑ i ∈ range n, w i • S^(m i)

def prefixSlope (w : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) : ℝ := ∑ i ∈ range n, ‖w i‖*(m i:ℝ)

theorem powerPrefix_distance (w : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) (T S : A)
    (hT : ‖T‖ ≤ 1) (hS : ‖S‖ ≤ 1) :
    ‖powerPrefix w m n T - powerPrefix w m n S‖ ≤ prefixSlope w m n * ‖T-S‖ := by
  rw [powerPrefix,powerPrefix, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [prefixSlope,sum_mul]
  apply sum_le_sum
  intro i _
  rw [← smul_sub,norm_smul]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left (power_lipschitz T S zero_le_one hT hS (m i)) (norm_nonneg (w i))

/-- When all sums of exponents with the newest monomial exceed the
nilpotence threshold, that monomial vanishes from second-order tests. -/
theorem polynomial_ignore_top_power (w : ℕ → ℂ) (m : ℕ → ℕ) (n d : ℕ) (S : A)
    (hd : S^d = 0) (hm : ∀ i ≤ n, d ≤ m i + m n) (q : ℂ[X]) (hq : X^2 ∣ q) :
    aeval (powerPrefix w m (n+1) S) q = aeval (powerPrefix w m n S) q := by
  let v (i : ℕ) := w i • S^(m i)
  have hann (i : ℕ) (hi : i ≤ n) : v i*v n = 0 ∧ v n*v i = 0 := by
    have hpow : S^(m i+m n) = 0 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (hm i hi)
      rw [hk,pow_add,hd,zero_mul]
    constructor
    · simp [v,smul_mul_assoc,mul_smul_comm,← pow_add,hpow]
    · simp [v,smul_mul_assoc,mul_smul_comm,← pow_add,Nat.add_comm (m n),hpow]
  have hl : (∑ i ∈ range n, v i)*v n=0 := by
    rw [sum_mul]; exact sum_eq_zero (fun i hi => (hann i (mem_range.mp hi).le).1)
  have hr : v n*(∑ i ∈ range n, v i)=0 := by
    rw [mul_sum]; exact sum_eq_zero (fun i hi => (hann i (mem_range.mp hi).le).2)
  obtain ⟨p,rfl⟩ := hq
  change aeval (∑ i ∈ range (n+1), v i) _ = aeval (∑ i ∈ range n, v i) _
  rw [sum_range_succ,mul_comm (X^2) p]
  exact quadratic_polynomial_ignore_top _ _ hl hr (hann n le_rfl).1 p

/-- Interpolation at the nilpotent model transfers to the corresponding
finite prefix of the limiting operator, including the newest monomial. -/
theorem transfer_finite_prefix (w : ℕ → ℂ) (m : ℕ → ℕ) (n d : ℕ) (T S Y : A)
    (hT : ‖T‖ ≤ 1) (hS : ‖S‖ ≤ 1) (hd : S^d = 0) (hm : ∀ i ≤ n, d ≤ m i+m n)
    (q : ℂ[X]) (hq : X^2 ∣ q) {Γ δ : ℝ} (hΓ : 1 ≤ Γ) (hδ : δ ≤ 1)
    (hcost : firstOrderCost q 4 ≤ Γ) (hP : ‖powerPrefix w m (n+1) T‖ ≤ 3)
    (htrack : Γ * prefixSlope w m (n+1) * ‖T-S‖ ≤ δ)
    (hfinite : ‖aeval (powerPrefix w m n S) q - Y‖ ≤ δ) :
    secondOrderCost q 3 ≤ Γ ∧ ‖aeval (powerPrefix w m (n+1) T) q-Y‖ ≤ 2*δ := by
  let P := powerPrefix w m (n+1) T
  let R := powerPrefix w m (n+1) S
  have hPR := powerPrefix_distance w m (n+1) T S hT hS
  change ‖P-R‖ ≤ _ at hPR
  have hP' : ‖P‖ ≤ 3 := hP
  have hδ' : Γ*‖P-R‖ ≤ δ := (mul_le_mul_of_nonneg_left hPR (by linarith)).trans (by simpa [mul_assoc] using htrack)
  have hsmall : ‖P-R‖ ≤ 1 := by
    calc
      _ ≤ Γ*‖P-R‖ := by simpa using mul_le_mul_of_nonneg_right hΓ (norm_nonneg (P-R))
      _ ≤ _ := hδ'.trans hδ
  have hr : ‖R‖ ≤ 4 := by
    have := norm_sub_norm_le R P
    rw [norm_sub_rev] at this
    linarith
  have hL : ‖aeval P q-aeval R q‖ ≤ δ := (polynomial_lipschitz P R q (by norm_num : (0:ℝ)≤4)
    (by linarith) hr).trans ((mul_le_mul_of_nonneg_right hcost (norm_nonneg _)).trans hδ')
  have hR : ‖aeval R q-Y‖ ≤ δ := by
    change ‖aeval (powerPrefix w m (n+1) S) q-Y‖ ≤ δ
    rw [polynomial_ignore_top_power w m n d S hd hm q hq]
    exact hfinite
  exact ⟨(secondOrderCost_three_le q).trans hcost,
    (norm_sub_le_norm_sub_add_norm_sub _ (aeval R q) _).trans (by linarith)⟩

end Powers
end Ubiquitous.Spaceability
