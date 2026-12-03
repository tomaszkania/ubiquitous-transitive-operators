import Ubiquitous.SpaceabilityEstimates
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Tail products and the transfer of the finite polynomial tests -/

noncomputable section
open Filter Finset Polynomial
open scoped BigOperators Topology Polynomial
namespace Ubiquitous.Spaceability

section Tail
variable {A : Type*} [NormedRing A]

private theorem sum_mul_latest (g : ℕ → A) (κ : ℕ → ℝ)
    (hg : ∀ i j, ‖g i*g j‖ ≤ κ (max i j)) (s : Finset ℕ) (j : ℕ)
    (hs : ∀ i ∈ s, i ≤ j) :
    ‖(∑ i ∈ s, g i)*g j‖ ≤ s.card*κ j ∧ ‖g j*(∑ i ∈ s, g i)‖ ≤ s.card*κ j := by
  constructor
  · rw [sum_mul]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ s, κ j := sum_le_sum fun i hi => by simpa [max_eq_right (hs i hi)] using hg i j
      _ = _ := by simp
  · rw [mul_sum]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ s, κ j := sum_le_sum fun i hi => by simpa [max_eq_left (hs i hi)] using hg j i
      _ = _ := by simp

/-- Count by the larger index, first on the finite interval `[n,m)`. -/
theorem finite_tail_product_bound (g : ℕ → A) (κ : ℕ → ℝ)
    (hκ : ∀ j, 0 ≤ κ j) (hg : ∀ i j, ‖g i*g j‖ ≤ κ (max i j))
    (n m : ℕ) (hnm : n ≤ m) :
    ‖(∑ i ∈ range n, g i)*(∑ i ∈ Ico n m, g i)‖ + ‖(∑ i ∈ Ico n m, g i)^2‖ ≤
      ∑ j ∈ Ico n m, 2*((j:ℝ)+1)*κ j := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    let P := ∑ i ∈ range n, g i
    let L := ∑ i ∈ Ico n m, g i
    have hp : ‖P*g m‖ ≤ (n:ℝ)*κ m := by
      simpa [P] using (sum_mul_latest g κ hg (range n) m (fun i hi => (mem_range.mp hi).le.trans hm)).1
    have hl := sum_mul_latest g κ hg (Ico n m) m (fun i hi => (mem_Ico.mp hi).2.le)
    have hl₁ : ‖L*g m‖ ≤ ((m:ℝ)-n)*κ m := by simpa [L,Nat.cast_sub hm] using hl.1
    have hl₂ : ‖g m*L‖ ≤ ((m:ℝ)-n)*κ m := by simpa [L,Nat.cast_sub hm] using hl.2
    have hsq : ‖g m*g m‖ ≤ κ m := by simpa using hg m m
    rw [sum_Ico_succ_top hm, sum_Ico_succ_top hm]
    change ‖P*(L+g m)‖+‖(L+g m)^2‖ ≤ _
    have h1 : ‖P*(L+g m)‖ ≤ ‖P*L‖+‖P*g m‖ := by rw [mul_add]; apply norm_add_le
    have h2 : ‖(L+g m)^2‖ ≤ ‖L^2‖+‖L*g m‖+‖g m*L‖+‖g m*g m‖ := by
      rw [show (L+g m)^2 = L^2+L*g m+g m*L+g m*g m by noncomm_ring]
      calc
        _ ≤ ‖L^2+L*g m+g m*L‖+‖g m*g m‖ := norm_add_le _ _
        _ ≤ (‖L^2+L*g m‖+‖g m*L‖)+‖g m*g m‖ := by gcongr; apply norm_add_le
        _ ≤ _ := by gcongr; apply norm_add_le
    change ‖P*L‖+‖L^2‖ ≤ _ at ih
    nlinarith [hκ m, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hκ m)]

/-- Pass to the norm-convergent series using the finite interval budgets. -/
theorem tail_product_bound (g : ℕ → A) (κ : ℕ → ℝ) (U : A) (hu : HasSum g U)
    (hκ : ∀ j, 0 ≤ κ j) (hg : ∀ i j, ‖g i*g j‖ ≤ κ (max i j)) (n : ℕ) {D : ℝ}
    (hd : ∀ m ≥ n, ∑ j ∈ Ico n m, 2*((j:ℝ)+1)*κ j ≤ D) :
    let S := ∑ i ∈ range n, g i
    ‖S*(U-S)‖ + ‖(U-S)^2‖ ≤ D := by
  let S := ∑ i ∈ range n, g i
  have hl : Tendsto (fun m => ∑ i ∈ Ico n m, g i) atTop (𝓝 (U-S)) := by
    apply (hu.tendsto_sum_nat.sub_const S).congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    change (∑ i ∈ range m, g i) - S = _
    rw [← sum_range_add_sum_Ico g hm]
    dsimp [S]
    abel
  apply le_of_tendsto ((hl.const_mul S).norm.add (hl.pow 2).norm)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (finite_tail_product_bound g κ hκ hg n m hm).trans (hd m hm)

/-- Coefficients of modulus at most one preserve the product majorant. -/
theorem scaled_product_bound [NormedAlgebra ℂ A] (B : ℕ → A) (a : ℕ → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (κ : ℕ → ℝ) (hg : ∀ i j, ‖B i * B j‖ ≤ κ (max i j))
    (i j : ℕ) : ‖(a i • B i)*(a j • B j)‖ ≤ κ (max i j) := by
  rw [smul_mul_assoc, mul_smul_comm, norm_smul, norm_smul]
  calc
    _ ≤ 1 * (1 * ‖B i*B j‖) := by gcongr <;> apply ha
    _ ≤ _ := by simpa using hg i j

end Tail

/-- The coefficient weight controlling a second-order polynomial on the
closed ball of radius `C`. -/
def secondOrderCost (q : ℂ[X]) (C : ℝ) : ℝ :=
  ∑ i ∈ q.support, ‖q.coeff i‖ * (i:ℝ) * C^(i-2)

/-- The small mixed products control the evaluation of a varying polynomial
by its explicit coefficient weight. -/
theorem polynomial_tail_estimate {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    (U S : A) (q : ℂ[X]) (hq : X^2 ∣ q) {C D : ℝ} (hC : 0 ≤ C)
    (hU : ‖U‖ ≤ C) (hS : ‖S‖ ≤ C) (hcomm : Commute S U)
    (hmix : ‖S*(U-S)‖ + ‖(U-S)^2‖ ≤ D) :
    ‖aeval U q-aeval S q‖ ≤ secondOrderCost q C * D := by
  have hD : 0 ≤ D := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hmix
  have hH : (U-S)*U = S*(U-S)+(U-S)^2 := by
    have hc : Commute (U-S) S := hcomm.symm.sub_left (Commute.refl S)
    calc
      _ = (U-S)*(S+(U-S)) := congrArg (fun t => (U-S)*t) (by abel)
      _ = _ := by rw [mul_add, hc.eq, sq]
  have hl : ‖(U-S)*U‖ ≤ D := by rw [hH]; exact (norm_add_le _ _).trans hmix
  have hr : ‖S*(U-S)‖ ≤ D := (le_add_of_nonneg_right (norm_nonneg _)).trans hmix
  have he (V : A) : aeval V q = ∑ i ∈ q.support, q.coeff i • V^i := by
    calc
      _ = aeval V (∑ i ∈ q.support, monomial i (q.coeff i)) := congrArg _ q.as_sum_support
      _ = _ := by simp [aeval_monomial, Algebra.smul_def]
  rw [he, he, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [secondOrderCost, sum_mul]
  apply sum_le_sum
  intro i hi
  have hi2 : 2 ≤ i := by
    by_contra! h
    exact (Polynomial.mem_support_iff.mp hi) (X_pow_dvd_iff.mp hq i h)
  have hk := mixed_power_estimate U S hC hD hU hS hl hr (i-2)
  have heq : i-2+2=i := Nat.sub_add_cancel hi2
  have heq' : ((i-2 : ℕ):ℝ)+2 = i := by exact_mod_cast heq
  rw [heq,heq'] at hk
  rw [← smul_sub, norm_smul]
  exact (mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans_eq (by ring)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]

/-- Norm-convergent combinations of a commuting family inherit strong
polynomial limits from the finite endpoint tests, even when their degrees
and coefficients grow. All quantitative conditions need hold only eventually. -/
theorem strongPolynomialLimit_of_tail_tests (g : ℕ → Operator H) (U B : Operator H)
    (hu : HasSum g U) (hc : ∀ i j, Commute (g i) (g j))
    (κ : ℕ → ℝ) (hκ : ∀ j, 0 ≤ κ j) (hg : ∀ i j, ‖g i*g j‖ ≤ κ (max i j))
    (q : ℕ → ℂ[X]) (E V : ℕ → Operator H) (D e : ℕ → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hU : ‖U‖ ≤ C)
    (hfinite : ∀ᶠ n in atTop,
      X^2 ∣ q n ∧ ‖∑ i ∈ range n, g i‖ ≤ C ∧
      (∀ m ≥ n, ∑ j ∈ Ico n m, 2*((j:ℝ)+1)*κ j ≤ D n) ∧
      ‖aeval (∑ i ∈ range n, g i) (q n)-E n*V n‖ ≤ e n)
    (hsmall : Tendsto (fun n => secondOrderCost (q n) C * D n + e n) atTop (𝓝 0))
    (hV : Tendsto V atTop (𝓝 B)) (hE : ∀ x, Tendsto (fun n => E n x) atTop (𝓝 x))
    (hbound : ∀ n, ‖E n‖ ≤ 1) : StrongPolynomialLimit U B := by
  apply strongPolynomialLimit_of_endpoint_compressions U B q E V _ hV hE hbound
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _ hsmall
  filter_upwards [hfinite] with n hn
  obtain ⟨hq,hS,hD,he⟩ := hn
  let S := ∑ i ∈ range n, g i
  have hcomm : Commute S U := by
    rw [← hu.tsum_eq]
    exact Commute.tsum_right S (fun j => Commute.sum_left (range n) g _ (fun i _ => hc i j))
  have ht := polynomial_tail_estimate U S (q n) hq hC hU hS hcomm
    (tail_product_bound g κ U hu hκ hg n hD)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (aeval S (q n)) _).trans (add_le_add ht he)


end Ubiquitous.Spaceability
