import Ubiquitous.SpaceabilityTail
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The geometric schedule for mixed products -/

noncomputable section
open Filter Finset Polynomial
open scoped BigOperators Topology Polynomial
namespace Ubiquitous.Spaceability

/-- The largest coefficient budget encountered up to this level. -/
def runningCoefficientBound (Γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => max 1 (Γ 0)
  | n+1 => max (runningCoefficientBound Γ n) (Γ (n+1))

private theorem running_mono (Γ : ℕ → ℝ) : Monotone (runningCoefficientBound Γ) :=
  monotone_nat_of_le_succ (fun _ => le_max_left _ _)

private theorem le_running (Γ : ℕ → ℝ) (n : ℕ) : Γ n ≤ runningCoefficientBound Γ n := by
  cases n <;> apply le_max_right

private theorem running_pos (Γ : ℕ → ℝ) (n : ℕ) : 0 < runningCoefficientBound Γ n :=
  (zero_lt_one.trans_le (le_max_left 1 (Γ 0))).trans_le (running_mono Γ (Nat.zero_le n))

/-- With `j` numbered from zero, its one-based stage is `j+1`. -/
def geometricProductBudget (Γ : ℕ → ℝ) (j : ℕ) : ℝ :=
  (1/2:ℝ)^j / (16*((j:ℝ)+1)*runningCoefficientBound Γ j)

theorem geometricProductBudget_pos (Γ : ℕ → ℝ) (j : ℕ) : 0 < geometricProductBudget Γ j := by
  have := running_pos Γ j
  dsimp [geometricProductBudget]
  positivity

private theorem sum_geometric_interval (n m : ℕ) :
    ∑ j ∈ Ico n m, (1/2:ℝ)^j ≤ 2*(1/2:ℝ)^n := by
  rw [sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  first | rw [← sum_mul] | rw [← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_right (sum_geometric_two_le (m-n)) (show (0:ℝ)≤(1/2:ℝ)^n by positivity)]

/-- A single choice of later product budgets meets every earlier stage's
absolute tail requirement. -/
theorem geometricProductBudget_tail (Γ : ℕ → ℝ) (n m : ℕ) (hΓ : 0 < Γ n) :
    ∑ j ∈ Ico n m, 2*((j:ℝ)+1)*geometricProductBudget Γ j ≤ (1/2:ℝ)^n/(4*Γ n) := by
  calc
    _ ≤ ∑ j ∈ Ico n m, (1/2:ℝ)^j/(8*Γ n) := by
      apply sum_le_sum
      intro j hj
      have hw : 0 < (j:ℝ)+1 := by positivity
      have hp := running_pos Γ j
      have hΓj := (le_running Γ n).trans (running_mono Γ (mem_Ico.mp hj).1)
      calc
        _ = (1/2:ℝ)^j/(8*runningCoefficientBound Γ j) := by
          dsimp [geometricProductBudget]
          field_simp <;> ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = (∑ j ∈ Ico n m, (1/2:ℝ)^j)/(8*Γ n) := by rw [sum_div]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (sum_geometric_interval n m) hΓ.le]

theorem secondOrderCost_nonneg (q : ℂ[X]) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ secondOrderCost q C := by
  unfold secondOrderCost
  apply sum_nonneg
  intro i _
  positivity

/-- The first-derivative weight used for finite-block norm tracking also
dominates the second-order weight needed after passing to the series. -/
theorem secondOrderCost_three_le (q : ℂ[X]) :
    secondOrderCost q 3 ≤ ∑ i ∈ q.support, ‖q.coeff i‖*(i:ℝ)*4^(i-1) := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) (by norm_num : (3:ℝ)≤4) _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]

/-- Geometric finite-block errors and the chosen coefficient budgets give
strong polynomial approximation for a norm-convergent commuting series. -/
theorem strongPolynomialLimit_of_geometric_tail_tests
    (g : ℕ → Operator H) (U B : Operator H) (hu : HasSum g U) (hc : ∀ i j, Commute (g i) (g j))
    (Γ : ℕ → ℝ) (hΓ : ∀ n, 0 < Γ n)
    (hg : ∀ i j, ‖g i*g j‖ ≤ geometricProductBudget Γ (max i j))
    (q : ℕ → ℂ[X]) (E V : ℕ → Operator H) (hU : ‖U‖ ≤ 3)
    (hfinite : ∀ᶠ n in atTop,
      X^2 ∣ q n ∧ ‖∑ i ∈ range n, g i‖ ≤ 3 ∧ secondOrderCost (q n) 3 ≤ Γ n ∧
      ‖aeval (∑ i ∈ range n, g i) (q n)-E n*V n‖ ≤ 2*(1/2:ℝ)^n)
    (hV : Tendsto V atTop (𝓝 B)) (hE : ∀ x, Tendsto (fun n => E n x) atTop (𝓝 x))
    (hbound : ∀ n, ‖E n‖ ≤ 1) : StrongPolynomialLimit U B := by
  let D (n : ℕ) := (1/2:ℝ)^n / (4*Γ n)
  let e (n : ℕ) := 2*(1/2:ℝ)^n
  apply strongPolynomialLimit_of_tail_tests g U B hu hc (geometricProductBudget Γ)
    (fun j => (geometricProductBudget_pos Γ j).le) hg q E V D e (by norm_num) hU _ _ hV hE hbound
  · filter_upwards [hfinite] with n hn
    exact ⟨hn.1,hn.2.1,fun m _ => geometricProductBudget_tail Γ n m (hΓ n),hn.2.2.2⟩
  · have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)
    apply squeeze_zero' (g := fun n : ℕ => 3*(1/2:ℝ)^n) _ _ (by simpa using hlim.const_mul 3)
    · apply Eventually.of_forall
      intro n
      have := hΓ n
      have := secondOrderCost_nonneg (q n) (show (0:ℝ)≤3 by norm_num)
      dsimp [D,e]
      positivity
    · filter_upwards [hfinite] with n hn
      have hp := hΓ n
      have hl := mul_le_mul_of_nonneg_right hn.2.2.1 (show 0 ≤ D n by dsimp [D]; positivity)
      have heq : Γ n*D n = (1/2:ℝ)^n / 4 := by dsimp [D]; field_simp
      rw [heq] at hl
      dsimp [e]
      nlinarith [show 0 ≤ (1/2:ℝ)^n by positivity]

/-- Simultaneous endpoint interpolation of two consecutive powers yields
transitivity for the sum. The interpolating polynomials may be chosen
independently at every sufficiently large stage and for each power. -/
theorem transitive_of_geometric_tail_interpolants
    (g : ℕ → Operator H) (U T : Operator H) (hT : Transitive T)
    (hu : HasSum g U) (hc : ∀ i j, Commute (g i) (g j))
    (Γ : ℕ → ℝ) (hΓ : ∀ n, 0 < Γ n)
    (hg : ∀ i j, ‖g i*g j‖ ≤ geometricProductBudget Γ (max i j))
    (E V : ℕ → Operator H) (hU : ‖U‖ ≤ 3) (a : ℕ) (ha : 0 < a)
    (hfinite : ∀ k, k = a ∨ k = a+1 → ∀ᶠ n in atTop,
      ∃ q : ℂ[X], X^2 ∣ q ∧ ‖∑ i ∈ range n, g i‖ ≤ 3 ∧ secondOrderCost q 3 ≤ Γ n ∧
      ‖aeval (∑ i ∈ range n, g i) q-E n*(V n)^k‖ ≤ 2*(1/2:ℝ)^n)
    (hV : Tendsto V atTop (𝓝 T)) (hE : ∀ x, Tendsto (fun n => E n x) atTop (𝓝 x))
    (hbound : ∀ n, ‖E n‖ ≤ 1) : Transitive U := by
  classical
  have h (k : ℕ) (hk : k = a ∨ k = a+1) : StrongPolynomialLimit U (T^k) := by
    let Test (n : ℕ) (q : ℂ[X]) := X^2 ∣ q ∧ ‖∑ i ∈ range n, g i‖ ≤ 3 ∧
      secondOrderCost q 3 ≤ Γ n ∧ ‖aeval (∑ i ∈ range n, g i) q-E n*(V n)^k‖ ≤ 2*(1/2:ℝ)^n
    let q (n : ℕ) := if h : ∃ q, Test n q then h.choose else 0
    apply strongPolynomialLimit_of_geometric_tail_tests g U (T^k) hu hc Γ hΓ hg q E
      (fun n => (V n)^k) hU _ (hV.pow k) hE hbound
    filter_upwards [hfinite k hk] with n hn
    change Test n (q n)
    have hp : ∃ p, Test n p := hn
    simpa [q, hp] using hp.choose_spec
  exact transitive_of_consecutive_strong_polynomial_limits hT a ha (h a (Or.inl rfl))
    (h (a+1) (Or.inr rfl))

end Ubiquitous.Spaceability
