import Ubiquitous.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Tolerance bounds at a finite stage

The operator `S` represents the amplified finite block and `T` its
contraction limit. The only required input from the amplification
construction is the bound on their operator-norm distance.
-/

noncomputable section
namespace Ubiquitous.Spaceability

open Filter
open scoped ENNReal NNReal Topology

/-- A positive common cap for a finite collection of strict positive budgets. -/
def finiteToleranceCap : List {r : ℝ // 0 < r} → {r : ℝ // 0 < r}
  | [] => ⟨1,one_pos⟩
  | r :: rs => ⟨min r.val (finiteToleranceCap rs).val, lt_min r.property (finiteToleranceCap rs).property⟩

theorem finiteToleranceCap_le (rs : List {r : ℝ // 0 < r}) {r : {x : ℝ // 0 < x}}
    (hr : r ∈ rs) : (finiteToleranceCap rs).val ≤ r.val := by
  induction rs with
  | nil => simp at hr
  | cons z zs ih =>
    rcases List.mem_cons.mp hr with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

/-- A common positive tolerance for finitely many inequalities
`2 τ w ≤ r`, allowing zero weights as well. -/
def toleranceFor (constraints : List (ℝ × {r : ℝ // 0 < r})) : {τ : ℝ // 0 < τ} :=
  finiteToleranceCap (constraints.map fun b => ⟨b.2.val / (2 * (1 + |b.1|)),
    div_pos b.2.property (by positivity)⟩)

theorem toleranceFor_small (constraints : List (ℝ × {r : ℝ // 0 < r}))
    {w : ℝ} {r : {x : ℝ // 0 < x}} (h : (w,r) ∈ constraints) {τ : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ : τ ≤ (toleranceFor constraints).val) : 2 * τ * w ≤ r.val := by
  let cap (b : ℝ × {r : ℝ // 0 < r}) : {x : ℝ // 0 < x} :=
    ⟨b.2.val / (2*(1+|b.1|)), div_pos b.2.property (by positivity)⟩
  have hh : τ ≤ r.val / (2 * (1+|w|)) :=
    hτ.trans (finiteToleranceCap_le (constraints.map cap) (List.mem_map.mpr ⟨(w,r),h,rfl⟩))
  have hk := (le_div_iff₀ (by positivity : 0 < 2*(1+|w|))).mp hh
  calc
    2 * τ * w ≤ 2 * τ * (1 + |w|) := by
      exact mul_le_mul_of_nonneg_left ((le_abs_self w).trans (by linarith)) (by positivity)
    _ = τ * (2*(1+|w|)) := by ring
    _ ≤ _ := hk

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {T S : Operator H}

theorem power_distance (hT : ‖T‖ ≤ 1) (hS : ‖S‖ ≤ 1) (m : ℕ) :
    ‖T^m - S^m‖ ≤ m * ‖T-S‖ := by
  have hp (k : ℕ) : ‖S^k‖ ≤ 1 := by
    induction k with
    | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hS).trans ih)
  induction m with
  | zero => simp
  | succ m ih =>
    have he : T^(m+1) - S^(m+1) = T*(T^m-S^m) + (T-S)*S^m := by
      rw [pow_succ' T,pow_succ' S,mul_sub,sub_mul]
      abel
    have h₁ := (norm_mul_le T (T^m-S^m)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hT)
    have h₂ := (norm_mul_le (T-S) (S^m)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hp m))
    rw [he]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith

/-- A positive normalisation keeps the exact factor `m/c` in the error. -/
theorem normalised_power_distance (hT : ‖T‖ ≤ 1) (hS : ‖S‖ ≤ 1)
    (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ‖(c : ℂ)⁻¹ • T^m - (c : ℂ)⁻¹ • S^m‖ ≤ (m / c) * ‖T-S‖ := by
  rw [← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  calc
    _ ≤ c⁻¹ * (m * ‖T-S‖) := mul_le_mul_of_nonneg_left (power_distance hT hS m) (by positivity)
    _ = _ := by ring

/-- The specialised product vanishes at the block whenever the sum of its
two exponents is at least the nilpotence index. -/
theorem normalised_power_product_bound (hT : ‖T‖ ≤ 1) (hS : ‖S‖ ≤ 1)
    {q i j : ℕ} (hSq : S^q = 0) (hij : q ≤ i+j) {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ‖((c : ℂ)⁻¹ • T^i) * ((b : ℂ)⁻¹ • T^j)‖ ≤ ((i+j : ℕ) / (c*b)) * ‖T-S‖ := by
  have hn : S^(i+j) = 0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hij
    rw [hk,pow_add,hSq,zero_mul]
  have h := normalised_power_distance hT hS (i+j) (mul_pos hc hb)
  simpa [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, hn, mul_comm] using h

/-- The next tolerance bounds the power at the finite nilpotence index. -/
theorem nilpotence_index_bound (hT : ‖T‖ ≤ 1) (hS : ‖S‖ ≤ 1) {q : ℕ} (hq : S^q = 0) :
    ‖T^q‖ ≤ q * ‖T-S‖ := by simpa [hq] using power_distance hT hS q

/-- The four tracking inequalities at a single selected stage. Here `q-1` is
its top exponent and `i` is any earlier positive exponent. -/
theorem stage_tracking (hT : ‖T‖ ≤ 1) (hS : ‖S‖ ≤ 1)
    {q i : ℕ} (hSq : S^q = 0) (hi : 0 < i)
    {c b τ Γ β e₁ e₂ e₃ e₄ : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hΓ : 0 ≤ Γ) (hβ : 0 ≤ β) (hnear : ‖T-S‖ ≤ 2*τ)
    (h₁ : ((q-1 : ℕ) / b) * (2*τ) ≤ e₁)
    (h₂ : ((i+(q-1) : ℕ) / (c*b)) * (2*τ) ≤ e₂)
    (h₃ : (q : ℝ) * (2*τ) ≤ e₃) (h₄ : (Γ*β) * (2*τ) ≤ e₄) :
    ‖(b : ℂ)⁻¹ • T^(q-1) - (b : ℂ)⁻¹ • S^(q-1)‖ ≤ e₁ ∧
    ‖((c : ℂ)⁻¹ • T^i) * ((b : ℂ)⁻¹ • T^(q-1))‖ ≤ e₂ ∧
    ‖T^q‖ ≤ e₃ ∧ (Γ*β) * ‖T-S‖ ≤ e₄ := by
  refine ⟨(normalised_power_distance hT hS _ hb).trans ((mul_le_mul_of_nonneg_left hnear (by positivity)).trans h₁),
    (normalised_power_product_bound hT hS hSq (show q ≤ i+(q-1) by omega) hc hb).trans
      ((mul_le_mul_of_nonneg_left hnear (by positivity)).trans h₂),
    (nilpotence_index_bound hT hS hSq).trans ((mul_le_mul_of_nonneg_left hnear (by positivity)).trans h₃),
    (mul_le_mul_of_nonneg_left hnear (mul_nonneg hΓ hβ)).trans h₄⟩

/-- Power estimates at the selected indices force spectral radius zero;
neither monotonicity nor a growth rate for the indices is needed. -/
theorem spectralRadius_eq_zero_of_power_bounds [CompleteSpace H] (m : ℕ → ℕ)
    (hm : ∀ n, 0 < m n)
    (h : ∀ n, ‖T^(m n)‖ ≤ ((1/2 : ℝ)^n)^(m n)) : spectralRadius ℂ T = 0 := by
  let r : ℝ≥0 := 1/2
  have hh (n : ℕ) : (‖T^(m n)‖₊ : ℝ≥0∞) ≤ ((r : ℝ≥0∞)^n)^(m n) := by
    norm_cast
    exact_mod_cast h n
  have bound (n : ℕ) : spectralRadius ℂ T ≤ (r : ℝ≥0∞)^n := by
    apply (ENNReal.rpow_le_rpow_iff (z := (m n : ℝ)) (by exact_mod_cast hm n)).mp
    rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast]
    exact (spectrum.spectralRadius_pow_le (𝕜 := ℂ) T (m n) (hm n).ne').trans
      ((spectralRadius_le_nnnorm (𝕜 := ℂ) _).trans (hh n))
  have hr : (r : ℝ≥0∞) < 1 := by norm_cast; norm_num [r]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) bound) bot_le

end Ubiquitous.Spaceability
