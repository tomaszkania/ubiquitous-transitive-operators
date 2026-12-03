import Ubiquitous.AdaptiveHistory
import Ubiquitous.InterpolationSchedule
import Ubiquitous.ToleranceBounds
import Ubiquitous.SpaceabilityTailBudget

/-! # The tolerance policy on the actual tower

The new-stage interpolation error uses only old data. The previous
stage's polynomial cost is already known, so its mixed-product and
prefix constraints may be imposed on the new tolerance.
-/

noncomputable section
open IspMinimal Polynomial Filter
open scoped BigOperators
namespace Ubiquitous.Spaceability

namespace Scheduled

def exponent (a : Level) : ℕ := a.q-1
def normaliser (a : Level) : ℝ := ‖a.T ^ exponent a‖

theorem normaliser_pos (a : Level) : 0 < normaliser a := by
  apply norm_pos_iff.mpr
  intro hh
  obtain ⟨x,_,ha⟩ := a.block
  have he : aeval a.T (X ^ exponent a : ℂ[X]) x = 0 := by simp [hh]
  have hd := (ha (X^exponent a)).mp he
  have h := Polynomial.natDegree_le_of_dvd hd (pow_ne_zero _ (Polynomial.X_ne_zero : (X:ℂ[X])≠0))
  simp only [Polynomial.natDegree_X_pow] at h
  have := a.one_le_q
  unfold exponent at h
  omega

def requests {n a} (h : TowerHistory n a) (s : Fin n × Bool) : StageRequest n where
  m := fun i => exponent (h.positiveLevel i)
  c := fun i => (normaliser (h.positiveLevel i) : ℂ)
  j := s.1
  q := a.q
  second := s.2

/-- Past completed interpolation costs; unconstructed entries are set to one. -/
def coefficients : {n : ℕ} → {a : Level} → TowerHistory n a → ℕ → ℝ
  | _, _, .base => fun _ => 1
  | _, _, .snoc (n := n) h _ c => Function.update (coefficients h) (n+1)
      (stageCoefficientBound (requests h) (c.ε : ℂ))

theorem coefficients_one_le {n a} (h : TowerHistory n a) (i : ℕ) : 1 ≤ coefficients h i := by
  induction h with
  | base => exact le_rfl
  | @snoc n a b h l c ih =>
    by_cases he : i=n+1
    · subst i
      simpa [coefficients] using one_le_stageCoefficientBound (requests h) (c.ε:ℂ)
    · simpa [coefficients,Function.update_of_ne he] using ih

def beta {n a} (h : TowerHistory n a) : ℝ :=
  ∑ i : Fin n, (exponent (h.positiveLevel i) : ℝ) / normaliser (h.positiveLevel i)

private def allowance (k : ℕ) : {r : ℝ // 0 < r} := ⟨(1/2 : ℝ)^k, by positivity⟩

/-- All constraints are applied as `2τ*weight ≤ allowance`. The first
constraint controls interpolation on the step being chosen. The others
control tracking at the current level. -/
def constraints {n a} (h : TowerHistory n a) : List (ℝ × {r : ℝ // 0 < r}) :=
  [(stageConstant (requests h), allowance (n+1)),
   ((exponent a : ℝ)/normaliser a, allowance (n+3)),
   ((a.q : ℝ), allowance (n*a.q)),
   (coefficients h n * beta h, allowance n)] ++
  List.ofFn (fun i : Fin n =>
    (((exponent (h.positiveLevel i) + exponent a : ℕ) : ℝ) /
      (normaliser (h.positiveLevel i)*normaliser a),
      ⟨geometricProductBudget (coefficients h) (n-1),
        geometricProductBudget_pos _ _⟩))

def policy : HistoryPolicy where
  cap := fun h => toleranceFor (constraints h)
  divisor := fun _ => ⟨1,Nat.zero_lt_one⟩

abbrev L (n : ℕ) := policy.level n
abbrev H (n : ℕ) := policy.history n
def Γ (n : ℕ) := coefficients (H n) n

@[simp] theorem request_exponent {n : ℕ} (s : Fin n × Bool) (i : Fin n) :
    (requests (H n) s).m i = exponent (L (i.val+1)) := by
  change exponent ((H n).positiveLevel i) = _
  rw [policy.positiveLevel_history]

@[simp] theorem request_normaliser {n : ℕ} (s : Fin n × Bool) (i : Fin n) :
    (requests (H n) s).c i = (normaliser (L (i.val+1)) : ℂ) := by
  change ((normaliser ((H n).positiveLevel i) : ℝ) : ℂ) = _
  rw [policy.positiveLevel_history]

theorem target_power {n : ℕ} (j : Fin n) (b : Bool) :
    let r := requests (H n) (j,b)
    X^(r.m j+1)*r.target =
      if b then (X:ℂ[X])^(exponent (L (j.val+1))+2) else X^(exponent (L (j.val+1))+1) := by
  dsimp only
  rw [request_exponent]
  cases b <;> simp [StageRequest.target,requests,pow_succ]

theorem prefix_slope_le (a : ℕ → ℂ) (ha : ∀ i, ‖a i‖≤1) (n : ℕ) :
    ∑ i ∈ Finset.range n, ‖a i/(normaliser (L (i+1)) : ℂ)‖*(exponent (L (i+1)) : ℝ) ≤ beta (H n) := by
  rw [Finset.sum_range]
  unfold beta
  apply Finset.sum_le_sum
  intro i _
  rw [policy.positiveLevel_history,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (normaliser_pos _)]
  calc
    _ ≤ (1/normaliser (L (i.val+1))) * (exponent (L (i.val+1)) : ℝ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (ha _) (normaliser_pos _).le) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem Γ_one_le (n : ℕ) : 1 ≤ Γ n := coefficients_one_le (H n) n

theorem coefficients_stable (n i : ℕ) (hi : i≤n) : coefficients (H n) i = Γ i := by
  induction n with
  | zero =>
    have : i=0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases he : i=n+1
    · subst i; rfl
    · change Function.update (coefficients (H n)) (n+1) _ i = _
      rw [Function.update_of_ne he]
      exact ih (by omega)

theorem exponents_strictMono : StrictMono fun i : ℕ => exponent (L (i+1)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := policy.dimension_lt (i+1)
  have hq := (L (i+1)).one_le_q
  simp only [exponent,L] at *
  omega

/-- A fixed first nonzero coefficient gives an eligible table entry at every
stage after its exponent has been included in the dimension divisor. -/
theorem request_eligible {n : ℕ} (i : Fin n) (b : Bool) (hi : i.val+2≤n) :
    (requests (H n) (i,b)).eligible := by
  have hmono : StrictMono fun j : Fin n => exponent ((H n).positiveLevel j) := by
    intro j k hjk
    change exponent ((policy.history n).positiveLevel j) < exponent ((policy.history n).positiveLevel k)
    rw [policy.positiveLevel_history,policy.positiveLevel_history]
    exact exponents_strictMono hjk
  have hdiv := policy.top_exponent_dvd_later hi
  have hq := (strictMono_nat_of_lt_succ policy.dimension_lt).monotone
    (show i.val+1≤n by omega)
  have h₁ := (L (i.val+1)).one_le_q
  have ho := Nat.odd_iff.mp (policy.top_exponent_odd i.val)
  refine ⟨hmono,fun j => Complex.ofReal_ne_zero.mpr (normaliser_pos _).ne',?_,?_,?_⟩
  · change (L n).q = exponent ((H n).positiveLevel i) *
      ((L n).q / exponent ((H n).positiveLevel i))
    rw [policy.positiveLevel_history]
    exact (Nat.mul_div_cancel' hdiv).symm
  · change exponent ((H n).positiveLevel i) + 1 ≤ (L n).q
    rw [policy.positiveLevel_history]
    simp only [exponent,L] at *
    omega
  · change exponent ((H n).positiveLevel i) % 2 = 1
    rw [policy.positiveLevel_history]
    exact ho

/-- The first nonzero coefficient selects the same positive odd exponent at
every sufficiently large stage. Both target powers are then available. -/
theorem eventual_requests (a : ℕ → ℂ) (ha : ∃ i,a i ≠ 0) (hbound : ∀ i,‖a i‖≤1) :
    ∃ i : ℕ, a i ≠ 0 ∧ ∀ᶠ n in atTop, ∃ j : Fin n, j.val=i ∧ ∀ b : Bool,
      (requests (H n) (j,b)).eligible ∧
      (fun k : Fin n => a k.val) ∈ coefficientParameters j (requests (H n) (j,b)).threshold := by
  classical
  let i := Nat.find ha
  have hi : a i ≠ 0 := Nat.find_spec ha
  have hz (k : ℕ) (hk : k < i) : a k=0 := not_ne_iff.mp (Nat.find_min ha hk)
  have hs : ∀ᶠ n : ℕ in atTop, 1 / ((n:ℝ)+1) < ‖a i‖ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (norm_pos_iff.mpr hi)
  refine ⟨i,hi,?_⟩
  filter_upwards [eventually_ge_atTop (i+2),hs] with n hn hsmall
  let j : Fin n := ⟨i,by omega⟩
  exact ⟨j,rfl,fun b => ⟨request_eligible j b hn,
    fun k => hbound k.val, fun k hk => hz k.val hk, hsmall.le⟩⟩

private theorem running_congr (g f : ℕ → ℝ) (n : ℕ) (h : ∀ i≤n,g i=f i) :
    runningCoefficientBound g n = runningCoefficientBound f n := by
  induction n with
  | zero => simp [runningCoefficientBound,h 0 le_rfl]
  | succ n ih =>
    simp only [runningCoefficientBound,h (n+1) le_rfl]
    rw [ih (fun i hi => h i (by omega))]

theorem product_budget_eq (n i : ℕ) (hi : i≤n) :
    geometricProductBudget (coefficients (H n)) i = geometricProductBudget Γ i := by
  unfold geometricProductBudget
  rw [running_congr _ Γ i (fun j hj => coefficients_stable n j (hj.trans hi))]

private theorem applies (n : ℕ) {w : ℝ} {r : {x : ℝ // 0<x}}
    (hr : (w,r) ∈ constraints (H n)) : 2*(L (n+1)).τ*w ≤ r.val :=
  toleranceFor_small _ hr (L (n+1)).τ_pos.le (policy.tolerance_le n)

/-- The complete interpolation coefficient chosen for this executed step. -/
theorem Γ_succ (n : ℕ) :
    Γ (n+1) = stageCoefficientBound (requests (H n)) ((policy.coordinates n).ε : ℂ) := by
  change Function.update (coefficients (H n)) (n+1) _ (n+1) = _
  rw [Function.update_self]
  rfl

theorem interpolation_tolerance (n : ℕ) :
    stageConstant (requests (H n)) * (L (n+1)).τ ≤ (1/2:ℝ)^(n+1) := by
  have h := applies n (w := stageConstant (requests (H n))) (r := allowance (n+1))
    (by simp [constraints])
  change _ ≤ (1/2:ℝ)^(n+1) at h
  nlinarith [(L (n+1)).τ_pos, stageConstant_pos (requests (H n))]

theorem selected_interpolation_error (n : ℕ) (s : Fin n × Bool) :
    (((requests (H n) s).plan.constant : ℝ) * (L (n+1)).τ) ≤ (1/2:ℝ)^(n+1) :=
  (mul_le_mul_of_nonneg_right (stageConstant_le (requests (H n)) s) (L (n+1)).τ_pos.le).trans
    (interpolation_tolerance n)

theorem selected_cost (n : ℕ) (s : Fin n × Bool) (a : Fin n → ℂ)
    (ha : a ∈ coefficientParameters s.1 (requests (H n) s).threshold) :
    let r := requests (H n) s
    let q := r.interpolant ((policy.coordinates n).ε : ℂ) a
    (∑ i ∈ q.support, ‖q.coeff i‖*(i:ℝ)*4^(i-1)) ≤ Γ (n+1) := by
  dsimp only
  rw [Γ_succ]
  exact ((requests (H n) s).interpolant_cost_le _ ha).trans (cost_le_stageCoefficientBound _ _ s)

theorem term_tolerance (n : ℕ) :
    ((exponent (L n) : ℝ)/normaliser (L n)) * (2*(L (n+1)).τ) ≤ (1/2:ℝ)^(n+3) := by
  have h := applies n (w := (exponent (L n) : ℝ)/normaliser (L n)) (r := allowance (n+3))
    (by simp [constraints])
  simpa only [mul_comm,allowance] using h

theorem power_tolerance (n : ℕ) :
    ((L n).q : ℝ) * (2*(L (n+1)).τ) ≤ ((1/2:ℝ)^n)^(L n).q := by
  have h := applies n (w := ((L n).q : ℝ)) (r := allowance (n*(L n).q))
    (by simp [constraints])
  rw [mul_comm ((L n).q : ℝ) (2*(L (n+1)).τ), ← pow_mul]
  exact h

theorem prefix_tolerance (n : ℕ) :
    (Γ n * beta (H n)) * (2*(L (n+1)).τ) ≤ (1/2:ℝ)^n := by
  have h := applies n (w := coefficients (H n) n * beta (H n)) (r := allowance n)
    (by simp [constraints])
  simpa only [Γ,allowance,mul_comm] using h

theorem product_tolerance {n : ℕ} (i : Fin n) :
    (((exponent (policy.level (i.val+1)) + exponent (L n) : ℕ) : ℝ) /
      (normaliser (policy.level (i.val+1))*normaliser (L n))) * (2*(L (n+1)).τ) ≤
      geometricProductBudget Γ (n-1) := by
  let h := H n
  let w := ((exponent (h.positiveLevel i) + exponent (L n) : ℕ) : ℝ) /
    (normaliser (h.positiveLevel i)*normaliser (L n))
  let r : {x : ℝ // 0<x} := ⟨geometricProductBudget (coefficients h) (n-1), geometricProductBudget_pos _ _⟩
  have hr : (w,r) ∈ constraints (H n) := by
    apply List.mem_append_right
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have hh := applies n hr
  change 2*(L (n+1)).τ*w ≤ geometricProductBudget (coefficients (H n)) (n-1) at hh
  rw [product_budget_eq n (n-1) (by omega)] at hh
  simpa only [w,h,H,policy.positiveLevel_history,mul_comm] using hh

/-- The actual monomial used for the coefficient with zero-based index `i`. -/
def powerPolynomial (i : ℕ) : ℂ[X] :=
  monomial (exponent (L (i+1))) (normaliser (L (i+1)) : ℂ)⁻¹

theorem powerPolynomial_coeff_zero (i : ℕ) : (powerPolynomial i).coeff 0 = 0 := by
  have h := policy.top_exponent_pos i
  simp [powerPolynomial,coeff_monomial,exponent,L,show (policy.level (i+1)).q-1≠0 by omega]

theorem powerPolynomial_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : Operator V) (i : ℕ) :
    aeval T (powerPolynomial i) =
      (normaliser (L (i+1)) : ℂ)⁻¹ • T^exponent (L (i+1)) := by
  simp [powerPolynomial,aeval_monomial,Algebra.algebraMap_eq_smul_one]

private theorem squared_errors (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (he : ∀ i, x i ≤ (1/2:ℝ)^(i+4)) (s : Finset ℕ) :
    ∑ i ∈ s,(x i)^2 ≤ (1/8 : ℝ)^2 := by
  let N := s.sup id + 1
  have hsub : s ⊆ Finset.range N := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hgeom : ∑ i ∈ s,(1/2:ℝ)^i ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_geometric_two_le N)
  have hterm (i : ℕ) : (x i)^2 ≤ (1/2:ℝ)^i * (1/16)^2 := by
    have hb : (1/2:ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hw := he i
    rw [pow_add] at hw
    norm_num at hw
    have hsmall : x i ≤ 1/16 := by linarith
    calc
      (x i)^2 ≤ (x i)*(1/16) := by rw [sq]; exact mul_le_mul_of_nonneg_left hsmall (hx i)
      _ ≤ _ := by linarith
  calc
    _ ≤ ∑ i ∈ s,(1/2:ℝ)^i * (1/16)^2 := Finset.sum_le_sum (fun i _ => hterm i)
    _ ≤ _ := by rw [← Finset.sum_mul]; linarith

/-- The individual model perturbations have a summable geometric envelope. -/
theorem analytic_term_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : Operator V) (S : ℕ → Operator V) (hT : ‖T‖≤1) (hS : ∀ n, ‖S n‖≤1)
    (hnear : ∀ n, ‖T-S n‖ ≤ 2*(L (n+1)).τ) (i : ℕ) :
    ‖aeval T (powerPolynomial i)-aeval (S (i+1)) (powerPolynomial i)‖ ≤ (1/2:ℝ)^(i+4) := by
  rw [powerPolynomial_apply,powerPolynomial_apply]
  exact (normalised_power_distance hT (hS (i+1)) _ (normaliser_pos _)).trans
    ((mul_le_mul_of_nonneg_left (hnear (i+1))
      (div_nonneg (Nat.cast_nonneg _) (normaliser_pos _).le)).trans (term_tolerance (i+1)))

/-- The scheduled bounds give the spectral, square-sum and product hypotheses
for the global synthesis theorem on the common Hilbert space. -/
theorem analytic_inputs {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (T : Operator V) (S : ℕ → Operator V) (hT : ‖T‖≤1) (hS : ∀ n, ‖S n‖≤1)
    (hnil : ∀ n,(S n)^(L n).q=0) (hnear : ∀ n, ‖T-S n‖ ≤ 2*(L (n+1)).τ) :
    spectralRadius ℂ T = 0 ∧
    (∀ s : Finset ℕ, ∑ i ∈ s, ‖aeval T (powerPolynomial i) -
      aeval (S (i+1)) (powerPolynomial i)‖^2 ≤ (1/8 : ℝ)^2) ∧
    ∀ i j, ‖aeval T (powerPolynomial i) * aeval T (powerPolynomial j)‖ ≤
      geometricProductBudget Γ (max i j) := by
  have hspectral := spectralRadius_eq_zero_of_power_bounds (T := T)
    (fun n => (L n).q) (fun n => (L n).one_le_q) (fun n =>
      (nilpotence_index_bound hT (hS n) (hnil n)).trans
        ((mul_le_mul_of_nonneg_left (hnear n) (by positivity)).trans (power_tolerance n)))
  refine ⟨hspectral,?_,?_⟩
  · intro s
    apply squared_errors _ (fun _ => norm_nonneg _) _ s
    exact analytic_term_bound T S hT hS hnear
  · have hhalf (i j : ℕ) (hij : i ≤ j) :
        ‖aeval T (powerPolynomial i) * aeval T (powerPolynomial j)‖ ≤
        geometricProductBudget Γ j := by
      rw [powerPolynomial_apply,powerPolynomial_apply]
      have hi := policy.top_exponent_pos i
      have hsum : (L (j+1)).q ≤ exponent (L (i+1)) + exponent (L (j+1)) := by
        change (policy.level (j+1)).q ≤ (policy.level (i+1)).q-1 + ((policy.level (j+1)).q-1)
        omega
      exact (normalised_power_product_bound hT (hS (j+1)) (hnil (j+1)) hsum
        (normaliser_pos _) (normaliser_pos _)).trans
        ((mul_le_mul_of_nonneg_left (hnear (j+1)) (div_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (normaliser_pos _).le (normaliser_pos _).le))).trans
          (product_tolerance (n := j+1) ⟨i,Nat.lt_succ_of_le hij⟩))
    intro i j
    rcases le_total i j with h | h
    · simpa [max_eq_right h] using hhalf i j h
    · rw [((Commute.all (powerPolynomial i) (powerPolynomial j)).map (aeval T)).eq,max_eq_left h]
      exact hhalf j i h

end Scheduled
end Ubiquitous.Spaceability
