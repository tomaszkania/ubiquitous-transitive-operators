import Ubiquitous.SpaceabilityStage

/-! # Interpolation data before and after the successor is chosen

The finite list of targets consists of the two consecutive powers for
each possible first nonzero coordinate. Each table entry is selected
before the new block, so its coefficients can be used again after the
scale parameter of that block is known.
-/

noncomputable section
open Polynomial Set IspMinimal
open scoped NNReal BigOperators Polynomial
namespace Ubiquitous.Spaceability

structure StageRequest (N : ℕ) where
  m : Fin N → ℕ
  c : Fin N → ℂ
  j : Fin N
  q : ℕ
  second : Bool

namespace StageRequest
variable {N : ℕ} (r : StageRequest N)

def l := r.q / r.m r.j
def threshold (_ : StageRequest N) : ℝ := 1 / (N + 1 : ℝ)
def target : ℂ[X] := if r.second then X else 1

def eligible : Prop := StrictMono r.m ∧ (∀ i,r.c i ≠ 0) ∧
  r.q = r.m r.j * r.l ∧ r.m r.j + 1 ≤ r.q ∧ r.m r.j % 2 = 1

structure Plan where
  coefficients : List ((Fin N → ℂ) → ℂ)
  constant : ℝ≥0
  continuous : ∀ f ∈ coefficients, ContinuousOn f (coefficientParameters r.j r.threshold)
  estimate : r.eligible →
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [Nontrivial K]
      (t : Operator K) (_hnil : t^r.q=0) (_ht : ‖t‖≤1) (d : ℕ) (_hd : 1≤d)
      (τ : ℝ≥0) (_hτ : τ≤1) (u : Fin (d+1) → ℂ) (_hu : AdmissibleMultipliers r.q τ d u)
      (S : Operator (Pw d K)) (_hSn : ‖S‖≤1) (_hnear : ‖S-lift d t‖≤τ)
      (ε : ℂ) (_hε : ε≠0) (_hS : S^r.q=ε • yOp t u (τ:ℂ)) (a : Fin N → ℂ),
      a ∈ coefficientParameters r.j r.threshold →
      let f := ∑ i : Fin N, monomial (r.m i) (a i/r.c i)
      let Q := endpointJet (r.m r.j) X (C ε⁻¹*X^r.l) (r.m r.j+1) (coefficients.map fun g => g a)
      let p := X^(r.m r.j+1)*r.target
      ‖aeval (aeval S f) Q - sepOp d (aeval t p) (aeval t p)‖₊ ≤ constant*τ

def plan : r.Plan := by
  classical
  by_cases h : r.eligible
  · let hρ : 0 < r.threshold := by dsimp [threshold]; positivity
    let hplan := exists_uniform_stage_interpolants r.m h.1 r.c h.2.1 r.j r.threshold hρ
      r.l r.q h.2.2.1 h.2.2.2.1 h.2.2.2.2 r.target
    exact ⟨hplan.choose,hplan.choose_spec.choose,hplan.choose_spec.choose_spec.2.1,
      fun _ => hplan.choose_spec.choose_spec.2.2⟩
  · exact ⟨[],0,by simp,fun hh => False.elim (h hh)⟩

/-- The actual univariate polynomial associated with the chosen table entry. -/
def interpolant (ε : ℂ) (a : Fin N → ℂ) : ℂ[X] :=
  endpointJet (r.m r.j) X (C ε⁻¹*X^r.l) (r.m r.j+1) (r.plan.coefficients.map fun f => f a)

theorem interpolant_sq_dvd (h : r.eligible) (ε : ℂ) (a : Fin N → ℂ) :
    (X : ℂ[X])^2 ∣ r.interpolant ε a := by
  have hl : r.l ≠ 0 := by
    intro hl
    have hq := h.2.2.1
    rw [hl,mul_zero] at hq
    have := h.2.2.2.1
    omega
  have hu : (X : ℂ[X]) ∣ C ε⁻¹ * X^r.l :=
    dvd_mul_of_dvd_right (dvd_pow_self _ hl) _
  exact (pow_dvd_pow_of_dvd hu 2).trans
    (endpointJet_sq_dvd (r.m r.j) (r.m r.j+1) h.2.2.2.2 (Nat.lt_succ_self _) _ _ _)

private theorem exists_cost (ε : ℂ) : ∃ Γ : ℝ, 0 < Γ ∧
    ∀ a ∈ coefficientParameters r.j r.threshold,
      (∑ i ∈ (r.interpolant ε a).support, ‖(r.interpolant ε a).coeff i‖ * ((i:ℝ)*4^(i-1))) ≤ Γ :=
  uniform_interpolant_cost _ (isCompact_coefficientParameters r.j r.threshold)
    (r.m r.j) X (C ε⁻¹*X^r.l) (r.m r.j+1) r.plan.coefficients r.plan.continuous
    (fun i => (i:ℝ)*4^(i-1)) (by intro i; positivity)

def cost (ε : ℂ) : ℝ := (r.exists_cost ε).choose

theorem cost_pos (ε : ℂ) : 0 < r.cost ε := (r.exists_cost ε).choose_spec.1

theorem interpolant_cost_le (ε : ℂ) {a : Fin N → ℂ} (ha : a ∈ coefficientParameters r.j r.threshold) :
    (∑ i ∈ (r.interpolant ε a).support, ‖(r.interpolant ε a).coeff i‖ * (i:ℝ) * 4^(i-1)) ≤ r.cost ε := by
  simp only [mul_assoc]
  exact (r.exists_cost ε).choose_spec.2 a ha

end StageRequest

/-- The common finite-stage perturbation constant, defined before choosing the block. -/
def stageConstant {N : ℕ} (requests : Fin N × Bool → StageRequest N) : ℝ :=
  1 + ∑ s, ((requests s).plan.constant : ℝ)

/-- The common post-construction coefficient constant for the selected scale. -/
def stageCoefficientBound {N : ℕ} (requests : Fin N × Bool → StageRequest N) (ε : ℂ) : ℝ :=
  1 + ∑ s, (requests s).cost ε

theorem stageConstant_pos {N : ℕ} (R : Fin N × Bool → StageRequest N) : 0 < stageConstant R := by
  unfold stageConstant
  positivity

theorem stageConstant_le {N : ℕ} (R : Fin N × Bool → StageRequest N) (s) :
    ((R s).plan.constant : ℝ) ≤ stageConstant R := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => ((R i).plan.constant : ℝ))
    (fun i _ => (R i).plan.constant.property) (Finset.mem_univ s)
  unfold stageConstant
  linarith

theorem one_le_stageCoefficientBound {N : ℕ} (R : Fin N × Bool → StageRequest N) (ε : ℂ) :
    1 ≤ stageCoefficientBound R ε := by
  unfold stageCoefficientBound
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => ((R i).cost_pos ε).le))

theorem cost_le_stageCoefficientBound {N : ℕ} (R : Fin N × Bool → StageRequest N) (ε : ℂ) (s) :
    (R s).cost ε ≤ stageCoefficientBound R ε := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => (R i).cost ε)
    (fun i _ => ((R i).cost_pos ε).le) (Finset.mem_univ s)
  unfold stageCoefficientBound
  linarith

end Ubiquitous.Spaceability
