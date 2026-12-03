/-
Adapted from Minimal/Construction.lean. Copyright (c) 2026 Anthropic, PBC.
Released under Apache 2.0. See vendor/anthropic/LICENSE and NOTICE.
New conditions: a cap on each tolerance and a divisor of each new dimension.
-/
import Ubiquitous.AdaptiveBlock
import Ubiquitous.Existence

/-! # Recursion with prescribed tolerances and divisibility

The next cap and divisor may be chosen as functions of the stage and the
current level. The constructed tower still satisfies the original limit theorem.
-/

open Polynomial Module IspMinimal
open scoped InnerProductSpace
noncomputable section
namespace Ubiquitous

/-- The selected successor retains its tensor coordinates, its cyclic chain,
and the actual comparison with the diagonal copy of the preceding operator. -/
structure StepCoordinates (n : ℕ) (a b : Level) (l : Link n a b) where
  d : ℕ
  two_le_d : 2 ≤ d
  dim_eq : b.q = a.q*(d+1)
  repr : b.K ≃ₗᵢ[ℂ] Pw d a.K
  S : Operator (Pw d a.K)
  u : Fin (d+1) → ℂ
  ε : ℝ
  pos : 0 < ε
  multipliers : AdmissibleMultipliers a.q b.τ d u
  embed_eq : ∀ x, repr (l.V x) = Vmap d a.K x
  operator_eq : ∀ x, repr (b.T x) = S (repr x)
  dist_le : ‖S - lift d a.T‖ ≤ b.τ
  power_eq : S ^ a.q = (ε : ℂ) • yOp a.T u (b.τ : ℂ)
  chain : ∃ e : Pw d a.K, Submodule.span ℂ (Set.range fun p : Fin a.q × Fin (d+1) =>
    (lift d a.T ^ (p.1 : ℕ)) ((yOp a.T u (b.τ : ℂ) ^ (p.2 : ℕ)) e)) = ⊤ ∧
    ∀ i j : ℕ, i < a.q → (S^i) ((yOp a.T u (b.τ : ℂ)^j) e) =
      (lift d a.T ^ i) ((yOp a.T u (b.τ : ℂ)^j) e)

structure ControlledStep (a : Level) (n : ℕ) (cap : ℝ) (m : ℕ) where
  level : Level
  link : Link n a level
  tol_le : level.τ ≤ cap
  dvd_dim : m ∣ level.q
  coordinates : StepCoordinates n a level link

theorem exists_controlled_step (a : Level) (n : ℕ) (cap : ℝ) (hc : 0 < cap)
    (m : ℕ) (hm : 0 < m) : Nonempty (ControlledStep a n cap m) := by
  have hL := one_le_Lconst a.T
  have hτ := a.τ_pos
  have hμ := a.μmin_pos
  -- "choose … 0 < τ_{n+1} ≤ τ_n/2 with 24 L_n τ_{n+1} ≤ 2^{−n−3} min(µ_0..µ_n)"
  set τ' : ℝ := min cap (min (a.τ / 2) ((1 / 2) ^ (n + 3) * a.μmin / (24 * Lconst a.T))) with hτ'
  have hτ'0 : 0 < τ' := lt_min hc (lt_min (by positivity) (by positivity))
  have hτ'1 : τ' ≤ a.τ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ'2 : 24 * Lconst a.T * τ' ≤ (1 / 2) ^ (n + 3) * a.μmin := by
    have : τ' ≤ (1 / 2) ^ (n + 3) * a.μmin / (24 * Lconst a.T) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hn : ‖a.T‖ + τ' ≤ 1 := by linarith [a.norm_T]
  obtain ⟨cutoff,hcut,hall⟩ := adaptive_block a.T a.q a.block a.one_le_q τ' hτ'0 hn
  let d := (cutoff+1)*m - 1
  have hlarge : cutoff+1 ≤ (cutoff+1)*m := Nat.le_mul_of_pos_right _ hm
  have hdcut : cutoff ≤ d := by dsimp [d]; omega
  have heq : d+1 = (cutoff+1)*m := by dsimp [d]; omega
  have hd2 : 2 ≤ d := by have := a.one_le_q; omega
  obtain ⟨u,S,ε,μ',hu,hε,hμ',hblock,hpow,ha,hS1,hreach,hsplit,hchain⟩ := hall d hdcut
  have hd1 : 1 ≤ d := by omega
  have ht1 : ‖a.T‖ ≤ 1 := by linarith
  have hx1 : ‖lift d a.T‖ ≤ 1 := (norm_lift_le _).trans ht1
  let b : Level :=
    { K := Pw d a.K, T := S, q := a.q * (d + 1), one_le_q := by nlinarith [a.one_le_q]
      block := hblock, τ := τ', μ := μ', μmin := min a.μmin μ', τ_pos := hτ'0, μ_pos := hμ'
      μmin_pos := lt_min hμ hμ', μmin_le := min_le_right _ _
      norm_T := by
        have := norm_le_norm_add_norm_sub' S (lift d a.T)
        have := norm_lift_le (d := d) a.T
        linarith [a.norm_T] }
  have hdvd : m ∣ b.q := by
    change m ∣ a.q * (d+1)
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  let l : Link n a b := by
    refine ⟨⟨(Vmap d a.K).toLinearMap, norm_Vmap hd1⟩, Vminus d a.K, Vplus d a.K, hτ'1, hτ'2, rfl,
      ?_, ?_, ?_, ?_, ?_, hreach, ?_, ?_⟩
    · -- inter: ‖S(Vb) − V(Tb)‖ = ‖(S − T⊗1)(Vb)‖ ≤ τ‖b‖
      intro v
      change ‖S (Vmap d a.K v) - Vmap d a.K (a.T v)‖ ≤ τ' * ‖v‖
      rw [← lift_Vmap, ← sub_apply]
      refine ((S - lift d a.T).le_opNorm _).trans ?_
      rw [norm_Vmap hd1]
      exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    · -- aeval_le: ‖p(S)‖ ≤ ‖p(T ⊗ 1)‖ + ell p ‖S − T ⊗ 1‖
      intro p
      have h1 := norm_le_norm_add_norm_sub' (aeval S p) (aeval (lift d a.T) p)
      have h2 := norm_aeval_sub_le S (lift d a.T) hS1 hx1 p
      have h3 : ‖aeval (lift d a.T) p‖ ≤ ‖aeval a.T p‖ := by
        rw [aeval_lift]; exact norm_lift_le _
      have h4 := mul_le_mul_of_nonneg_left ha (ell_nonneg p)
      change ‖aeval S p‖ ≤ ‖aeval a.T p‖ + ell p * τ'
      linarith
    · exact fun v => Vminus_Vmap hd1 v
    · exact fun v => Vplus_Vmap hd1 v
    · exact fun v => pyth_V hd1 v
    · -- split, in bilinear form
      intro Ap Am hAp hAm
      obtain ⟨G, hG, hGn⟩ := hsplit Ap Am hAp hAm
      refine ⟨G, hG, fun v w => ?_⟩
      change ‖⟪w, G v⟫_ℂ - (⟪Vplus d a.K w, Ap (Vplus d a.K v)⟫_ℂ +
        ⟪Vminus d a.K w, Am (Vminus d a.K v)⟫_ℂ) / 2‖ ≤ 24 * Lconst a.T * τ' * ‖v‖ * ‖w‖
      rw [← inner_sepOp_V hd1, ← inner_sub_right, ← sub_apply]
      refine (norm_inner_le_norm _ _).trans ?_
      have := (G - sepOp d Ap Am).le_opNorm v
      have h2 : ‖G - sepOp d Ap Am‖ * ‖v‖ ≤ 24 * Lconst a.T * τ' * ‖v‖ :=
        mul_le_mul_of_nonneg_right hGn (norm_nonneg _)
      nlinarith [norm_nonneg w, norm_nonneg v]
    · -- rank
      change finrank ℂ a.K < finrank ℂ (Pw d a.K)
      rw [finrank_Pw, a.block.finrank_eq]
      nlinarith [a.one_le_q]

  refine ⟨⟨b,l,min_le_left _ _,hdvd,?_⟩⟩
  exact ⟨d,hd2,rfl,LinearIsometryEquiv.refl ℂ _,S,u,ε,hε,hu,
    fun _ => rfl,fun _ => rfl,ha,hpow,hchain⟩

variable (cap : ℕ → Level → ℝ) (hc : ∀ n a, 0 < cap n a)
  (m : ℕ → Level → ℕ) (hm : ∀ n a, 0 < m n a)

private def stepData (n : ℕ) (a : Level) : ControlledStep a n (cap n a) (m n a) :=
  Classical.choice (exists_controlled_step a n _ (hc n a) _ (hm n a))

def chosenLevel : ℕ → Level
  | 0 => baseLevel
  | n+1 => (stepData cap hc m hm n (chosenLevel n)).level

def chosenLink (n : ℕ) : Link n (chosenLevel cap hc m hm n) (chosenLevel cap hc m hm (n+1)) :=
  (stepData cap hc m hm n _).link

def chosenCoordinates (n : ℕ) : StepCoordinates n (chosenLevel cap hc m hm n)
    (chosenLevel cap hc m hm (n+1)) (chosenLink cap hc m hm n) :=
  (stepData cap hc m hm n _).coordinates

theorem chosenLevel_control (n : ℕ) :
    (chosenLevel cap hc m hm (n+1)).τ ≤ cap n (chosenLevel cap hc m hm n) ∧
    m n (chosenLevel cap hc m hm n) ∣ (chosenLevel cap hc m hm (n+1)).q :=
  ⟨(stepData cap hc m hm n _).tol_le, (stepData cap hc m hm n _).dvd_dim⟩

private theorem controlled_min_le (k n : ℕ) (h : k ≤ n) : (chosenLevel cap hc m hm n).μmin ≤ (chosenLevel cap hc m hm k).μ := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp h
    exact (chosenLevel cap hc m hm 0).μmin_le
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h1 | rfl
    · have : (chosenLevel cap hc m hm (n + 1)).μmin = min (chosenLevel cap hc m hm n).μmin (chosenLevel cap hc m hm (n + 1)).μ :=
        (chosenLink cap hc m hm n).μmin_eq
      rw [this]
      exact (min_le_left _ _).trans (ih (Nat.lt_succ_iff.mp h1))
    · exact (chosenLevel cap hc m hm (n + 1)).μmin_le

/-- **The Construction** of the paper, packaged as a `Tower` (see `Minimal/Tower.lean`). -/
def controlledTower : Tower where
  K := fun n => (chosenLevel cap hc m hm n).K
  T := fun n => (chosenLevel cap hc m hm n).T
  V := fun n => (chosenLink cap hc m hm n).V
  Vm := fun n => (chosenLink cap hc m hm n).Vm
  Vp := fun n => (chosenLink cap hc m hm n).Vp
  τ := fun n => (chosenLevel cap hc m hm n).τ
  μ := fun n => (chosenLevel cap hc m hm n).μ
  τ_pos := fun n => (chosenLevel cap hc m hm n).τ_pos
  μ_pos := fun n => (chosenLevel cap hc m hm n).μ_pos
  τ_zero := rfl
  μ_zero := rfl
  τ_half := fun n => (chosenLink cap hc m hm n).τ_half
  γ_le := fun n k hk => (chosenLink cap hc m hm n).γ_le.trans
    (mul_le_mul_of_nonneg_left (controlled_min_le cap hc m hm k n hk) (by positivity))
  norm_T := fun n => by
    have := (chosenLevel cap hc m hm n).norm_T
    have := (chosenLink cap hc m hm n).τ_half
    have := (chosenLevel cap hc m hm (n + 1)).τ_pos
    linarith
  inter := fun n => (chosenLink cap hc m hm n).inter
  aeval_le := fun n => (chosenLink cap hc m hm n).aeval_le
  Vm_V := fun n => (chosenLink cap hc m hm n).Vm_V
  Vp_V := fun n => (chosenLink cap hc m hm n).Vp_V
  pyth := fun n => (chosenLink cap hc m hm n).pyth
  reach := fun n => (chosenLink cap hc m hm n).reach
  split := fun n => (chosenLink cap hc m hm n).split
  rank_lt := fun n => (chosenLink cap hc m hm n).rank_lt

/-- The modified tower has a transitive contraction as its limit on complex ℓ². -/
theorem controlled_limit :
    let a := controlledTower cap hc m hm
    ∃ (J : ∀ n, a.K n →ₗᵢ[ℂ] ℓ2) (T : Operator ℓ2),
      IsEmbed a.V J ∧ a.IsLimit J T ∧ ‖T‖ ≤ 1 ∧ Transitive T := by
  let a := controlledTower cap hc m hm
  obtain ⟨J,hJ⟩ := exists_embed a.K a.V a.rank_lt
  obtain ⟨T,hT⟩ := a.exists_limit J hJ
  exact ⟨J,T,hJ,hT,hT.norm_le,fun M hM hi =>
    a.no_invariant_subspace J hJ T hT M hM (fun _ hx => hi hx)⟩

end Ubiquitous
