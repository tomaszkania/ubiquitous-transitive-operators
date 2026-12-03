import Ubiquitous.WeakClosureWords
import Ubiquitous.WeakClosureCopies
import Ubiquitous.WeakClosureEvaluation

/-! # Prefix projections for the top matrix units

The first-coordinate mask supports each subsequent arrow. The last-coordinate
mask supports its adjoint. A neutral letter annihilates the first of these
masks, independently of all later letters.
-/

noncomputable section
open scoped InnerProductSpace

namespace Ubiquitous.Spaceability.Words

variable {N : ℕ} {σ : Fin N → Type*} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]

/-- Coordinate projection onto words with the prescribed initial string. -/
def prefixProjection (p : Word σ) (k : ℕ) : Operator (EuclideanSpace ℂ (Word σ)) := by
  classical
  exact partialPerm (Equiv.refl _) (fun w => hasPrefix w p k)

open scoped Classical in
theorem prefixProjection_apply (p : Word σ) (k : ℕ) (x : EuclideanSpace ℂ (Word σ)) (w : Word σ) :
    prefixProjection p k x w = if hasPrefix w p k then x w else 0 := by
  classical
  simp [prefixProjection]

theorem norm_prefixProjection_le (p : Word σ) (k : ℕ) : ‖prefixProjection p k‖ ≤ 1 := by
  classical
  exact partialPerm_norm _ _

/-- The two masks are the initial and final projections of the same matrix
unit. Thus both can be transported by a single operator and its adjoint. -/
theorem unit_support_projections (initial final : Word σ) (k : ℕ) :
    (unit initial final k).adjoint * unit initial final k = prefixProjection initial k ∧
    unit initial final k * (unit initial final k).adjoint = prefixProjection final k := by
  classical
  let e := flip initial final k
  have he (w : Word σ) : hasPrefix (e.symm w) final k ↔ hasPrefix w initial k := by
    change hasPrefix ((flip initial final k).symm w) final k ↔ _
    rw [flip_symm]
    constructor <;> intro hw j hj
    · simpa [flip_at, hj, Equiv.apply_eq_iff_eq_symm_apply] using hw j hj
    · simp [flip_at, hj, hw j hj]
  constructor <;> ext x w
  · change (partialPerm e (fun v => hasPrefix v final k)).adjoint
        (partialPerm e (fun v => hasPrefix v final k) x) w = _
    by_cases hw : hasPrefix w initial k
    · have h' := (he w).mpr hw
      simp [prefixProjection_apply, hw, h']
    · have h' := mt (he w).mp hw
      simp [prefixProjection_apply, hw, h']
  · change partialPerm e (fun v => hasPrefix v final k)
        ((partialPerm e (fun v => hasPrefix v final k)).adjoint x) w = _
    by_cases hw : hasPrefix w final k <;> simp [prefixProjection_apply, hw]

theorem unit_factors_prefix (initial final : Word σ) (n k : ℕ) (h : n ≤ k)
    (x : EuclideanSpace ℂ (Word σ)) :
    unit initial final k (prefixProjection initial n x) = unit initial final k x := by
  classical
  ext w
  by_cases hw : hasPrefix w final k
  · have hh : hasPrefix (flip initial final k w) initial n := by
      intro j hj
      have hk := lt_of_lt_of_le hj h
      simp [flip_at, hk, hw j hk]
    simp [unit, hw, prefixProjection_apply, hh]
  · simp [unit, hw]

theorem adjoint_unit_factors_prefix (initial final : Word σ) (n k : ℕ) (h : n ≤ k)
    (x : EuclideanSpace ℂ (Word σ)) :
    (unit initial final k).adjoint (prefixProjection final n x) = (unit initial final k).adjoint x := by
  classical
  ext w
  by_cases hw : hasPrefix ((flip initial final k).symm w) final k
  · have hh : hasPrefix ((flip initial final k).symm w) final n :=
      fun j hj => hw j (lt_of_lt_of_le hj h)
    simp [unit, hw, prefixProjection_apply, hh]
  · simp [unit, hw]

theorem prefixProjection_single_neutral (initial w : Word σ) (n : Fin N)
    (hn : w n ≠ initial n) :
    prefixProjection initial (n.val+1) (EuclideanSpace.single w (1:ℂ)) = 0 := by
  classical
  ext j
  by_cases h : j=w
  · subst j
    have hh : ¬hasPrefix w initial (n.val+1) := fun h => hn (h n (Nat.lt_succ_self _))
    simp [prefixProjection_apply, hh]
  · simp [prefixProjection_apply, EuclideanSpace.single_apply, h]

end Ubiquitous.Spaceability.Words

namespace Ubiquitous.WeakClosure
open IspMinimal

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- At either endpoint, the one-step norm ratio for the reference embedding
is exactly the modulus of its coefficient, 1/√2. -/
theorem endpoint_reference_norm (d : ℕ) (h : 1 ≤ d) (i : Fin (d+1))
    (hi : i = 0 ∨ i = Fin.last d) (T : Operator K) (x : K) :
    ‖sing i (T (Vmap d K x i))‖ = ‖isq2‖ * ‖T x‖ := by
  rcases hi with rfl|rfl <;> rw [norm_sing]
  · rw [Vmap_apply_zero h, map_smul, norm_smul]
  · rw [Vmap_apply_last h, map_smul, norm_smul]

theorem norm_reference_coefficient_lt_one : ‖isq2‖ < 1 := by
  nlinarith [IspMinimal.norm_isq2_sq, norm_nonneg isq2]

/-- The one-step ratio for endpoint corners implies strong convergence to zero
of their global ampliations on the completion of the tower. -/
theorem tendsto_zero_of_stage_contractions {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
    (V : ∀ n, E n →ₗᵢ[ℂ] E (n+1)) (J : ∀ n, E n →ₗᵢ[ℂ] H)
    (hJ : ∀ n x, J (n+1) (V n x) = J n x) (hD : Dense (⋃ n, Set.range (J n)))
    (P : ℕ → Operator H) (hP : ∀ n, ‖P n‖ ≤ 1) (S : ∀ n, Operator (E n))
    (hS : ∀ n x, P n (J n x) = J n (S n x)) (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (hV : ∀ n x, ‖S (n+1) (V n x)‖ = q * ‖S n x‖) :
    ∀ x : H, Filter.Tendsto (fun n => P n x) Filter.atTop (nhds 0) := by
  apply tendsto_zero_of_dense_geometric_bounds P hP _ hD q hq hq'
  intro y hy
  obtain ⟨m,z,rfl⟩ := Set.mem_iUnion.mp hy
  refine ⟨m,?_⟩
  have he (k : ℕ) : J (m+k) (iteratedReference V m k z) = J m z := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hJ (m+k) _).trans ih
  have normeq (k : ℕ) : ‖S (m+k) (iteratedReference V m k z)‖ = q^k*‖S m z‖ := by
    induction k with
    | zero => simp [iteratedReference]
    | succ k ih =>
      change ‖S (m+k+1) (V (m+k) (iteratedReference V m k z))‖ = _
      rw [hV, ih, pow_succ']; ring
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  calc
    ‖P (m+k) (J m z)‖ = q^k * ‖S m z‖ := by
      conv_lhs => rw [← he k, hS, LinearIsometry.norm_map, normeq]
    _ ≤ _ := by
      have hb : ‖S m z‖ ≤ ‖J m z‖ := by
        simpa [hS] using (P m).le_of_opNorm_le (hP m) (J m z)
      simpa using mul_le_mul_of_nonneg_left hb (pow_nonneg hq k)

/-- An ampliation agrees on each finite level also after taking adjoints,
provided that the finite adjoints respect the reference inclusions. This
identifies the global initial and final projections on the dense union. -/
theorem adjoint_agrees_on_stages {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
    (V : ∀ n, E n →ₗᵢ[ℂ] E (n+1)) (J : ∀ n, E n →ₗᵢ[ℂ] H)
    (hJ : ∀ n x, J (n+1) (V n x) = J n x) (hD : Dense (⋃ n, Set.range (J n)))
    (A : Operator H) (D : ∀ n, Operator (E n)) (hA : ∀ n x, A (J n x) = J n (D n x))
    (hV : ∀ n x, (D (n+1)).adjoint (V n x) = V n ((D n).adjoint x)) :
    ∀ n x, A.adjoint (J n x) = J n ((D n).adjoint x) := by
  have grow (n m : ℕ) (h : n ≤ m) (x : E n) :
      ∃ z : E m, J m z = J n x ∧ J m ((D m).adjoint z) = J n ((D n).adjoint x) := by
    induction m, h using Nat.le_induction with
    | base => exact ⟨x,rfl,rfl⟩
    | succ m _ ih =>
      obtain ⟨z,hz,hz'⟩ := ih
      exact ⟨V m z,(hJ m z).trans hz,by rw [hV, hJ, hz']⟩
  intro n x
  apply ext_inner_right ℂ
  intro y
  have eq : Set.EqOn (fun z => ⟪A.adjoint (J n x),z⟫_ℂ)
      (fun z => ⟪J n ((D n).adjoint x),z⟫_ℂ) (⋃ k, Set.range (J k)) := by
    intro z hz
    obtain ⟨k,z,rfl⟩ := Set.mem_iUnion.mp hz
    let l := max n k
    obtain ⟨x',hx,hx'⟩ := grow n l (le_max_left ..) x
    obtain ⟨z',hz,_⟩ := grow k l (le_max_right ..) z
    dsimp only
    rw [← hz, ← hx', A.adjoint_inner_left, hA, ← hx,
      LinearIsometry.inner_map_map, LinearIsometry.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
  exact eq.closure (by fun_prop) (by fun_prop) (hD y)

end Ubiquitous.WeakClosure
