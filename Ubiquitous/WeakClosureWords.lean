import Ubiquitous.SpaceabilityWords

/-! # Vector witnesses for finitely supported coefficient functionals

A word whose first letters are initial, followed by a neutral letter, realises
a whole finite list of coefficients and annihilates all subsequent arrows.
Orthogonal isometric copies of the word space yield weakly null witnesses.
-/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace Ubiquitous.Spaceability.Words

variable {N : ℕ} {σ : Fin N → Type*} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]

/-- The neutral letter at the cut makes every longer partial permutation vanish. -/
theorem unit_single_neutral (initial final w : Word σ) (n : Fin N)
    (hp : hasPrefix w initial n.val) (hn : w n ≠ initial n) (k : ℕ) :
    unit initial final k (EuclideanSpace.single w (1:ℂ)) =
      if k ≤ n.val then EuclideanSpace.single (flip initial final k w) 1 else 0 := by
  classical
  have he : hasPrefix (flip initial final k w) final k ↔ hasPrefix w initial k := by
    constructor
    · intro h j hj
      have hh := h j hj
      simpa [flip_at, hj, Equiv.apply_eq_iff_eq_symm_apply] using hh
    · intro h j hj
      simp [flip_at, hj, h j hj]
  rw [unit, partialPerm_single, flip_symm]
  by_cases hk : k ≤ n.val
  · have hh := he.mpr (fun j hj => hp j (lt_of_lt_of_le hj hk))
    simp [hk, hh]
  · have hh : ¬hasPrefix (flip initial final k w) final k := fun h =>
      hn (he.mp h n (Nat.lt_of_not_ge hk))
    simp [hk, hh]

/-- Every functional on the finite Euclidean coefficient space is realised,
with its exact norm, by a pair on the word space.  The formula also covers
all larger indices and gives zero there. -/
theorem neutral_word_coefficients (initial final w : Word σ) (n : Fin N)
    (hsep : ∀ j, initial j ≠ final j) (hp : hasPrefix w initial n.val)
    (hn : w n ≠ initial n) (c : EuclideanSpace ℂ (Fin (n.val+1))) :
    ∃ y : EuclideanSpace ℂ (Word σ), ‖y‖ = ‖c‖ ∧
      ∀ k : ℕ, ⟪y, unit initial final k (EuclideanSpace.single w 1)⟫_ℂ =
        if hk : k ≤ n.val then conj (c ⟨k,by omega⟩) else 0 := by
  classical
  let e (i : Fin (n.val+1)) := EuclideanSpace.single (flip initial final i.val w) (1:ℂ)
  have different (i j : Fin (n.val+1)) (h : i < j) :
      flip initial final i.val w ≠ flip initial final j.val w := by
    intro eq
    let l : Fin N := ⟨i.val, by have := n.isLt; omega⟩
    have low : l.val < n.val := by dsimp [l]; omega
    have h' := congrFun eq l
    have hli : ¬l.val < i.val := by simp [l]
    have hlj : l.val < j.val := h
    simpa [flip_at, hli, hlj, hp l low, hsep l] using h'
  have orth : Orthonormal ℂ e := by
    constructor
    · intro i; simp [e]
    · intro i j hij
      have hne : flip initial final i.val w ≠ flip initial final j.val w := by
        rcases lt_or_gt_of_ne hij with h|h
        · exact different i j h
        · exact (different j i h).symm
      simp [e, EuclideanSpace.inner_single_left, hne]
  let y := ∑ i, c i • e i
  have inn : ⟪y,y⟫_ℂ = ⟪c,c⟫_ℂ := by
    rw [PiLp.inner_apply c c]
    simpa only [y, RCLike.inner_apply'] using orth.inner_sum (fun i => c i) (fun i => c i) Finset.univ
  have hy : ‖y‖ = ‖c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, inn]
  refine ⟨y,hy,?_⟩
  intro k
  rw [unit_single_neutral initial final w n hp hn k]
  split <;> rename_i hk
  · exact orth.inner_left_fintype (fun i => c i) ⟨k,by omega⟩
  · simp [hk]


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Orthogonal isometric copies of each fixed vector are weakly null. -/
theorem tendsto_inner_orthogonal_copies
    (J : ℕ → E →ₗᵢ[ℂ] H)
    (horth : ∀ i j, i ≠ j → ∀ u v, ⟪J i u,J j v⟫_ℂ = 0)
    (x : E) (v : H) : Tendsto (fun n => ⟪v,J n x⟫_ℂ) atTop (𝓝 0) := by
  by_cases hx : x = 0
  · simp [hx]
  let z := (‖x‖ : ℂ)⁻¹ • x
  have hz : ‖z‖ = 1 := norm_smul_inv_norm hx
  have on : Orthonormal ℂ (fun n => J n z) :=
    ⟨fun n => (J n).norm_map z |>.trans hz, fun i j h => horth i j h z z⟩
  have h := (on.inner_products_summable v).tendsto_atTop_zero
  have ht : Tendsto (fun n => ⟪v,J n z⟫_ℂ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Real.sqrt_sq, norm_inner_symm (J _ z)] using h.sqrt
  have hz' : (‖x‖ : ℂ) • z = x := by
    simp [z, smul_smul, norm_ne_zero_iff.mpr hx]
  simpa only [← inner_smul_right, ← map_smul, hz', mul_zero] using
    (ht.const_mul (‖x‖ : ℂ))

/-- After amplification by orthogonal isometries, the finite coefficient pair
is realised by two weakly null sequences. -/
theorem neutral_word_weakly_null_pairs (initial final w : Word σ) (n : Fin N)
    (hsep : ∀ j, initial j ≠ final j) (hp : hasPrefix w initial n.val)
    (hn : w n ≠ initial n) (c : EuclideanSpace ℂ (Fin (n.val+1)))
    (J : ℕ → EuclideanSpace ℂ (Word σ) →ₗᵢ[ℂ] H)
    (horth : ∀ i j, i ≠ j → ∀ u v, ⟪J i u,J j v⟫_ℂ = 0)
    (A : ℕ → Operator H) (hA : ∀ k j, A j (J k (EuclideanSpace.single w 1)) =
      J k (unit initial final j (EuclideanSpace.single w 1))) :
    ∃ x y : ℕ → H, (∀ m, ‖x m‖ = 1 ∧ ‖y m‖ = ‖c‖) ∧
      (∀ m k, ⟪y m,A k (x m)⟫_ℂ =
        if hk : k ≤ n.val then conj (c ⟨k,by omega⟩) else 0) ∧
      (∀ v : H, Tendsto (fun m => ⟪v,x m⟫_ℂ) atTop (𝓝 0)) ∧
      (∀ v : H, Tendsto (fun m => ⟪v,y m⟫_ℂ) atTop (𝓝 0)) := by
  let x := EuclideanSpace.single w (1:ℂ)
  have hx : ‖x‖ = 1 := by simp [x]
  obtain ⟨y,hy,hxy⟩ := neutral_word_coefficients initial final w n hsep hp hn c
  exact ⟨fun m => J m x, fun m => J m y,
    fun m => ⟨(J m).norm_map x |>.trans hx, (J m).norm_map y |>.trans hy⟩,
    fun m k => by dsimp [x]; rw [hA, LinearIsometry.inner_map_map, hxy],
    tendsto_inner_orthogonal_copies J horth x, tendsto_inner_orthogonal_copies J horth y⟩


/-- For an arbitrary ℓ² Riesz vector the preceding pair has norm product
bounded by the norm of the whole vector, as required by the closure criterion. -/
theorem neutral_word_coordinate_pairs (initial final w : Word σ) (n : Fin N)
    (hsep : ∀ j, initial j ≠ final j) (hp : hasPrefix w initial n.val)
    (hn : w n ≠ initial n) (d : Coefficients)
    (J : ℕ → EuclideanSpace ℂ (Word σ) →ₗᵢ[ℂ] H)
    (horth : ∀ i j, i ≠ j → ∀ u v, ⟪J i u,J j v⟫_ℂ = 0)
    (A : ℕ → Operator H) (hA : ∀ k j, A j (J k (EuclideanSpace.single w 1)) =
      J k (unit initial final j (EuclideanSpace.single w 1))) :
    ∃ x y : ℕ → H, (∀ m, ‖x m‖ = 1 ∧ ‖y m‖ ≤ ‖d‖) ∧
      (∀ m k, ⟪y m,A k (x m)⟫_ℂ = if k ≤ n.val then conj (d k) else 0) ∧
      (∀ v : H, Tendsto (fun m => ⟪v,x m⟫_ℂ) atTop (𝓝 0)) ∧
      (∀ v : H, Tendsto (fun m => ⟪v,y m⟫_ℂ) atTop (𝓝 0)) := by
  let c : EuclideanSpace ℂ (Fin (n.val+1)) := WithLp.toLp 2 (fun i => d i.val)
  have hc : ‖c‖ ≤ ‖d‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    change ∑ i : Fin (n.val+1), ‖d i.val‖^2 ≤ ‖d‖^2
    rw [Fin.sum_univ_eq_sum_range (fun j => ‖d j‖^2)]
    simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) d (Finset.range (n.val+1))
  obtain ⟨x,y,hb,hxy,hx,hy⟩ :=
    neutral_word_weakly_null_pairs initial final w n hsep hp hn c J horth A hA
  refine ⟨x,y,fun m => ⟨(hb m).1,(hb m).2.le.trans hc⟩, ?_,hx,hy⟩
  intro m k
  rw [hxy]
  split <;> simp_all [c]

/-- The tower labels generators from zero, while the first nonconstant word
unit has prefix length one. The coefficient of the empty prefix is set to zero. -/
theorem neutral_word_successor_pairs (initial final w : Word σ)
    (n : ℕ) (hnN : n+1 < N) (hsep : ∀ j, initial j ≠ final j)
    (hp : hasPrefix w initial (n+1)) (hn : w ⟨n+1,hnN⟩ ≠ initial ⟨n+1,hnN⟩)
    (d : Coefficients) (J : ℕ → EuclideanSpace ℂ (Word σ) →ₗᵢ[ℂ] H)
    (horth : ∀ i j, i ≠ j → ∀ u v, ⟪J i u,J j v⟫_ℂ = 0)
    (A : ℕ → Operator H) (hA : ∀ k j, A j (J k (EuclideanSpace.single w 1)) =
      J k (unit initial final (j+1) (EuclideanSpace.single w 1))) :
    ∃ x y : ℕ → H, (∀ m, ‖x m‖ = 1 ∧ ‖y m‖ ≤ ‖d‖) ∧
      (∀ m k, ⟪y m,A k (x m)⟫_ℂ = if k ≤ n then conj (d k) else 0) ∧
      (∀ v : H, Tendsto (fun m => ⟪v,x m⟫_ℂ) atTop (𝓝 0)) ∧
      (∀ v : H, Tendsto (fun m => ⟪v,y m⟫_ℂ) atTop (𝓝 0)) := by
  let c : EuclideanSpace ℂ (Fin (n+1+1)) :=
    WithLp.toLp 2 (Fin.cases 0 (fun j : Fin (n+1) => d j.val))
  have hc : ‖c‖ ≤ ‖d‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp only [c, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [Fin.sum_univ_eq_sum_range (fun j => ‖d j‖^2)]
    simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) d (Finset.range (n+1))
  let x := EuclideanSpace.single w (1:ℂ)
  have hx : ‖x‖ = 1 := by simp [x]
  obtain ⟨y,hy,hxy⟩ := neutral_word_coefficients initial final w ⟨n+1,hnN⟩ hsep hp hn c
  refine ⟨fun k => J k x,fun k => J k y,fun k => ⟨(J k).norm_map x |>.trans hx,
    ((J k).norm_map y).le.trans (hy.le.trans hc)⟩,?_,
    tendsto_inner_orthogonal_copies J horth x,tendsto_inner_orthogonal_copies J horth y⟩
  intro m k
  change ⟪J m y,A k (J m (EuclideanSpace.single w 1))⟫_ℂ = _
  rw [hA, LinearIsometry.inner_map_map, hxy]
  by_cases hk : k ≤ n
  · have hle : k+1 ≤ n+1 := by omega
    simp only [Fin.val_mk, hle, hk, dite_true, ite_true]
    change conj (c (⟨k,by omega⟩ : Fin (n+1)).succ) = _
    rfl
  · have hle : ¬k+1 ≤ n+1 := by omega
    simp [hle,hk]

end Ubiquitous.Spaceability.Words
