import Ubiquitous.SpaceabilityGeometry

/-! # The matrix units on words in a finite tensor product

A word records one basis index in each tensor factor. The `k`th matrix unit
changes the first `k` first coordinates to last coordinates and annihilates
the other basis vectors; its action on the remaining coordinates is the identity.
The two estimates are independent of the number and sizes of the tensor factors.
-/

noncomputable section

namespace Ubiquitous.Spaceability.Words

open scoped InnerProductSpace

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A permutation matrix restricted to prescribed output coordinates. -/
def partialPerm (e : W ≃ W) (p : W → Prop) [DecidablePred p] :
    Operator (EuclideanSpace ℂ W) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun w => if p w then x (e w) else 0)
    map_add' := by intro x y; ext w; by_cases h : p w <;> simp [h]
    map_smul' := by intro c x; ext w; by_cases h : p w <;> simp [h] }

@[simp] theorem partialPerm_apply (e : W ≃ W) (p : W → Prop) [DecidablePred p]
    (x : EuclideanSpace ℂ W) (w : W) :
    partialPerm e p x w = if p w then x (e w) else 0 := rfl

theorem partialPerm_norm (e : W ≃ W) (p : W → Prop) [DecidablePred p] :
    ‖partialPerm e p‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ w : W, ‖x (e w)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro w _
      by_cases hw : p w <;> simp [hw]
    _ = _ := e.sum_comp (fun w => ‖x w‖^2)

theorem partialPerm_single (e : W ≃ W) (p : W → Prop) [DecidablePred p] (w : W) :
    partialPerm e p (EuclideanSpace.single w (1:ℂ)) =
      if p (e.symm w) then EuclideanSpace.single (e.symm w) 1 else 0 := by
  ext j
  by_cases hj : j = e.symm w
  · subst j; split <;> simp_all
  · have hje : e j ≠ w := fun h => hj ((e.eq_symm_apply).mpr h)
    by_cases h : p (e.symm w) <;> simp [h, hj, hje]

@[simp] theorem partialPerm_adjoint_apply (e : W ≃ W) (p : W → Prop) [DecidablePred p]
    (x : EuclideanSpace ℂ W) (w : W) :
    (partialPerm e p).adjoint x w = if p (e.symm w) then x (e.symm w) else 0 := by
  have h := (partialPerm e p).adjoint_inner_right (EuclideanSpace.single w 1) x
  rw [EuclideanSpace.inner_single_left, partialPerm_single] at h
  split <;> rename_i hh <;> simpa [hh, EuclideanSpace.inner_single_left] using h

variable {N : ℕ} {σ : Fin N → Type*} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]

/-- The basis words use their own alphabet in each factor. -/
abbrev Word (σ : Fin N → Type*) := (j : Fin N) → σ j

/-- Interchange the specified first and last letters in each of the first `k` positions. -/
def flip (initial final : Word σ) (k : ℕ) : Word σ ≃ Word σ :=
  Equiv.piCongrRight fun j => if j.val < k then Equiv.swap (initial j) (final j) else Equiv.refl _

@[simp] theorem flip_at (initial final w : Word σ) (k : ℕ) (j : Fin N) :
    flip initial final k w j = if j.val < k then Equiv.swap (initial j) (final j) (w j) else w j := by
  by_cases hj : j.val < k <;> simp [flip, Equiv.piCongrRight, hj]

theorem flip_symm (initial final : Word σ) (k : ℕ) :
    (flip initial final k).symm = flip initial final k := by
  ext w j; change (if _ then _ else _ : σ j ≃ σ j).symm (w j) = _
  split <;> simp_all [flip_at]

/-- Coordinates before position `k` agree with the given prefix. -/
def hasPrefix (w pre : Word σ) (k : ℕ) : Prop := ∀ j : Fin N, j.val < k → w j = pre j

/-- The next letter is the specified first letter. -/
def nextInitial (w initial : Word σ) (k : ℕ) : Prop := ∀ j : Fin N, j.val = k → w j = initial j

private theorem prefix_flip (initial final w : Word σ) (k : ℕ) :
    hasPrefix (flip initial final k w) final k ↔ hasPrefix w initial k := by
  constructor <;> intro h j hj
  · have h' := h j hj
    simpa [flip_at, hj, Equiv.apply_eq_iff_eq_symm_apply] using h'
  · simp [hj, h j hj]

private theorem next_flip (initial final w : Word σ) (k : ℕ) :
    nextInitial (flip initial final k w) initial k ↔ nextInitial w initial k := by
  constructor <;> intro h j hj
  · simpa [flip_at, hj] using h j hj
  · simp [flip_at, hj, h j hj]

/-- The product of the first `k` first-to-last matrix units. -/
def unit (initial final : Word σ) (k : ℕ) : Operator (EuclideanSpace ℂ (Word σ)) := by
  classical
  exact partialPerm (flip initial final k) (fun w => hasPrefix w final k)

/-- Distinct output masks in the first half of the split are disjoint. -/
private theorem outputs_disjoint (initial final w : Word σ) (hsep : ∀ j, initial j ≠ final j)
    {i j : ℕ} (hi : i < j) (hj : j ≤ N) (ha : nextInitial w initial i)
    (hb : hasPrefix w final j) : False := by
  let k : Fin N := ⟨i, by omega⟩
  exact hsep k ((ha k rfl).symm.trans (hb k hi))

/-- Distinct input masks in the complementary half of the split are disjoint. -/
private theorem inputs_disjoint (initial w : Word σ) {i j : ℕ} (hi : i < j)
    (ha : ¬nextInitial w initial i) (hb : hasPrefix w initial j) : False := by
  apply ha
  intro k hk
  apply hb
  omega

private theorem disjoint_inner {u v : EuclideanSpace ℂ W}
    (h : ∀ w, u w = 0 ∨ v w = 0) : ⟪u,v⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro w _
  rcases h w with hu|hv <;> simp [*]

/-- The norm of every finite combination of top matrix units on a concrete
word space is bounded on both sides by the Euclidean coefficient norm. -/
theorem word_model_bound (initial final : Word σ) (hsep : ∀ j, initial j ≠ final j)
    (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ N) (a : ℕ → ℂ) :
    coefficientNorm a s ≤ ‖∑ i ∈ s, a i • unit initial final i‖ ∧
      ‖∑ i ∈ s, a i • unit initial final i‖ ≤ 2*coefficientNorm a s := by
  classical
  let B := fun i => partialPerm (flip initial final i) (fun w => hasPrefix w final i ∧ nextInitial w initial i)
  let C := fun i => partialPerm (flip initial final i) (fun w => hasPrefix w final i ∧ ¬nextInitial w initial i)
  let z := EuclideanSpace.single initial (1:ℂ)
  have hz (i : ℕ) : unit initial final i z = EuclideanSpace.single (flip initial final i initial) 1 := by
    have hp : hasPrefix initial initial i := fun j _ => rfl
    simp [unit, z, partialPerm_single, flip_symm, prefix_flip, hp]
  have diff {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
      flip initial final i initial ≠ flip initial final j initial := by
    intro eq
    let k : Fin N := ⟨i, by omega⟩
    have he := congrFun eq k
    simp [flip_at, k, hij] at he
    exact hsep k he
  refine finite_model_bound (unit initial final) B C a s ?_ (fun i _ => partialPerm_norm _ _)
    (fun i _ => partialPerm_norm _ _) ?_ ?_ z (by simp [z]) (fun i _ => by simp [hz]) ?_
  · intro i _; ext x w
    by_cases hp : hasPrefix w final i <;> by_cases hn : nextInitial w initial i <;> simp [B,C,unit,hp,hn]
  · intro i hi j hj hij x y
    apply disjoint_inner
    intro w
    by_cases h1 : hasPrefix w final i ∧ nextInitial w initial i
    · right
      have h2 : ¬ (hasPrefix w final j ∧ nextInitial w initial j) := by
        intro hh
        rcases lt_or_gt_of_ne hij with h | h
        · exact outputs_disjoint initial final w hsep h (hs j hj) h1.2 hh.1
        · exact outputs_disjoint initial final w hsep h (hs i hi) hh.2 h1.1
      simp [B,h2]
    · left; simp [B,h1]
  · intro i hi j hj hij x y
    apply disjoint_inner
    intro w
    by_cases h1 : hasPrefix w initial i ∧ ¬nextInitial w initial i
    · right
      have h2 : ¬ (hasPrefix w initial j ∧ ¬nextInitial w initial j) := by
        intro hh
        rcases lt_or_gt_of_ne hij with h | h
        · exact inputs_disjoint initial w h h1.2 hh.1
        · exact inputs_disjoint initial w h hh.2 h1.1
      simp [C,flip_symm,prefix_flip,next_flip,h2]
    · left; simp [C,flip_symm,prefix_flip,next_flip,h1]

  · intro i hi j hj hij
    rw [hz, hz, EuclideanSpace.inner_single_left]
    have hne : flip initial final i initial ≠ flip initial final j initial := by
      rcases lt_or_gt_of_ne hij with h|h
      · exact diff h (hs j hj)
      · exact (diff h (hs i hi)).symm
    simp [hne]

end Ubiquitous.Spaceability.Words
