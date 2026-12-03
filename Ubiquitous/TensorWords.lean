import Ubiquitous.SpaceabilitySlots
import Ubiquitous.SpaceabilityWords
import Mathlib.Data.Fin.Tuple.Basic

/-! # Tensor coordinates for the finite stages of the tower

The new factor is the last letter of a basis word. Block-diagonal amplification
preserves each fixed last letter. A first-to-last corner appends one endpoint
matrix unit to the preceding full product. -/

noncomputable section

namespace Ubiquitous.Spaceability.TensorWords

open IspMinimal Words

variable {K K' : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
variable {W : Type} [Fintype W]

/-- Read the old word and then the new slot. -/
def flatten {d : ℕ} (a : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) :
    Pw d K ≃ₗᵢ[ℂ] EuclideanSpace ℂ (W × Fin (d+1)) :=
  (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin (d+1) => a)).trans <|
    (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (_ : Fin (d+1)) (_ : W) => ℂ)).symm.trans <|
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _))

@[simp] theorem flatten_apply {d : ℕ} (a : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) (x : Pw d K)
    (p : W × Fin (d+1)) : flatten a x p = a (x p.2) p.1 := rfl

/-- The chart for an abstract successor with the selected slot coordinates. -/
def flattenStep {d : ℕ} (repr : K' ≃ₗᵢ[ℂ] Pw d K) (a : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) :=
  repr.trans (flatten a)

@[simp] theorem flattenStep_apply {d : ℕ} (repr : K' ≃ₗᵢ[ℂ] Pw d K)
    (a : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) (x : K') (p : W × Fin (d+1)) :
    flattenStep repr a x p = a (repr x p.2) p.1 := rfl

@[simp] theorem flatten_lift {d : ℕ} (a : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) (A : Operator K)
    (x : Pw d K) (p : W × Fin (d+1)) : flatten a (lift d A x) p = a (A (x p.2)) p.1 := rfl

@[simp] theorem flatten_slotCorner {d : ℕ} (a : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) (A : Operator K)
    (x : Pw d K) (p : W × Fin (d+1)) :
    flatten a (slotCorner d A x) p = if p.2 = Fin.last d then a (A (x 0)) p.1 else 0 := by
  by_cases hp : p.2 = Fin.last d <;> simp [sing_apply, hp]

/-- The alphabet sizes of the tower may vary at each stage. -/
abbrev Alphabet (d : ℕ → ℕ) {n : ℕ} (i : Fin n) := Fin (d i.val + 1)
abbrev Index (d : ℕ → ℕ) (n : ℕ) := (i : Fin n) → Alphabet d i

def firstWord (d : ℕ → ℕ) (n : ℕ) : Index d n := fun _ => 0
def lastWord (d : ℕ → ℕ) (n : ℕ) : Index d n := fun j => Fin.last (d j.val)

/-- Flatten directly onto functions indexed by words of length `n+1`. -/
def append {d : ℕ → ℕ} {n : ℕ} (a : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Index d n)) :
    Pw (d n) K ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Index d (n+1)) :=
  (flatten a).trans <| LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((Equiv.prodComm _ _).trans (Fin.snocEquiv (Alphabet d)))

@[simp] theorem append_apply {d : ℕ → ℕ} {n : ℕ} (a : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Index d n))
    (x : Pw (d n) K) (w : Index d (n+1)) :
    append a x w = a (x (w (Fin.last n))) (Fin.init w) := rfl

/-- The selected reference embedding appends either endpoint with coefficient
`1/√2`, and all other last letters have zero coefficient. -/
theorem append_Vmap {d : ℕ → ℕ} {n : ℕ} (hd : 1 ≤ d n)
    (a : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Index d n)) (x : K) (w : Index d (n+1)) :
    append a (Vmap (d n) K x) w = if w (Fin.last n) = 0 ∨ w (Fin.last n) = Fin.last (d n)
      then isq2 * a x (Fin.init w) else 0 := by
  rw [append_apply]
  by_cases h : w (Fin.last n) = 0
  · simp [h, Vmap_apply_zero hd, PiLp.smul_apply, smul_eq_mul]
  · by_cases h' : w (Fin.last n) = Fin.last (d n)
    · simp [h', Vmap_apply_last hd, PiLp.smul_apply, smul_eq_mul]
    · have hz : (Vmap (d n) K x) (w (Fin.last n)) = 0 := Vmap_apply_ne h h' x
      rw [hz]
      simp [h, h']

private theorem unit_full_apply {n : ℕ} {σ : Fin n → Type} [∀ j, Fintype (σ j)]
    [∀ j, DecidableEq (σ j)] (u v : Word σ) (x : EuclideanSpace ℂ (Word σ)) (w : Word σ) :
    unit u v n x w = if w = v then x u else 0 := by
  classical
  have hp : hasPrefix w v n ↔ w = v := ⟨fun h => funext (fun j => h j j.isLt),
    fun h j _ => congrFun h j⟩
  have hf : flip u v n v = u := by ext j; simp [flip_at, j.isLt]
  simp only [unit, partialPerm_apply]
  rw [hp]
  split
  · rename_i h; rw [h, hf]
  · rfl

/-- A top corner of the full endpoint matrix unit is the full endpoint unit
on the extended word. -/
theorem append_slotCorner_unit {d : ℕ → ℕ} {n : ℕ}
    (a : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Index d n)) (A : Operator K)
    (hA : ∀ x, a (A x) = unit (firstWord d n) (lastWord d n) n (a x)) (x : Pw (d n) K) :
    append a (slotCorner (d n) A x) =
      unit (firstWord d (n+1)) (lastWord d (n+1)) (n+1) (append a x) := by
  classical
  ext w
  have hlast : w = lastWord d (n+1) ↔
      w (Fin.last n) = Fin.last (d n) ∧ Fin.init w = lastWord d n := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · rintro ⟨h,hh⟩; funext j
      induction j using Fin.lastCases with
      | last => exact h
      | cast j => exact congrFun hh j
  change flatten a (slotCorner (d n) A x) (Fin.init w, w (Fin.last n)) = _
  rw [flatten_slotCorner, unit_full_apply, hA, unit_full_apply]
  by_cases h : w (Fin.last n) = Fin.last (d n) <;>
    by_cases h' : Fin.init w = lastWord d n <;> simp [h, h', hlast, firstWord] <;> rfl

/-- Amplifying an earlier endpoint unit by the identity leaves all the
remaining letters of the longer word untouched. -/
theorem append_lift_unit {d : ℕ → ℕ} {n k : ℕ} (hk : k ≤ n)
    (a : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Index d n)) (A : Operator K)
    (hA : ∀ x, a (A x) = unit (firstWord d n) (lastWord d n) k (a x)) (x : Pw (d n) K) :
    append a (lift (d n) A x) =
      unit (firstWord d (n+1)) (lastWord d (n+1)) k (append a x) := by
  classical
  ext w
  have hp : hasPrefix w (lastWord d (n+1)) k ↔ hasPrefix (Fin.init w) (lastWord d n) k := by
    constructor
    · intro h j hj; exact h j.castSucc hj
    · intro h j
      induction j using Fin.lastCases with
      | last => intro hj; exact False.elim (Nat.not_lt_of_ge hk hj)
      | cast j => exact h j
  let w' := flip (firstWord d (n+1)) (lastWord d (n+1)) k w
  have hi : Fin.init w' = flip (firstWord d n) (lastWord d n) k (Fin.init w) := by
    funext j
    change flip _ _ _ _ j.castSucc = _
    simp [flip_at, Fin.init, firstWord, lastWord]
  have he : w' (Fin.last n) = w (Fin.last n) := by
    simp [w', flip_at, Nat.not_lt_of_ge hk]
  change a (A (x (w (Fin.last n)))) (Fin.init w) = _
  rw [hA]
  simp only [unit, partialPerm_apply]
  rw [hp]
  split
  · change _ = a (x (w' (Fin.last n))) (Fin.init w')
    rw [hi, he]
  · rfl

/-- At stage zero the single coordinate is the empty word. -/
def emptyChart (d : ℕ → ℕ) : ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Index d 0) where
  toFun c := WithLp.toLp 2 fun _ => c
  invFun x := x default
  left_inv _ := rfl
  right_inv x := by ext w; exact congrArg (fun t => x t) (Subsingleton.elim default w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' c := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simp
    rfl

/-- A chart for each stage of any tower equipped with the selected block coordinates. -/
def stageChart (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
    (d : ℕ → ℕ) (base : E 0 ≃ₗᵢ[ℂ] ℂ)
    (repr : ∀ n, E (n+1) ≃ₗᵢ[ℂ] Pw (d n) (E n)) :
    (n : ℕ) → E n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Index d n)
  | 0 => base.trans (emptyChart d)
  | n+1 => (repr n).trans (append (stageChart E d base repr n))

@[simp] theorem stageChart_succ_apply (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℂ (E n)] (d : ℕ → ℕ) (base : E 0 ≃ₗᵢ[ℂ] ℂ)
    (repr : ∀ n, E (n+1) ≃ₗᵢ[ℂ] Pw (d n) (E n)) (n : ℕ) (x : E (n+1)) (w : Index d (n+1)) :
    stageChart E d base repr (n+1) x w =
      stageChart E d base repr n (repr n x (w (Fin.last n))) (Fin.init w) := rfl

/-- The selected connecting isometries append the reference vector in the
stage charts; at either endpoint the coefficient is multiplied by `1/√2`. -/
theorem stageChart_reference_apply (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℂ (E n)] (d : ℕ → ℕ) (base : E 0 ≃ₗᵢ[ℂ] ℂ)
    (repr : ∀ n, E (n+1) ≃ₗᵢ[ℂ] Pw (d n) (E n)) (n : ℕ) (hd : 1 ≤ d n)
    (V : E n →ₗᵢ[ℂ] E (n+1)) (hV : ∀ x, repr n (V x) = Vmap (d n) (E n) x)
    (x : E n) (w : Index d (n+1)) :
    stageChart E d base repr (n+1) (V x) w = if w (Fin.last n) = 0 ∨ w (Fin.last n) = Fin.last (d n)
      then isq2 * stageChart E d base repr n x (Fin.init w) else 0 := by
  change append _ (repr n (V x)) w = _
  rw [hV, append_Vmap hd]

/-- The selected sequence of full endpoint operators is represented by the
full prefix units at every stage, including the scalar initial level. -/
theorem stageChart_full_unit (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℂ (E n)] (d : ℕ → ℕ) (base : E 0 ≃ₗᵢ[ℂ] ℂ)
    (repr : ∀ n, E (n+1) ≃ₗᵢ[ℂ] Pw (d n) (E n)) (A : ∀ n, Operator (E n))
    (h0 : A 0 = 1) (hs : ∀ n x, repr n (A (n+1) x) = slotCorner (d n) (A n) (repr n x)) :
    ∀ n x, stageChart E d base repr n (A n x) =
      unit (firstWord d n) (lastWord d n) n (stageChart E d base repr n x) := by
  intro n
  induction n with
  | zero =>
    intro x
    ext w
    rw [h0, unit_full_apply]
    have h : w = lastWord d 0 := Subsingleton.elim _ _
    have hh : w = firstWord d 0 := Subsingleton.elim _ _
    rw [if_pos h, hh]
    rfl
  | succ n ih =>
    intro x
    change append _ (repr n (A (n+1) x)) = unit _ _ _ (append _ (repr n x))
    rw [hs]
    exact append_slotCorner_unit _ _ ih _

end Ubiquitous.Spaceability.TensorWords
