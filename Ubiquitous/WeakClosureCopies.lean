import Ubiquitous.Basic
import Minimal.Slots

/-! # Orthogonal copies of each finite tower level

At stage n+m+1, the mth copy of level n is inserted in a slot perpendicular
to the reference embedding. Every earlier copy already lies in the preceding
level, so these copies have pairwise orthogonal ranges.
-/

noncomputable section
open scoped InnerProductSpace

namespace Ubiquitous.WeakClosure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]

/-- The composite reference embedding over m succeeding levels. -/
def iteratedReference (V : ∀ n, E n →ₗᵢ[ℂ] E (n+1)) (n : ℕ) :
    (m : ℕ) → E n →ₗᵢ[ℂ] E (n+m)
  | 0 => LinearIsometry.id
  | m+1 => (V (n+m)).comp (iteratedReference V n m)

/-- The mth isometric copy uses the perpendicular embedding for the last
step only. Its displayed formula fixes the precise coordinates of the copy. -/
def perpendicularCopy (V W : ∀ n, E n →ₗᵢ[ℂ] E (n+1)) (J : ∀ n, E n →ₗᵢ[ℂ] H)
    (n m : ℕ) : E n →ₗᵢ[ℂ] H :=
  (J (n+m+1)).comp ((W (n+m)).comp (iteratedReference V n m))

theorem perpendicularCopy_pairwise_orthogonal
    (V W : ∀ n, E n →ₗᵢ[ℂ] E (n+1)) (J : ∀ n, E n →ₗᵢ[ℂ] H)
    (hJ : ∀ n x, J (n+1) (V n x) = J n x)
    (hW : ∀ n u v, ⟪V n u,W n v⟫_ℂ = 0) (n i j : ℕ) (hij : i ≠ j) (u v : E n) :
    ⟪perpendicularCopy V W J n i u,perpendicularCopy V W J n j v⟫_ℂ = 0 := by
  have grow (k l : ℕ) (hl : k ≤ l) : Set.range (J k) ⊆ Set.range (J l) := by
    induction l, hl using Nat.le_induction with
    | base => exact fun _ h => h
    | succ l _ ih =>
      rintro x hx
      obtain ⟨z,rfl⟩ := ih hx
      exact ⟨V l z,hJ l z⟩
  have ltcase (i j : ℕ) (hl : i < j) (u v : E n) :
      ⟪perpendicularCopy V W J n i u,perpendicularCopy V W J n j v⟫_ℂ = 0 := by
    have hu : perpendicularCopy V W J n i u ∈ Set.range (J (n+i+1)) :=
      ⟨W (n+i) (iteratedReference V n i u),rfl⟩
    obtain ⟨z,hz⟩ := grow (n+i+1) (n+j) (by omega) hu
    rw [← hz, ← hJ (n+j) z]
    exact ((J (n+j+1)).inner_map_map _ _).trans (hW _ _ _)
  rcases lt_or_gt_of_ne hij with h|h
  · exact ltcase i j h u v
  · rw [← inner_conj_symm, ltcase j i h v u, map_zero]

/-- An ampliated operator acts on each perpendicular copy by its original
finite-level matrix whenever the two embeddings intertwine its successive lifts. -/
theorem perpendicularCopy_intertwines
    (V W : ∀ n, E n →ₗᵢ[ℂ] E (n+1)) (J : ∀ n, E n →ₗᵢ[ℂ] H)
    (n : ℕ) (D : ∀ m, Operator (E (n+m))) (A : Operator H)
    (hJ : ∀ m x, A (J (n+m) x) = J (n+m) (D m x))
    (hV : ∀ m x, D (m+1) (V (n+m) x) = V (n+m) (D m x))
    (hW : ∀ m x, D (m+1) (W (n+m) x) = W (n+m) (D m x))
    (m : ℕ) (x : E n) :
    A (perpendicularCopy V W J n m x) = perpendicularCopy V W J n m (D 0 x) := by
  have he (k : ℕ) : D k (iteratedReference V n k x) = iteratedReference V n k (D 0 x) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hV k _).trans (congrArg (V (n+k)) ih)
  exact (hJ (m+1) _).trans (congrArg (J (n+m+1))
    ((hW m _).trans (congrArg (W (n+m)) (he m))))

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A nonendpoint slot is an isometry orthogonal to the actual reference
vector used in the block construction. -/
def neutralSlot (d : ℕ) (i : Fin (d+1)) : K →ₗᵢ[ℂ] IspMinimal.Pw d K :=
  ⟨(IspMinimal.sing i).toLinearMap,IspMinimal.norm_sing i⟩

theorem neutralSlot_orthogonal (d : ℕ) (i : Fin (d+1)) (hi : i ≠ 0) (hj : i ≠ Fin.last d)
    (x y : K) : ⟪IspMinimal.Vmap d K x,neutralSlot d i y⟫_ℂ = 0 := by
  change ⟪IspMinimal.Vmap d K x,IspMinimal.sing i y⟫_ℂ = 0
  rw [IspMinimal.inner_sing, IspMinimal.Vmap_apply_ne hi hj, inner_zero_left]

/-- The diagonal lift acts independently on each copy in a neutral slot. -/
theorem neutralSlot_intertwines (d : ℕ) (i : Fin (d+1)) (T : Operator K) (x : K) :
    IspMinimal.lift d T (neutralSlot d i x) = neutralSlot d i (T x) := by
  apply PiLp.ext
  intro j
  change T ((IspMinimal.sing i x) j) = (IspMinimal.sing i (T x)) j
  by_cases h : j = i
  · subst j; simp
  · simp [IspMinimal.sing_apply_ne h]

/-- The neutral slot, transported through the successor's actual coordinate
isometry, is perpendicular to its reference embedding. -/
theorem exists_perpendicular_slot {K' : Type} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] (d : ℕ) (hd : 2 ≤ d) (R : K' ≃ₗᵢ[ℂ] IspMinimal.Pw d K)
    (V : K →ₗᵢ[ℂ] K') (hV : ∀ x, R (V x) = IspMinimal.Vmap d K x) :
    ∃ W : K →ₗᵢ[ℂ] K', (∀ x y, ⟪V x,W y⟫_ℂ = 0) ∧
      ∀ (T : Operator K) (S : Operator K'),
        (∀ x, R (S x) = IspMinimal.lift d T (R x)) → ∀ x, S (W x) = W (T x) := by
  let i : Fin (d+1) := ⟨1,by omega⟩
  let W := R.symm.toLinearIsometry.comp (neutralSlot d i)
  have he (x : K) : R (W x) = neutralSlot d i x := R.apply_symm_apply _
  refine ⟨W,?_,?_⟩
  · intro x y
    rw [← R.inner_map_map, hV, he]
    apply neutralSlot_orthogonal
    · intro h; have := congrArg Fin.val h; simp [i] at this
    · intro h; have := congrArg Fin.val h; simp [i] at this; omega
  · intro T S hS x
    apply R.injective
    rw [hS, he, he, neutralSlot_intertwines]

end Ubiquitous.WeakClosure
