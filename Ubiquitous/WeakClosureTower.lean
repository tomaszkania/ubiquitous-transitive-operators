import Ubiquitous.WeakClosureMasks
import Ubiquitous.Canonical
import Ubiquitous.TensorWords

/-! # Initial and final projections of the actual ampliated word units -/

noncomputable section

open Set Filter IspMinimal
open scoped InnerProductSpace Topology ComplexConjugate

namespace Ubiquitous.WeakClosure
open Spaceability Spaceability.Words Spaceability.TensorWords

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  [∀ n, CompleteSpace (K n)] {V : ∀ n, K n →ₗᵢ[ℂ] K (n+1)} {J : ∀ n, K n →ₗᵢ[ℂ] H}

/-- The adjoint of a canonical ampliation restricts to the adjoint of each
of its finite-level diagonal lifts. -/
theorem hat_adjoint_action (L : Ampliations V) (hJ : IsEmbed V J)
    (hstar : ∀ n (D : Operator (K n)), (L.up n D).adjoint = L.up n D.adjoint)
    (b k : ℕ) (h : b ≤ k) (D : Operator (K b)) (x : K k) :
    (L.hat hJ b D).adjoint (J k x) = J k ((L.iter h D).adjoint x) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  let W (n : ℕ) := L.iter (Nat.le_add_right b n) D
  apply adjoint_agrees_on_stages (fun n => V (b+n)) (fun n => J (b+n))
    (fun n => hJ.comp (b+n)) (dense_stages (isEmbed_tail hJ b)) (L.hat hJ b D) W
    (fun n => L.hat_action hJ D (Nat.le_add_right b n))
  intro n y
  dsimp [W]
  rw [L.iter_succ (Nat.le_add_right b n)]
  exact (DFunLike.congr_fun (hstar (b+n) (L.iter (Nat.le_add_right b n) D)) (V (b+n) y)).trans
    (L.intertwine _ _ _)

theorem transported_adjoint {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (R : E ≃ₗᵢ[ℂ] F) (S : Operator E) (D : Operator F) (h : ∀ x, R (S x) = D (R x)) (z : E) :
    R (S.adjoint z) = D.adjoint (R z) := by
  apply ext_inner_right ℂ
  intro y
  obtain ⟨x,rfl⟩ := R.surjective y
  rw [R.inner_map_map, D.adjoint_inner_left, ← h, R.inner_map_map, S.adjoint_inner_left]

/-- In the completion, every later arrow is supported on the earlier
initial projection. The corresponding adjoints are supported on the final
projection. Both identities are verified on finite word charts. -/
theorem model_factors_through_support_projections
    (L : Ampliations V) (hJ : IsEmbed V J)
    (hstar : ∀ n (D : Operator (K n)), (L.up n D).adjoint = L.up n D.adjoint)
    (d : ℕ → ℕ) (R : ∀ k, K k ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Index d k))
    (S : ∀ n, Operator (K (n+1)))
    (hS : ∀ k i (h : i+1 ≤ k) (x : K k), R k (L.iter h (S i) x) =
      unit (firstWord d k) (lastWord d k) (i+1) (R k x)) :
    let A := fun i => L.hat hJ (i+1) (S i)
    (∀ n j, n ≤ j → ∀ x, A j (((A n).adjoint * A n) x) = A j x) ∧
    (∀ n j, n ≤ j → ∀ x, (A j).adjoint ((A n * (A n).adjoint) x) = (A j).adjoint x) := by
  let A := fun i => L.hat hJ (i+1) (S i)
  let D (k i : ℕ) := unit (firstWord d k) (lastWord d k) (i+1)
  have hs (k i) (h : i+1≤k) (x : K k) :
      A i (J k x) = J k ((R k).symm (D k i (R k x))) := by
    rw [show A i (J k x) = _ from L.hat_action hJ (S i) h x, ← hS k i h, (R k).symm_apply_apply]
  have hsa (k i) (h : i+1≤k) (x : K k) :
      (A i).adjoint (J k x) = J k ((R k).symm ((D k i).adjoint (R k x))) := by
    rw [show (A i).adjoint (J k x) = _ from hat_adjoint_action L hJ hstar _ k h (S i) x]
    congr 1
    apply (R k).injective
    rw [(R k).apply_symm_apply]
    exact transported_adjoint _ _ _ (hS k i h) x
  constructor
  · intro n j hj x
    have he : A j * ((A n).adjoint * A n) = A j := by
      apply Ampliations.eq_of_agree_on_tail hJ (j+1)
      intro k hk z
      have hn : n+1 ≤ k := by omega
      change A j ((A n).adjoint (A n (J k z))) = A j (J k z)
      rw [hs k n hn, hsa k n hn, hs k j hk, hs k j hk]
      simp only [LinearIsometryEquiv.apply_symm_apply]
      congr 2
      change D k j (((D k n).adjoint * D k n) (R k z)) = _
      rw [(unit_support_projections _ _ _).1]
      apply unit_factors_prefix
      omega
    exact DFunLike.congr_fun he x
  · intro n j hj x
    have he : (A j).adjoint * (A n * (A n).adjoint) = (A j).adjoint := by
      apply Ampliations.eq_of_agree_on_tail hJ (j+1)
      intro k hk z
      have hn : n+1 ≤ k := by omega
      change (A j).adjoint (A n ((A n).adjoint (J k z))) = (A j).adjoint (J k z)
      rw [hsa k n hn, hs k n hn, hsa k j hk, hsa k j hk]
      simp only [LinearIsometryEquiv.apply_symm_apply]
      congr 2
      change (D k j).adjoint ((D k n * (D k n).adjoint) (R k z)) = _
      rw [(unit_support_projections _ _ _).2]
      apply adjoint_unit_factors_prefix
      omega
    exact DFunLike.congr_fun he x

/-- All finite coefficient functionals for the genuine canonical model have
weakly null representing pairs. A second neutral slot, placed at a later
level, gives the perpendicular copies used for weak convergence. -/
theorem canonical_model_coordinate_pairs
    (L : Ampliations V) (hJ : IsEmbed V J)
    (hstar : ∀ n (D : Operator (K n)), (L.up n D).adjoint = L.up n D.adjoint)
    (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ d n)
    (R : ∀ k, K k ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Index d k))
    (S : ∀ n, Operator (K (n+1)))
    (hS : ∀ k i (h : i+1 ≤ k) (x : K k), R k (L.iter h (S i) x) =
      unit (firstWord d k) (lastWord d k) (i+1) (R k x))
    (W : ∀ k, K k →ₗᵢ[ℂ] K (k+1)) (hW : ∀ n x y, ⟪V n x,W n y⟫_ℂ = 0)
    (hup : ∀ n (T : Operator (K n)) x, L.up n T (W n x) = W n (T x)) :
    let A := fun i => L.hat hJ (i+1) (S i)
    ∀ (c : Coefficients) (n : ℕ), ∃ x y : ℕ → H,
      (∀ k, ‖x k‖ = 1 ∧ ‖y k‖ ≤ ‖c‖) ∧
      (∀ k i, ⟪y k,A i (x k)⟫_ℂ = if i ≤ n then conj (c i) else 0) ∧
      (∀ z, Tendsto (fun k => ⟪z,x k⟫_ℂ) atTop (𝓝 0)) ∧
      (∀ z, Tendsto (fun k => ⟪z,y k⟫_ℂ) atTop (𝓝 0)) := by
  let A := fun i => L.hat hJ (i+1) (S i)
  intro A' c n
  let b := n+2
  let p := firstWord d b
  let q := lastWord d b
  let w : Index d b := fun j => if j.val = n+1 then ⟨1,by have := hd j.val; omega⟩ else 0
  let Z (m : ℕ) := (perpendicularCopy V W J b m).comp (R b).symm.toLinearIsometry
  have hN : n+1 < b := by dsimp [b]; omega
  have hp : hasPrefix w p (n+1) := by
    intro j hj
    simp [w, p, firstWord, Nat.ne_of_lt hj]
  have hn : w ⟨n+1,hN⟩ ≠ p ⟨n+1,hN⟩ := by simp [w,p,firstWord,Fin.ext_iff]
  have hsep (j : Fin b) : p j ≠ q j := by
    intro hh
    have he := congrArg Fin.val hh
    have := hd j.val
    simp [p, q, firstWord,lastWord] at he
    omega
  have hf (m i : ℕ) (hi : i+1 ≤ b) (z : EuclideanSpace ℂ (Index d b)) :
      A i (Z m z) = Z m (unit p q (i+1) z) := by
    let T (l : ℕ) : Operator (K (b+l)) := L.iter (le_trans hi (Nat.le_add_right b l)) (S i)
    have e := perpendicularCopy_intertwines V W J b T (A i)
      (fun k => L.hat_action hJ _ (le_trans hi (Nat.le_add_right b k)))
      (fun k z => by dsimp [T]; rw [L.iter_succ (le_trans hi (Nat.le_add_right b k)), L.intertwine])
      (fun k z => by dsimp [T]; rw [L.iter_succ (le_trans hi (Nat.le_add_right b k)), hup]) m ((R b).symm z)
    have hz : T 0 ((R b).symm z) = (R b).symm (unit p q (i+1) z) := by
      apply (R b).injective
      rw [(R b).apply_symm_apply, hS b i hi, (R b).apply_symm_apply]
    exact e.trans (congrArg (perpendicularCopy V W J b m) hz)
  apply neutral_word_successor_pairs p q w n hN hsep hp hn c Z
    (fun i j hij u v => perpendicularCopy_pairwise_orthogonal V W J hJ.comp hW b i j hij _ _) A
  intro m j
  by_cases hj : j ≤ n
  · exact hf m j (by dsimp [b]; omega) _
  · have hzero : unit p q (n+1+1) (EuclideanSpace.single w 1) = 0 := by
      rw [unit_single_neutral p q w ⟨n+1,hN⟩ hp hn]
      simp
    have hz : A (n+1) (Z m (EuclideanSpace.single w 1)) = 0 := by
      rw [hf m (n+1) (by dsimp [b]; omega), hzero, map_zero]
    have hlong : n+1 < j+1 := by omega
    rw [unit_single_neutral p q w ⟨n+1,hN⟩ hp hn, if_neg (Nat.not_le.mpr hlong), map_zero]
    have he := (model_factors_through_support_projections L hJ hstar d R S hS).1
      (n+1) j (by omega) (Z m (EuclideanSpace.single w 1))
    change A j ((A (n+1)).adjoint (A (n+1) (Z m (EuclideanSpace.single w 1)))) = _ at he
    simpa [hz] using he.symm

/-- On a slot corner, the adjoint moves the final coordinate back to the
first coordinate and applies the preceding adjoint. -/
theorem slotCorner_adjoint_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (d : ℕ) (T : Operator E) (v : Pw d E) :
    (slotCorner d T).adjoint v = sing 0 (T.adjoint (v (Fin.last d))) := by
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right, inner_sing, T.adjoint_inner_right]
  rw [slotCorner_apply]
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (inner_sing v (Fin.last d) (T (z 0)))

/-- The support of each normalised top power loses a factor 1/√2 at every
successor step, for both endpoint projections. -/
theorem slot_support_norms {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (d : ℕ) (hd : 1 ≤ d) (T : Operator E) (x : E) :
    ‖(slotCorner d T).adjoint (slotCorner d T (Vmap d E x))‖ = ‖isq2‖ * ‖T.adjoint (T x)‖ ∧
    ‖slotCorner d T ((slotCorner d T).adjoint (Vmap d E x))‖ = ‖isq2‖ * ‖T (T.adjoint x)‖ := by
  constructor
  · rw [slotCorner_adjoint_apply,slotCorner_apply,sing_apply_self,Vmap_apply_zero hd,
      norm_sing,map_smul,map_smul,norm_smul]
  · rw [slotCorner_adjoint_apply,slotCorner_apply,sing_apply_self,Vmap_apply_last hd,
      norm_sing,map_smul,map_smul,norm_smul]

/-- The global support projections vanish strongly. The successor ratio is
verified by `slot_support_norms` after applying the step's coordinate chart. -/
theorem canonical_supports_tendsto_zero
    (L : Ampliations V) (hJ : IsEmbed V J)
    (hstar : ∀ n (D : Operator (K n)), (L.up n D).adjoint = L.up n D.adjoint)
    (S : ∀ n, Operator (K (n+1))) (hn : ∀ n, ‖S n‖ ≤ 1)
    (hstep : ∀ n (x : K (n+1)),
      ‖(S (n+1)).adjoint (S (n+1) (V (n+1) x))‖ = ‖isq2‖*‖(S n).adjoint (S n x)‖ ∧
      ‖S (n+1) ((S (n+1)).adjoint (V (n+1) x))‖ = ‖isq2‖*‖S n ((S n).adjoint x)‖) :
    let A := fun i => L.hat hJ (i+1) (S i)
    (∀ x, Tendsto (fun n => (A n).adjoint (A n x)) atTop (𝓝 0)) ∧
    (∀ x, Tendsto (fun n => A n ((A n).adjoint x)) atTop (𝓝 0)) := by
  let A := fun i => L.hat hJ (i+1) (S i)
  have hd : IsEmbed (K := fun n => K (n+1)) (fun n => V (n+1)) (fun n => J (n+1)) := {
    comp := fun n => hJ.comp (n+1)
    dense := by
      intro x ε hε
      obtain ⟨N,hN⟩ := hJ.dense x ε hε
      exact ⟨N,fun n hn' => hN (n+1) (by omega)⟩ }
  have hA (n) : ‖A n‖ ≤ 1 := (L.norm_hat hJ _ _).le.trans (hn n)
  have hprod (n) : ‖A n‖ * ‖A n‖ ≤ 1 := by
    simpa using mul_le_mul (hA n) (hA n) (norm_nonneg (A n)) zero_le_one
  have hn1 (n) : ‖(A n).adjoint * A n‖ ≤ 1 := by
    apply (norm_mul_le _ _).trans
    simpa only [LinearIsometryEquiv.norm_map] using hprod n
  have hn2 (n) : ‖A n * (A n).adjoint‖ ≤ 1 := by
    apply (norm_mul_le _ _).trans
    simpa only [LinearIsometryEquiv.norm_map] using hprod n
  have act (n) (z : K (n+1)) : A n (J (n+1) z) = J (n+1) (S n z) := by
    simpa only [L.iter_same] using L.hat_action hJ (S n) (le_refl _) z
  have act' (n) (z : K (n+1)) : (A n).adjoint (J (n+1) z) = J (n+1) ((S n).adjoint z) := by
    simpa only [L.iter_same] using hat_adjoint_action L hJ hstar _ _ (le_refl _) (S n) z
  constructor
  · apply tendsto_zero_of_stage_contractions (fun n => V (n+1)) (fun n => J (n+1))
      hd.comp (dense_stages hd) (fun n => (A n).adjoint*A n) hn1
      (fun n => (S n).adjoint*S n) _ ‖isq2‖ (norm_nonneg _) norm_reference_coefficient_lt_one
      (fun n x => (hstep n x).1)
    intro n x
    change (A n).adjoint (A n (J (n+1) x)) = _
    rw [act,act']; rfl
  · apply tendsto_zero_of_stage_contractions (fun n => V (n+1)) (fun n => J (n+1))
      hd.comp (dense_stages hd) (fun n => A n*(A n).adjoint) hn2
      (fun n => S n*(S n).adjoint) _ ‖isq2‖ (norm_nonneg _) norm_reference_coefficient_lt_one
      (fun n x => (hstep n x).2)
    intro n x
    change A n ((A n).adjoint (J (n+1) x)) = _
    rw [act',act]; rfl

end Ubiquitous.WeakClosure
