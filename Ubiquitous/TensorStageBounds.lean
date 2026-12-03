import Ubiquitous.TensorWords
import Ubiquitous.ModelBounds
import Ubiquitous.Canonical

/-! # Bounds for coherent ampliations of endpoint matrix units -/

open IspMinimal
noncomputable section
namespace Ubiquitous.Spaceability.TensorWords

variable {n : ℕ} {σ : Fin n → Type} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]

/-- The scalar initial level is omitted when indexing the normalised top powers. -/
theorem word_model_bound_succ (u v : Words.Word σ) (hsep : ∀ j, u j ≠ v j) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < n) (a : ℕ → ℂ) :
    coefficientNorm a s ≤ ‖∑ i ∈ s, a i • Words.unit u v (i+1)‖ ∧
      ‖∑ i ∈ s, a i • Words.unit u v (i+1)‖ ≤ 2*coefficientNorm a s := by
  let t := s.map ⟨Nat.succ, Nat.succ_injective⟩
  let b := fun i : ℕ => a (i-1)
  have ht : ∀ i ∈ t, i ≤ n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact hs j hj
  have hnorm : coefficientNorm b t = coefficientNorm a s := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change coefficientNorm b t ^ 2 = coefficientNorm a s ^ 2
    rw [coefficientNorm_sq, coefficientNorm_sq]
    simp [t, b, Finset.sum_map]
  have hh := Words.word_model_bound u v hsep t ht b
  rw [hnorm] at hh
  simpa [t, b, Finset.sum_map] using hh

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
    [∀ n, CompleteSpace (E n)] {V : ∀ n, E n →ₗᵢ[ℂ] E (n+1)}
    (d : ℕ → ℕ) (base : E 0 ≃ₗᵢ[ℂ] ℂ) (repr : ∀ n, E (n+1) ≃ₗᵢ[ℂ] Pw (d n) (E n))
    (D : Ampliations V) (A : ∀ n, Operator (E n))

/-- A coherent amplification of a full endpoint corner acts as an earlier
prefix unit in every subsequent tensor chart. -/
theorem iter_corner_word (h0 : A 0 = 1)
    (hs : ∀ n x, repr n (A (n+1) x) = slotCorner (d n) (A n) (repr n x))
    (hup : ∀ n B x, repr n (D.up n B x) = lift (d n) B (repr n x))
    {b n : ℕ} (h : b ≤ n) (x : E n) :
    stageChart E d base repr n (D.iter h (A b) x) =
      Words.unit (firstWord d n) (lastWord d n) b (stageChart E d base repr n x) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [D.iter_same]
    exact stageChart_full_unit E d base repr A h0 hs b x
  | succ n h ih =>
    rw [D.iter_succ h]
    change append _ (repr n (D.up n (D.iter h (A b)) x)) = _
    rw [hup]
    exact append_lift_unit h _ _ ih _

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : ∀ n, E n →ₗᵢ[ℂ] H} (hJ : IsEmbed V J)

include base in
/-- Control of the actual operator norm on the completed tower by the
finite word-space bounds. The `i`th operator is born at level `i+1`. -/
theorem model_bounds_of_corner_coordinates (hd : ∀ n, 1 ≤ d n) (h0 : A 0 = 1)
    (hs : ∀ n x, repr n (A (n+1) x) = slotCorner (d n) (A n) (repr n x))
    (hup : ∀ n B x, repr n (D.up n B x) = lift (d n) B (repr n x)) (a : ℕ → ℂ) (s : Finset ℕ) :
    coefficientNorm a s ≤ ‖∑ i ∈ s, a i • D.hat hJ (i+1) (A (i+1))‖ ∧
      ‖∑ i ∈ s, a i • D.hat hJ (i+1) (A (i+1))‖ ≤ 2*coefficientNorm a s := by
  let M (n i : ℕ) : Operator (E n) := if h : i < n then D.iter h (A (i+1)) else 0
  refine model_bounds_of_stage_actions hJ _ M ?_ ?_ a s
  · intro n i hi x
    simpa [M, hi] using D.hat_action hJ (A (i+1)) hi x
  · intro n t c ht
    let chart := stageChart E d base repr n
    let U := fun i => Words.unit (firstWord d n) (lastWord d n) (i+1)
    have sep (j : Fin n) : firstWord d n j ≠ lastWord d n j := zero_ne_last (hd j.val)
    let B := ∑ i ∈ t, c i • M n i
    let C := ∑ i ∈ t, c i • U i
    have hsum (x : E n) : chart (B x) = C (chart x) := by
      simp only [B, C, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (fun y => c i • y) (by
        simp only [M, dif_pos (ht i hi)]
        exact iter_corner_word d base repr D A h0 hs hup (ht i hi) x)
    have hnorm : ‖B‖ = ‖C‖ := by
      apply le_antisymm
      · apply B.opNorm_le_bound (norm_nonneg C)
        intro x
        rw [← chart.norm_map (B x), hsum, ← chart.norm_map x]
        exact C.le_opNorm _
      · apply C.opNorm_le_bound (norm_nonneg B)
        intro y
        obtain ⟨x,rfl⟩ := chart.surjective y
        rw [← hsum, chart.norm_map, chart.norm_map]
        exact B.le_opNorm _
    change coefficientNorm c t ≤ ‖B‖ ∧ ‖B‖ ≤ 2*coefficientNorm c t
    rw [hnorm]
    exact word_model_bound_succ _ _ sep t ht c

end Ubiquitous.Spaceability.TensorWords
