import Ubiquitous.Coherent
import Ubiquitous.SpaceabilitySpan

/-! # Passing uniform finite tensor bounds to the full operator algebra -/

open Set IspMinimal
noncomputable section
namespace Ubiquitous.Spaceability

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  [∀ n, CompleteSpace (K n)]
  {V : ∀ n, K n →ₗᵢ[ℂ] K (n+1)} {J : ∀ n, K n →ₗᵢ[ℂ] H}

/-- Finite sums of the actual ampliated matrix units obey the same lower and
upper bounds as their representatives on every sufficiently late level. -/
theorem model_bounds_of_stage_actions (hJ : IsEmbed V J) (A : ℕ → Operator H)
    (M : ∀ n, ℕ → Operator (K n))
    (hact : ∀ n i, i < n → ∀ v, A i (J n v) = J n (M n i v))
    (hfin : ∀ n s (a : ℕ → ℂ), (∀ i ∈ s, i < n) →
      coefficientNorm a s ≤ ‖∑ i ∈ s, a i • M n i‖ ∧
        ‖∑ i ∈ s, a i • M n i‖ ≤ 2*coefficientNorm a s)
    (a : ℕ → ℂ) (s : Finset ℕ) :
    coefficientNorm a s ≤ ‖∑ i ∈ s, a i • A i‖ ∧
      ‖∑ i ∈ s, a i • A i‖ ≤ 2*coefficientNorm a s := by
  let b := s.sup id + 1
  let S := ∑ i ∈ s, a i • A i
  let D (n : ℕ) := ∑ i ∈ s, a i • M n i
  have hb (i : ℕ) (hi : i ∈ s) : i < b := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have he (n : ℕ) (hn : b ≤ n) (v : K n) : S (J n v) = J n (D n v) := by
    simp only [S,D,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_sum,map_smul]
    exact Finset.sum_congr rfl (fun i hi => by rw [hact n i ((hb i hi).trans_le hn)])
  constructor
  · apply (hfin b s a hb).1.trans
    apply (D b).opNorm_le_bound (norm_nonneg S)
    intro v
    rw [← (J b).norm_map (D b v),← he b le_rfl v,← (J b).norm_map v]
    exact S.le_opNorm _
  · have hpos : 0 ≤ 2*coefficientNorm a s := by unfold coefficientNorm; positivity
    have hc : ‖S-0‖ ≤ 2*coefficientNorm a s := by
      apply norm_sub_le_of_dense_tests (dense_stages (isEmbed_tail hJ b)) _ _ hpos
      intro x hx
      obtain ⟨k,v,rfl⟩ := mem_iUnion.mp hx
      have hk := Nat.le_add_right b k
      simp only [ContinuousLinearMap.zero_apply,sub_zero,he _ hk,(J _).norm_map]
      exact (D _).le_of_opNorm_le ((hfin _ _ _ (fun i hi => (hb i hi).trans_le hk)).2) v
    simpa using hc

end Ubiquitous.Spaceability
