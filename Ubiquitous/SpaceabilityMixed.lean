import Ubiquitous.SpaceabilityEstimates
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Summing the mixed products in the polynomial tail estimate -/

noncomputable section

namespace Ubiquitous.Spaceability

open Filter Polynomial
open scoped Topology Polynomial

variable {A : Type*} [NormedRing A]

private theorem column_bound (v : ℕ → A) (κ : ℕ → ℝ)
    (h : ∀ i j, ‖v i*v j‖ ≤ κ (max i j)) (b k j : ℕ) (hle : b+k ≤ j) :
    ‖(∑ i ∈ Finset.range k, v (b+i))*v j‖ ≤ k*κ j ∧
    ‖v j*(∑ i ∈ Finset.range k, v (b+i))‖ ≤ k*κ j := by
  rw [Finset.sum_mul,Finset.mul_sum]
  constructor
  · apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ Finset.range k, κ j := Finset.sum_le_sum fun i hi => by
        simpa [max_eq_right (show b+i ≤ j by have := Finset.mem_range.mp hi; omega)] using h (b+i) j
      _ = _ := by simp
  · apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ Finset.range k, κ j := Finset.sum_le_sum fun i hi => by
        simpa [max_eq_left (show b+i ≤ j by have := Finset.mem_range.mp hi; omega)] using h j (b+i)
      _ = _ := by simp

/-- Finite prefix and tail products are bounded by the same weighted
column sum. This estimate does not need the terms to commute. -/
theorem finite_mixed_tail_bound (v : ℕ → A) (κ : ℕ → ℝ) (hκ : ∀ j,0 ≤ κ j)
    (h : ∀ i j, ‖v i*v j‖ ≤ κ (max i j)) (n k : ℕ) :
    let S := ∑ i ∈ Finset.range n, v i
    let H := ∑ i ∈ Finset.range k, v (n+i)
    let D := ∑ i ∈ Finset.range k, (2*(n+i:ℕ)+1:ℝ)*κ (n+i)
    ‖H*(S+H)‖ ≤ D ∧ ‖S*H‖ ≤ D := by
  dsimp only
  let S := ∑ i ∈ Finset.range n, v i
  induction k with
  | zero => simp
  | succ k ih =>
    let j := n+k
    let H := ∑ i ∈ Finset.range k, v (n+i)
    let D := ∑ i ∈ Finset.range k, (2*(n+i:ℕ)+1:ℝ)*κ (n+i)
    change ‖(∑ i ∈ Finset.range (k+1), v (n+i))*(S+∑ i ∈ Finset.range (k+1), v (n+i))‖ ≤ _ ∧
      ‖S*(∑ i ∈ Finset.range (k+1), v (n+i))‖ ≤ _
    simp only [Finset.sum_range_succ]
    change ‖(H+v j)*(S+(H+v j))‖ ≤ D+(2*(j:ℝ)+1)*κ j ∧
      ‖S*(H+v j)‖ ≤ D+(2*(j:ℝ)+1)*κ j
    change ‖H*(S+H)‖ ≤ D ∧ ‖S*H‖ ≤ D at ih
    have hS : ‖S*v j‖ ≤ n*κ j ∧ ‖v j*S‖ ≤ n*κ j := by
      simpa [S] using column_bound v κ h 0 n j (by dsimp [j]; omega)
    have hH := column_bound v κ h n k j le_rfl
    change ‖H*v j‖ ≤ k*κ j ∧ ‖v j*H‖ ≤ k*κ j at hH
    have hj : ‖v j*v j‖ ≤ κ j := by simpa using h j j
    have hstep : (H+v j)*(S+(H+v j)) = H*(S+H) + H*v j + v j*S + v j*H + v j*v j := by
      noncomm_ring
    constructor
    · rw [hstep]
      apply (norm_add_le _ _).trans
      have hB : ‖H*(S+H)+H*v j+v j*S+v j*H‖ ≤ ((D+k*κ j)+n*κ j)+k*κ j := by
        apply (norm_add_le _ _).trans
        refine add_le_add ?_ hH.2
        apply (norm_add_le _ _).trans
        refine add_le_add ?_ hS.2
        exact (norm_add_le _ _).trans (add_le_add ih.1 hH.1)
      apply (add_le_add hB hj).trans
      have hnz : 0 ≤ (n:ℝ)*κ (n+k) := mul_nonneg (Nat.cast_nonneg _) (hκ _)
      dsimp [j]
      push_cast
      nlinarith only [hnz]
    · rw [mul_add]
      apply (norm_add_le _ _).trans
      apply (add_le_add ih.2 hS.1).trans
      refine add_le_add le_rfl ?_
      apply mul_le_mul_of_nonneg_right _ (hκ j)
      dsimp [j]; push_cast; linarith [Nat.cast_nonneg k (α:=ℝ), Nat.cast_nonneg n (α:=ℝ)]

/-- Passing the same finite mixed-product estimates to the norm-convergent
full series supplies exactly the two inputs of the second-order power bound. -/
theorem infinite_mixed_tail_bound (v : ℕ → A) (κ : ℕ → ℝ) (hκ : ∀ j,0 ≤ κ j)
    (h : ∀ i j, ‖v i*v j‖ ≤ κ (max i j)) {U : A} (hU : HasSum v U) (n : ℕ) (D : ℝ)
    (hD : ∀ k, (∑ i ∈ Finset.range k, (2*(n+i:ℕ)+1:ℝ)*κ (n+i)) ≤ D) :
    let S := ∑ i ∈ Finset.range n, v i
    ‖(U-S)*U‖ ≤ D ∧ ‖S*(U-S)‖ ≤ D := by
  let S := ∑ i ∈ Finset.range n, v i
  let H := fun k => ∑ i ∈ Finset.range k, v (n+i)
  have ht : Tendsto H atTop (𝓝 (U-S)) := by
    have he := ((hasSum_nat_add_iff' n).mpr hU).tendsto_sum_nat
    simpa [H,S,Nat.add_comm] using he
  have ht' : Tendsto (fun k => S+H k) atTop (𝓝 U) := by simpa using ht.const_add S
  constructor
  · exact le_of_tendsto' (ht.mul ht').norm fun k => (finite_mixed_tail_bound v κ hκ h n k).1.trans (hD k)
  · exact le_of_tendsto' (ht.const_mul S).norm fun k => (finite_mixed_tail_bound v κ hκ h n k).2.trans (hD k)

/-- A polynomial divisible by the square of the variable obeys the weighted
second-order bound simultaneously on all degrees. -/
theorem quadratic_polynomial_tail_bound [NormOneClass A] [NormedAlgebra ℂ A]
    (U S : A) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hU : ‖U‖ ≤ C) (hS : ‖S‖ ≤ C)
    (hleft : ‖(U-S)*U‖ ≤ D) (hright : ‖S*(U-S)‖ ≤ D) (p : ℂ[X]) (k : ℕ) (hk : p.natDegree<k) :
    ‖aeval U (p*X^2) - aeval S (p*X^2)‖ ≤ 
      (∑ i ∈ Finset.range k, ‖p.coeff i‖*((i:ℝ)+2)*C^i)*D := by
  rw [map_mul,map_mul,map_pow,map_pow,aeval_X,aeval_X,aeval_eq_sum_range' hk,aeval_eq_sum_range' hk,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [smul_mul_assoc,smul_mul_assoc,← pow_add,← pow_add,← smul_sub,norm_smul]
  calc
    _ ≤ ‖p.coeff i‖*(((i:ℝ)+2)*C^i*D) :=
      mul_le_mul_of_nonneg_left (mixed_power_estimate U S hC hD hU hS hleft hright i) (norm_nonneg _)
    _ = _ := by ring

end Ubiquitous.Spaceability
