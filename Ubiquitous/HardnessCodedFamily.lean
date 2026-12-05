import Ubiquitous.HardnessCorrection
import Ubiquitous.HardnessShiftProperties
import Ubiquitous.HardnessReduction

/-! # The contraction family after fixing the singular sequence

All estimates are uniform in the binary array. The rank-one series is
majorised by the geometric series of ratio 1/4 enumerated by Nat.pair. -/

noncomputable section

namespace Ubiquitous

open Function Set ContinuousLinearMap InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem pair_geometric_summable {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun i : ℕ × ℕ => r ^ (Nat.pair i.1 i.2 + 1)) := by
  have hs : Summable (fun n : ℕ => r^n) := summable_geometric_of_lt_one h0 h1
  have ht : Summable (fun n : ℕ => r^(n+1)) := by
    simpa only [pow_succ] using hs.mul_right r
  exact (Nat.pairEquiv.summable_iff (f := fun n : ℕ => r^(n+1))).mpr ht

/-- Construct the uniformly convergent correction factor. It depends
continuously on the array in operator norm, factors the seed through the
successor factor, is injective on arrays with finite rows, and the reversed
products are uniformly bounded. -/
theorem factor_family_from_predecessors {A : Operator H}
    (hi : Injective A) {e : ℕ × ℕ → H} (he : Orthonormal ℂ e)
    (har : ∀ i, e i ∈ range A.adjoint)
    (hsmall : ∀ i : ℕ × ℕ, ‖A (e i)‖ ≤ (1/8 : ℝ)^(Nat.pair i.1 i.2 + 1))
    (h : BinaryArray → ℕ × ℕ → H)
    (hinv : ∀ p i, (successorFactor he p).adjoint (h p i) = e i)
    (hc : ∀ i, Continuous (fun p => h p i))
    (hh : ∀ p i, ‖h p i - e i‖ ≤ (2:ℝ)^(Nat.pair i.1 i.2 + 1))
    (hd : ∀ p, DenseRange (successorFactor he p) ↔ p ∈ finiteRows) :
    ∃ Z : BinaryArray → Operator H, Continuous Z ∧
      (∀ p, (Z p).comp (successorFactor he p) = A) ∧
      (∀ p ∈ finiteRows, Injective (Z p)) ∧
      ∃ R : ℝ, 0 ≤ R ∧ ∀ p, ‖(successorFactor he p).comp (Z p)‖ ≤ R := by
  let b (i : ℕ × ℕ) := (1/4 : ℝ)^(Nat.pair i.1 i.2 + 1)
  have hb : Summable b := pair_geometric_summable (by norm_num) (by norm_num)
  have hm (i p) : ‖A (e i)‖ * ‖h p i - e i‖ ≤ b i := by
    apply (mul_le_mul (hsmall i) (hh p i) (norm_nonneg _) (by positivity)).trans_eq
    unfold b
    rw [← mul_pow]
    norm_num
  let Z (p : BinaryArray) := correctionOperator A e (h p)
  obtain ⟨hcont, hbound⟩ := correctionOperator_continuous_bounded A e h b hb hc hm
  have hbase : Summable (fun i => rankOne ℂ (A (e i)) (e i)) := by
    apply Summable.of_norm_bounded (pair_geometric_summable (r := 1/8) (by norm_num) (by norm_num))
    intro i
    simpa only [norm_rankOne, he.norm_eq_one, mul_one] using hsmall i
  have hfac (p) : (Z p).comp (successorFactor he p) = A := by
    apply correctionOperator_comp he (hinv p) (successorFactor_sub_mem he p) _ hbase
    apply Summable.of_norm_bounded hb
    intro i
    simpa only [norm_rankOne] using hm i p
  have hnon : 0 ≤ ∑' i, b i := tsum_nonneg fun i => by dsimp [b]; positivity
  refine ⟨Z, hcont, hfac, ?_, 3 * (‖A‖ + ∑' i, b i), ?_, ?_⟩
  · intro p hp
    exact factor_injective_of_coordinate_range e hi (hfac p) ((hd p).2 hp)
      (successorFactor_adjoint_coordinate_range he har p) (fun _ hx => successorFactor_fix_of_orthogonal he p hx)
  · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (add_nonneg (norm_nonneg A) hnon)
  · intro p
    exact ((successorFactor he p).opNorm_comp_le (Z p)).trans
      (mul_le_mul (successorFactor_norm_le he p) (hbound p) (norm_nonneg _) (by norm_num))

/-- Construct the uniformly convergent correction and the bounded continuous
reduction, using the finite predecessor inverse and the successor kernel test. -/
theorem row_reduction_from_predecessors {A : Operator H} (hA : Transitive A) (ha : A ≠ 0)
    (hi : Injective A) {e : ℕ × ℕ → H} (he : Orthonormal ℂ e)
    (har : ∀ i, e i ∈ range A.adjoint)
    (hsmall : ∀ i : ℕ × ℕ, ‖A (e i)‖ ≤ (1/8 : ℝ)^(Nat.pair i.1 i.2 + 1))
    (h : BinaryArray → ℕ × ℕ → H)
    (hinv : ∀ p i, (successorFactor he p).adjoint (h p i) = e i)
    (hc : ∀ i, Continuous (fun p => h p i))
    (hh : ∀ p i, ‖h p i - e i‖ ≤ (2:ℝ)^(Nat.pair i.1 i.2 + 1))
    (hd : ∀ p, DenseRange (successorFactor he p) ↔ p ∈ finiteRows) :
    ∃ B : BinaryArray → WOTBall H, Continuous B ∧ B ⁻¹' transitiveContractions H = finiteRows := by
  obtain ⟨Z, hZ, hfac, hinj, R, hR, hbound⟩ :=
    factor_family_from_predecessors hi he har hsmall h hinv hc hh hd
  exact factorFamily_reduction hA ha (successorFactor he) Z (continuous_successorFactor_adjoint he)
    (fun x => hZ.clm_apply continuous_const) hfac hd hinj hR hbound

end Ubiquitous
