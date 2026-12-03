import Ubiquitous.HardnessFactors
import Ubiquitous.HardnessShift
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The norm-convergent rank-one correction

The operator formed from the uncorrected coordinate functionals agrees
with the seed on the closed span of the orthonormal family. This observation
allows the factorisation identity to be proved directly by summing the
rank-one identities, without rearranging an iterated series. -/

noncomputable section

namespace Ubiquitous

open Function Set ContinuousLinearMap InnerProductSpace

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def correctionOperator (A : Operator H) (e h : I → H) : Operator H :=
  A + ∑' i, rankOne ℂ (A (e i)) (h i - e i)

set_option maxHeartbeats 800000 in
/-- The factorisation through X, proved whenever the indicated norm series
converge and the finite predecessor inverse identities are available. -/
theorem correctionOperator_comp {A X : Operator H} {e h : I → H}
    (he : Orthonormal ℂ e) (hinv : ∀ i, X.adjoint (h i) = e i)
    (hrange : ∀ x, X x - x ∈ (Submodule.span ℂ (range e)).topologicalClosure)
    (hs : Summable (fun i => rankOne ℂ (A (e i)) (h i - e i)))
    (hbase : Summable (fun i => rankOne ℂ (A (e i)) (e i))) :
    (correctionOperator A e h).comp X = A := by
  classical
  let C : Operator H := ∑' i, rankOne ℂ (A (e i)) (e i)
  have heval (x : H) : C x = ∑' i, inner ℂ (e i) x • A (e i) := by
    simpa only [C, ContinuousLinearMap.apply_apply, rankOne_apply] using (ContinuousLinearMap.apply ℂ H x).map_tsum hbase
  have hC (i : I) : C (e i) = A (e i) := by
    rw [heval, tsum_eq_single i]
    · simp [he.norm_eq_one]
    · intro j hj
      simp [he.inner_eq_zero hj]
  have hker : Submodule.span ℂ (range e) ≤ (C-A).ker := by
    apply Submodule.span_le.2
    rintro _ ⟨i,rfl⟩
    change C (e i) - A (e i) = 0
    rw [hC, sub_self]
  have hcl := (Submodule.span ℂ (range e)).topologicalClosure_minimal hker (C-A).isClosed_ker
  ext x
  have hc : C (X x) - C x = A (X x) - A x := by
    have hh := hcl (hrange x)
    change C (X x - x) - A (X x - x) = 0 at hh
    simpa only [map_sub] using sub_eq_zero.mp hh
  have hs₁ (y : H) : Summable (fun i => inner ℂ (e i) y • A (e i)) := by
    simpa only [ContinuousLinearMap.apply_apply, rankOne_apply] using (ContinuousLinearMap.apply ℂ H y).summable hbase
  have hi (i : I) : inner ℂ (h i - e i) (X x) = inner ℂ (e i) x - inner ℂ (e i) (X x) := by
    rw [inner_sub_left, ← X.adjoint_inner_left x (h i), hinv]
  change A (X x) + (∑' i, rankOne ℂ (A (e i)) (h i - e i)) (X x) = A x
  have hev := (ContinuousLinearMap.apply ℂ H (X x)).map_tsum hs
  simp only [ContinuousLinearMap.apply_apply, rankOne_apply, hi, sub_smul] at hev
  rw [hev, (hs₁ x).tsum_sub (hs₁ (X x)), ← heval x, ← heval (X x)]
  calc _ = A (X x) - (C (X x) - C x) := by abel
       _ = A x := by rw [hc]; abel

/-- Norm continuity and a uniform norm bound from one summable majorant. -/
theorem correctionOperator_continuous_bounded {P : Type*} [TopologicalSpace P]
    (A : Operator H) (e : I → H) (h : P → I → H) (b : I → ℝ) (hb : Summable b)
    (hc : ∀ i, Continuous (fun p => h p i))
    (hm : ∀ i p, ‖A (e i)‖ * ‖h p i - e i‖ ≤ b i) :
    Continuous (fun p => correctionOperator A e (h p)) ∧
      ∀ p, ‖correctionOperator A e (h p)‖ ≤ ‖A‖ + ∑' i, b i := by
  let F (i : I) (p : P) := rankOne ℂ (A (e i)) (h p i - e i)
  have hF (i p) : ‖F i p‖ ≤ b i := by simpa only [F, norm_rankOne] using hm i p
  have hcont (i) : Continuous (F i) := (rankOne ℂ (A (e i))).continuous.comp ((hc i).sub continuous_const)
  constructor
  · exact continuous_const.add (continuous_tsum hcont hb hF)
  · intro p
    have habs : Summable (fun i => ‖F i p‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hF i p) hb
    apply (norm_add_le _ _).trans
    exact add_le_add_right ((norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum (fun i => hF i p) hb)) _

end Ubiquitous
