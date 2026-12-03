import Ubiquitous.HardnessCodedFamily
import Ubiquitous.HardnessDiagonal
import Ubiquitous.Predecessor
import Ubiquitous.SuccessorKernel
import Ubiquitous.SingularSequence
import Ubiquitous.SingularShift

/-! # The descriptive lower bound for transitive operators

Starting with a single transitive operator, the spectral shift supplies a
singular sequence. Coding the successive marks of a binary array along this
sequence and reversing the two factors gives the required contraction. -/

noncomputable section

namespace Ubiquitous

open Function Set TopologicalSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- The concrete reduction from P₃ to transitive contractions. -/
theorem transitiveContractions_row_reduction (hinf : ¬FiniteDimensional ℂ H)
    (T : Operator H) (ht : Transitive T) :
    ∃ B : BinaryArray → WOTBall H, Continuous B ∧ B ⁻¹' transitiveContractions H = finiteRows := by
  obtain ⟨A, hA, hi, _, hn⟩ := exists_transitive_dense_nonclosed_range hinf T ht
  obtain ⟨v, hv, har, hsmall⟩ := exists_small_image_orthonormal_in_adjoint_range A hi hn
  let e := v ∘ Nat.pairEquiv
  have he : Orthonormal ℂ e := hv.comp Nat.pairEquiv Nat.pairEquiv.injective
  have ha : A ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx (hi (by simp))
  exact row_reduction_from_predecessors hA ha hi he (fun i => har (Nat.pairEquiv i))
    (fun i => hsmall (Nat.pairEquiv i)) (predecessorVector he)
    (predecessorVector_inverse he) (continuous_predecessorVector he)
    (norm_sub_predecessorVector_le he) (denseRange_successorFactor_iff he)

/-- Third multiplicative-class hardness and failure of third additive-class
membership, conditional only on the existence of a transitive seed. -/
theorem transitiveContractions_descriptive_lower_bound (hinf : ¬FiniteDimensional ℂ H)
    (T : Operator H) (ht : Transitive T) :
    (¬ IsSigma03 (transitiveContractions H)) ∧
      ∀ {P : Type*} [TopologicalSpace P] [SecondCountableTopology P],
        IsTopologicalBasis {s : Set P | IsClopen s} →
        ∀ {s : Set P}, IsPi03 s →
          ∃ g : P → WOTBall H, Continuous g ∧ g ⁻¹' transitiveContractions H = s := by
  obtain ⟨B, hc, hr⟩ := transitiveContractions_row_reduction hinf T ht
  refine ⟨not_isSigma03_of_finiteRows_reduction hc hr, ?_⟩
  intro P _ _ hb s hs
  exact pi03Hard_of_row_reduction B hc hr hb hs

end Ubiquitous
