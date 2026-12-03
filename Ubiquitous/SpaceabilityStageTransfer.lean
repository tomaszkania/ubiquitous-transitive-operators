import Ubiquitous.SpaceabilityPrefix

/-! # The finite interpolant in the amplified limiting space -/

noncomputable section
open Finset Polynomial
open scoped BigOperators Topology Polynomial NNReal
namespace Ubiquitous.Spaceability

private theorem aeval_monomial_prefix {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    (m : ℕ → ℕ) (w : ℕ → ℂ) (n : ℕ) (S : A) :
    aeval S (∑ i : Fin n, monomial (m i) (w i)) = powerPrefix w m n S := by
  simp [powerPrefix, map_sum, aeval_monomial, Algebra.smul_def, Finset.sum_range]

/-- A contractive unital amplification carries the old finite interpolation
to the actual prefix; the new top monomial disappears by finite nilpotence. -/
theorem transfer_amplified_finite_prefix {A B : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] (Φ : A →ₐ[ℂ] B) (hΦ : ∀ z, ‖Φ z‖ ≤ ‖z‖)
    (m : ℕ → ℕ) (w : ℕ → ℂ) (N D : ℕ) (T : B) (S Y : A) (hT : ‖T‖ ≤ 1) (hS : ‖S‖ ≤ 1)
    (hnil : S^D=0) (hm : ∀ i ≤ N, D ≤ m i+m N) (q : ℂ[X]) (hq : X^2 ∣ q)
    {Γ δ : ℝ} (hΓ : 1 ≤ Γ) (hδ : δ ≤ 1) (hcost : firstOrderCost q 4 ≤ Γ)
    (hP : ‖powerPrefix w m (N+1) T‖ ≤ 3) (htrack : Γ * prefixSlope w m (N+1) * ‖T-Φ S‖ ≤ δ)
    (hfinite : ‖aeval (aeval S (∑ i : Fin N, monomial (m i) (w i))) q - Y‖ ≤ δ) :
    secondOrderCost q 3 ≤ Γ ∧ ‖aeval (powerPrefix w m (N+1) T) q-Φ Y‖ ≤ 2*δ := by
  have hnil' : (Φ S)^D=0 := by rw [← map_pow,hnil,map_zero]
  apply transfer_finite_prefix w m N D T (Φ S) (Φ Y) hT ((hΦ _).trans hS) hnil' hm q hq hΓ hδ hcost hP htrack
  rw [← aeval_monomial_prefix, aeval_algHom_apply Φ S,aeval_algHom_apply Φ _ q,← map_sub]
  exact (hΦ _).trans hfinite

end Ubiquitous.Spaceability
