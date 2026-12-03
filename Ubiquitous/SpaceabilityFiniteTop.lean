import Ubiquitous.SpaceabilityEstimates

/-! # Removing the last nilpotent term from a finite prefix -/

noncomputable section

namespace Ubiquitous.Spaceability

open Polynomial
open scoped Polynomial

variable {A : Type*} [NormedRing A]

/-- At the finite block the top power can be discarded when it squares and
both cross-products to zero. -/
theorem quadratic_polynomial_ignore_top [NormedAlgebra ℂ A] (S B : A)
    (hSB : S*B=0) (hBS : B*S=0) (hB : B*B=0) (p : ℂ[X]) :
    aeval (S+B) (p*X^2) = aeval S (p*X^2) := by
  have hp (i : ℕ) : (S+B)^(i+2)=S^(i+2) := by
    induction i with
    | zero => simp [pow_two,add_mul,mul_add,hSB,hBS,hB]
    | succ i ih =>
      rw [show i+1+2=i+2+1 by omega,pow_succ,pow_succ S,ih,mul_add]
      have h := calc S^(i+2)*B = S^(i+1)*(S*B) := by rw [← mul_assoc,← pow_succ]
                     _ = 0 := by rw [hSB,mul_zero]
      rw [h,add_zero]
  let k := p.natDegree+1
  have hn : p.natDegree<k := Nat.lt_succ_self _
  rw [map_mul,map_mul,map_pow,map_pow,aeval_X,aeval_X,aeval_eq_sum_range' hn,aeval_eq_sum_range' hn,
    Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,smul_mul_assoc,← pow_add,← pow_add,hp]

end Ubiquitous.Spaceability
