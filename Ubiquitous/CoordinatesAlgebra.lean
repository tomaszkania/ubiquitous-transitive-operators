import Ubiquitous.CoordinatesLift
import Ubiquitous.AmpliationAlgebra

/-! # Polynomial evaluation in the canonical ampliations -/

open IspMinimal
noncomputable section
namespace Ubiquitous
namespace StepCoordinates
variable {n : ℕ} {a b : Level} {l : Link n a b} (c : StepCoordinates n a b l)

/-- Block-diagonal repetition as an algebra homomorphism in the chosen coordinates. -/
def diagonalHom : Operator a.K →ₐ[ℂ] Operator b.K where
  toFun := c.diagonal
  map_zero' := c.diagonal_zero
  map_one' := by
    ext x
    change c.repr.symm (lift c.d 1 (c.repr x)) = x
    rw [lift_one]; simp
  map_add' A B := by
    ext x
    change c.repr.symm (lift c.d (A+B) (c.repr x)) = _ + _
    change c.repr.symm (lift c.d A (c.repr x) + lift c.d B (c.repr x)) = _
    exact map_add c.repr.symm _ _
  map_mul' A B := by
    ext x
    change c.repr.symm (lift c.d (A*B) (c.repr x)) =
      c.repr.symm (lift c.d A (c.repr (c.repr.symm (lift c.d B (c.repr x)))))
    rw [lift_mul,c.repr.apply_symm_apply]
    rfl
  commutes' z := by
    ext x
    change c.repr.symm (lift c.d (algebraMap ℂ _ z) (c.repr x)) = _
    have h : lift c.d (algebraMap ℂ (Operator a.K) z) (c.repr x) = z • c.repr x := by
      ext j
      rfl
    rw [h,map_smul,c.repr.symm_apply_apply]
    rfl

end StepCoordinates

variable (cap : ℕ → Level → ℝ) (hc : ∀ n a, 0 < cap n a)
  (m : ℕ → Level → ℕ) (hm : ∀ n a, 0 < m n a)

def chosenAlgebraMaps : Ampliations.AlgebraMaps (chosenAmpliations cap hc m hm) where
  hom n := (chosenCoordinates cap hc m hm n).diagonalHom
  agrees _ _ := rfl

end Ubiquitous
