import Ubiquitous.Hardness
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic

/-! # Constructing the reversing factor by a norm-convergent series

The correction can equivalently be written as the regularised geometric
series ∑ A Dⁿ, where D is twice the successor shift. Its product on the
right by 1 - D telescopes; no bound less than one on ‖D‖ is assumed.
-/

noncomputable section

open Function Set Filter
open scoped InnerProductSpace

namespace Ubiquitous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A convergent smoothed geometric series gives a genuine bounded
factor, without assuming the geometric series for D itself converges. -/
theorem smoothedGeometric_factor (A D : Operator H)
    (hs : Summable (fun n : ℕ => A * D ^ n)) :
    (∑' n : ℕ, A * D ^ n) * (1 - D) = A := by
  have hshift := hs.tsum_mul_right D
  simp only [mul_assoc, ← pow_succ] at hshift
  have hsum := hs.tsum_eq_zero_add
  simp only [pow_zero, mul_one] at hsum
  rw [mul_sub, mul_one, ← hshift, hsum]
  abel

/-- Operator-norm continuity of the regularised geometric series under a
single summable majorant, as required for the factor in the array reduction. -/
theorem continuous_smoothedGeometric {P : Type*} [TopologicalSpace P]
    (A : Operator H) (D : P → Operator H) (b : ℕ → ℝ)
    (hc : ∀ n : ℕ, Continuous (fun p => A * D p ^ n))
    (hb : Summable b) (hbound : ∀ n p, ‖A * D p ^ n‖ ≤ b n) :
    Continuous (fun p => ∑' n : ℕ, A * D p ^ n) :=
  continuous_tsum hc hb hbound

/-- WOT continuity of an ordered product from pointwise norm continuity
of the adjoints of the left factors and of the right factors. -/
theorem continuousWOT_reversed_product {P : Type*} [TopologicalSpace P]
    (X Z : P → Operator H)
    (hX : ∀ y, Continuous (fun p => (X p).adjoint y))
    (hZ : ∀ x, Continuous (fun p => Z p x)) :
    Continuous (fun p => ContinuousLinearMapWOT.ofCLM ((X p).comp (Z p))) := by
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro x y
  change Continuous (fun p => inner ℂ y ((X p) (Z p x)))
  simpa only [ContinuousLinearMap.adjoint_inner_left] using (hX y).inner (𝕜 := ℂ) (hZ x)

/-- A dense range forces injectivity of the adjoint, stated in a form useful
for identifying the coefficients of the regularised factor. -/
private theorem adjoint_injective_of_denseRange {X : Operator H} (h : DenseRange X) :
    Injective X.adjoint := by
  intro x y hxy
  have hi : (fun z => inner ℂ x z) = (fun z => inner ℂ y z) := by
    refine h.equalizer (by fun_prop) (by fun_prop) ?_
    funext z
    change inner ℂ x (X z) = inner ℂ y (X z)
    simp only [← X.adjoint_inner_left, hxy]
  exact ext_inner_right ℂ (fun z => congrFun hi z)

/-- For finite-row inputs, the auxiliary factor is injective without any
uniform bound on the inverses of the finite chain matrices.  It suffices
that X fixes the orthogonal complement of the marked vectors and that
their images under X† belong to the range of A†. -/
theorem factor_injective_of_coordinate_range {ι : Type*} {A X Z : Operator H}
    (e : ι → H) (hA : Injective A) (hf : Z.comp X = A) (hX : DenseRange X)
    (hcoord : ∀ i, ∃ f, A.adjoint f = X.adjoint (e i))
    (hfix : ∀ z, (∀ i, inner ℂ (e i) z = 0) → X z = z) : Injective Z := by
  have hXstar := adjoint_injective_of_denseRange hX
  have hker (z : H) (hz : Z z = 0) : z = 0 := by
    have hort (i : ι) : inner ℂ (e i) z = 0 := by
      obtain ⟨f, he⟩ := hcoord i
      have hh : X.adjoint (Z.adjoint f) = X.adjoint (e i) := by
        simpa [← hf, ContinuousLinearMap.adjoint_comp] using he
      have hg := hXstar hh
      rw [← hg, Z.adjoint_inner_left, hz, inner_zero_right]
    have haz : A z = A 0 := by
      calc A z = Z (X z) := by rw [← hf]; rfl
           _ = 0 := by rw [hfix z hort, hz]
           _ = A 0 := by simp
    exact hA haz
  intro a b hab
  exact sub_eq_zero.mp (hker (a-b) (by simp [map_sub, hab]))

end Ubiquitous
