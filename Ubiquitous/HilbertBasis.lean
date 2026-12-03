import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Basic.Denumerable

/-! # A countable Hilbert basis for the ambient space -/

open TopologicalSpace Set
open scoped InnerProductSpace
noncomputable section
namespace Ubiquitous

/-- A coordinate unit vector witnesses nontriviality of complex ℓ². -/
instance complexL2Nontrivial : Nontrivial (lp (fun _ : ℕ => ℂ) 2) := by
  refine ⟨⟨lp.single 2 0 (1 : ℂ),0,?_⟩⟩
  intro h
  have hv := congrArg (fun x : lp (fun _ : ℕ => ℂ) 2 => x 0) h
  simpa using hv

/-- An infinite-dimensional separable complex Hilbert space is unitarily
equivalent to complex ℓ² on the natural numbers. -/
theorem exists_equiv_l2 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (hinf : ¬FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2) := by
  classical
  obtain ⟨w,b,_⟩ := exists_hilbertBasis ℂ H
  have hd : Pairwise (fun i j : w => Disjoint (Metric.ball (b i) (1/2)) (Metric.ball (b j) (1/2))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have h := @norm_sub_sq ℂ H _ _ _ (b i) (b j)
    rw [b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij] at h
    simp at h
    nlinarith [norm_nonneg (b i-b j)]
  have : Countable w := hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.nonempty_ball.mpr (by norm_num))
  have : Infinite w := by
    apply not_finite_iff_infinite.mp
    intro h
    let := Fintype.ofFinite w
    exact hinf (FiniteDimensional.of_finite_basis b.toOrthonormalBasis.toBasis (Set.toFinite w))
  obtain ⟨e⟩ : Nonempty (ℕ ≃ w) := inferInstance
  let c := HilbertBasis.mk (b.orthonormal.comp e e.injective)
    (by rw [e.surjective.range_comp, b.dense_span])
  exact ⟨c.repr⟩

end Ubiquitous
