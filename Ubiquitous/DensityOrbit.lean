import Ubiquitous.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Independent Jordan-chain segments of a transitive operator

Every nonzero vector has linearly independent iterates. We prove this by
factoring an annihilating polynomial over the complex numbers: a linear
factor with a nontrivial kernel would give an invariant line.
-/

noncomputable section
open Polynomial

namespace Ubiquitous.Density

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem eq_zero_of_eigenvector {T : Operator H} (hT : Transitive T)
    (hH : ¬ Module.Finite ℂ H) {c : ℂ} {x : H} (he : T x = c • x) : x = 0 := by
  let M := Submodule.span ℂ ({x} : Set H)
  have hi : Set.MapsTo T (M : Set H) (M : Set H) := by
    rintro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨a * c, by simp [he, mul_smul]⟩
  have hx : x ∈ M := Submodule.mem_span_singleton_self x
  rcases hT M M.closed_of_finiteDimensional hi with hb | ht
  · simpa [hb] using hx
  · exfalso
    apply hH
    apply Module.finite_def.mpr
    rw [← ht]
    exact Submodule.fg_span_singleton x

theorem orbit_linearIndependent {T : Operator H} (hT : Transitive T)
    (hH : ¬ Module.Finite ℂ H) {x : H} (hx : x ≠ 0) :
    LinearIndependent ℂ (fun k : ℕ => (T.toLinearMap ^ k) x) := by
  let f := T.toLinearMap
  have hu (c : ℂ) (y : H) (hy : aeval f (X - C c) y = 0) : y = 0 := by
    apply eq_zero_of_eigenvector hT hH (c := c)
    apply sub_eq_zero.mp
    simpa [f, Algebra.algebraMap_eq_smul_one] using hy
  have hp (s : Multiset ℂ) : ∀ y : H, aeval f ((s.map (fun c => X - C c)).prod) y = 0 →
      y = 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons c s ih =>
      intro y hy
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Module.End.mul_apply] at hy
      exact ih y (hu c _ hy)
  apply (linearIndependent_powers_iff_aeval f x).mpr
  intro p hyp
  by_contra hn
  have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  conv_lhs at hyp => rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [map_mul, Module.End.mul_apply] at hyp
  have hzero : p.leadingCoeff • aeval f ((p.roots.map (fun c => X - C c)).prod) x = 0 := by
    simpa [Algebra.algebraMap_eq_smul_one] using hyp
  exact hx (hp p.roots x ((smul_eq_zero.mp hzero).resolve_left hc))

end Ubiquitous.Density
