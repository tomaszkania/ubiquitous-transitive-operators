import Ubiquitous.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A transitive seed with dense, nonclosed range

Shifting any transitive operator by a point of its complex spectrum gives the seed
needed for the hardness reduction. -/

noncomputable section

open Set
namespace Ubiquitous

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- The nonzero transitive operator furnished by the spectral shift is injective,
with dense range that is not closed. -/
theorem exists_transitive_dense_nonclosed_range [Nontrivial H]
    (hinf : ¬FiniteDimensional ℂ H) (T : Operator H) (ht : Transitive T) :
    ∃ A : Operator H, Transitive A ∧ Function.Injective A ∧ DenseRange A ∧ ¬ IsClosed (range A) := by
  obtain ⟨c,hcSpec⟩ := spectrum.nonempty T
  let A := algebraMap ℂ (Operator H) c - T
  have ha (x : H) : A x = c • x - T x := by simp [A, Algebra.algebraMap_eq_smul_one]
  have hA : Transitive A := by
    intro M hclosed hmap
    apply ht M hclosed
    intro x hx
    have h := M.sub_mem (M.smul_mem c hx) (hmap hx)
    simpa [ha] using h
  have hne : A ≠ 0 := by
    obtain ⟨x,hx⟩ := exists_ne (0 : H)
    let F := Submodule.span ℂ ({x} : Set H)
    have hxF : x ∈ F := Submodule.subset_span (by simp)
    intro hzero
    rcases hA F F.closed_of_finiteDimensional (by intro a _; simp [hzero]) with hbot | htop
    · rw [hbot] at hxF
      exact hx hxF
    · apply hinf
      exact FiniteDimensional.of_surjective F.subtype (by intro a; exact ⟨⟨a,by rw [htop]; trivial⟩,rfl⟩)
  have hker : Function.Injective A := by
    rcases hA A.toLinearMap.ker A.isClosed_ker (by intro a ha'; change A (A a) = 0; change A a = 0 at ha'; simp [ha']) with hbot | htop
    · exact LinearMap.ker_eq_bot.mp hbot
    · exfalso
      apply hne
      ext x
      exact (show x ∈ A.toLinearMap.ker by rw [htop]; trivial)
  have hmaps : MapsTo A (range A) (range A) := fun x _ => mem_range_self x
  have hcl : A.toLinearMap.range.topologicalClosure = ⊤ := by
    rcases hA A.toLinearMap.range.topologicalClosure A.toLinearMap.range.isClosed_topologicalClosure (hmaps.closure A.continuous) with hbot | htop
    · exfalso
      apply hne
      ext x
      have hx := A.toLinearMap.range.le_topologicalClosure (show A x ∈ A.toLinearMap.range from ⟨x,rfl⟩)
      simpa [hbot] using hx
    · exact htop
  have hd : DenseRange A := by
    intro x
    change x ∈ A.toLinearMap.range.topologicalClosure
    rw [hcl]
    exact Submodule.mem_top
  refine ⟨A,hA,hker,hd,?_⟩
  intro hc
  have surj : Function.Surjective A := by
    intro x
    change x ∈ range A
    rw [← hc.closure_eq]
    exact hd x
  exact (spectrum.mem_iff.mp hcSpec) (ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hker,surj⟩ : IsUnit A)

end Ubiquitous
