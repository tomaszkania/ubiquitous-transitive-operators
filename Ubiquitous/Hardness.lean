import Ubiquitous.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Reversing the factors of a transitive operator

These lemmas isolate the operator-theoretic part of the continuous reduction.
For a factorisation `A = Z.comp X`, the product in the other order is
transitive exactly when `X` has dense range, provided that `Z` is injective
and `A` is transitive and nonzero.
-/

namespace Ubiquitous

open Set Function

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Passing to the norm closure preserves invariance under a continuous linear map. -/
theorem invariant_topologicalClosure {T : Operator H} {M : Submodule ℂ H}
    (hM : MapsTo T (M : Set H) (M : Set H)) :
    MapsTo T (M.topologicalClosure : Set H) (M.topologicalClosure : Set H) := by
  let P := M.topologicalClosure.comap T.toLinearMap
  have hMP : M ≤ P := fun x hx => M.le_topologicalClosure (hM hx)
  have hc : IsClosed (P : Set H) :=
    M.isClosed_topologicalClosure.preimage T.continuous
  exact M.topologicalClosure_minimal hMP hc

/-- A dense first factor and an injective second factor transfer transitivity
to the product in the opposite order. -/
theorem transitive_reversed_product_of_denseRange {X Z : Operator H}
    (hA : Transitive (Z.comp X)) (hX : DenseRange X) (hZ : Injective Z) :
    Transitive (X.comp Z) := by
  intro M hM hInv
  by_cases hMb : M = ⊥
  · exact Or.inl hMb
  right
  let L : Submodule ℂ H := M.map Z.toLinearMap
  have hLI : MapsTo (Z.comp X) (L : Set H) (L : Set H) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(X.comp Z) x, hInv hx, rfl⟩
  have hL : L.topologicalClosure = ⊤ := by
    rcases hA L.topologicalClosure L.isClosed_topologicalClosure
        (invariant_topologicalClosure hLI) with h | h
    · exfalso
      apply hMb
      apply bot_unique
      intro x hx
      have hz : Z x ∈ L.topologicalClosure := L.le_topologicalClosure ⟨x, hx, rfl⟩
      rw [h] at hz
      have hx0 : Z x = Z 0 := by simpa using hz
      simpa using hZ hx0
    · exact h
  have hLX : L ≤ M.comap X.toLinearMap := by
    rintro _ ⟨x, hx, rfl⟩
    exact hInv hx
  have hcl : L.topologicalClosure ≤ M.comap X.toLinearMap :=
    L.topologicalClosure_minimal hLX (hM.preimage X.continuous)
  rw [hL] at hcl
  have hXM : X.toLinearMap.range ≤ M := by
    rintro _ ⟨x, rfl⟩
    exact hcl (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ H))
  have htop : X.toLinearMap.range.topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp hX
  apply top_unique
  rw [← htop]
  exact X.toLinearMap.range.topologicalClosure_minimal hXM hM

/-- The nonzero closed range obstruction to transitivity of a product. -/
theorem denseRange_left_factor_of_transitive {X Z : Operator H}
    (hX : X ≠ 0) (hB : Transitive (X.comp Z)) : DenseRange X := by
  let L := X.toLinearMap.range
  have hLI : MapsTo (X.comp Z) (L.topologicalClosure : Set H)
      (L.topologicalClosure : Set H) := by
    intro x _
    exact L.le_topologicalClosure ⟨Z x, rfl⟩
  apply (Submodule.dense_iff_topologicalClosure_eq_top (s := L)).mpr
  rcases hB L.topologicalClosure L.isClosed_topologicalClosure hLI with h | h
  · exfalso
    apply hX
    ext x
    have hx : X x ∈ L.topologicalClosure := L.le_topologicalClosure ⟨x, rfl⟩
    rw [h] at hx
    simpa using hx
  · exact h

/-- Exact factor-reversal criterion used in the array reduction. -/
theorem transitive_reversed_product_iff_denseRange {A X Z : Operator H}
    (hA : Transitive A) (ha : A ≠ 0) (hfac : Z.comp X = A)
    (hZ : Injective Z) :
    Transitive (X.comp Z) ↔ DenseRange X := by
  have hx : X ≠ 0 := by
    rintro rfl
    apply ha
    rw [← hfac]
    ext x
    simp
  constructor
  · exact denseRange_left_factor_of_transitive hx
  · intro hd
    exact transitive_reversed_product_of_denseRange (hfac.symm ▸ hA) hd hZ

end Ubiquitous
