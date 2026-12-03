import Ubiquitous.HardnessRows
import Mathlib.Topology.Separation.Profinite

/-! # A direct diagonal argument separating the third Borel classes

A point of Cantor space codes countably many open sets by listing their
basic opens. The complement of its own universal section gives a third
multiplicative-class set outside the third additive class. -/

namespace Ubiquitous

open Set TopologicalSpace

/-- The third additive class, expressed as countable unions of countable
intersections of open sets. -/
def IsSigma03 {P : Type*} [TopologicalSpace P] (s : Set P) : Prop :=
  ∃ O : ℕ → ℕ → Set P, (∀ i j, IsOpen (O i j)) ∧ s = ⋃ i, ⋂ j, O i j

theorem IsSigma03.preimage {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {s : Set Q} (hs : IsSigma03 s) {f : P → Q} (hf : Continuous f) : IsSigma03 (f ⁻¹' s) := by
  obtain ⟨O, hO, rfl⟩ := hs
  exact ⟨fun i j => f ⁻¹' O i j, fun i j => (hO i j).preimage hf, by simp only [preimage_iUnion, preimage_iInter]⟩

/-- A diagonal witness on Cantor space, built from an arbitrary enumeration
of a countable topological basis. -/
theorem exists_pi03_not_sigma03 : ∃ D : Set (ℕ → Bool), IsPi03 D ∧ ¬ IsSigma03 D := by
  classical
  obtain ⟨V, hV⟩ := TopologicalSpace.exists_seq_basis (ℕ → Bool)
  let W (i j : ℕ) : Set (ℕ → Bool) :=
    ⋃ k, {x : ℕ → Bool | x (Nat.pair i (Nat.pair j k)) = true} ∩ V k
  have hW (i j) : IsOpen (W i j) := by
    apply isOpen_iUnion
    intro k
    apply IsOpen.inter _ (hV.isOpen ⟨k, rfl⟩)
    change IsOpen ((fun x : ℕ → Bool => x (Nat.pair i (Nat.pair j k))) ⁻¹' ({true} : Set Bool))
    exact (isOpen_discrete _).preimage (continuous_apply _)
  let D := ⋂ i, ⋃ j, (W i j)ᶜ
  refine ⟨D, ⟨fun i j => (W i j)ᶜ, fun i j => (hW i j).isClosed_compl, rfl⟩, ?_⟩
  rintro ⟨O, hO, hD⟩
  let x (n : ℕ) : Bool := decide (V (Nat.unpair (Nat.unpair n).2).2 ⊆
    O (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1)
  have he (i j) : x ∈ W i j ↔ x ∈ O i j := by
    simp only [W, mem_iUnion, mem_inter_iff, mem_ofPred_eq, x, Nat.unpair_pair, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, hx⟩
      exact hk hx
    · intro hx
      obtain ⟨u, ⟨k, rfl⟩, hx', hsub⟩ := hV.mem_nhds_iff.mp ((hO i j).mem_nhds hx)
      exact ⟨k, hsub, hx'⟩
  have hdiag : x ∈ D ↔ x ∉ D := by
    conv_rhs => rw [hD]
    simp only [D, mem_iUnion, mem_iInter, mem_compl_iff, he]
    push Not
    rfl
  exact not_iff_self hdiag.symm

/-- The finite-rows complete set is outside the third additive class. -/
theorem finiteRows_not_isSigma03 : ¬ IsSigma03 finiteRows := by
  intro h
  obtain ⟨D, hD, hn⟩ := exists_pi03_not_sigma03
  obtain ⟨f, hf, he⟩ := finiteRows_hard isTopologicalBasis_isClopen hD
  exact hn (he ▸ h.preimage hf)

/-- Any target to which the finite-row set reduces is outside the third
additive class. -/
theorem not_isSigma03_of_finiteRows_reduction {P : Type*} [TopologicalSpace P]
    {s : Set P} {f : BinaryArray → P} (hf : Continuous f) (he : f ⁻¹' s = finiteRows) :
    ¬ IsSigma03 s := fun hs => finiteRows_not_isSigma03 (he ▸ hs.preimage hf)

end Ubiquitous
