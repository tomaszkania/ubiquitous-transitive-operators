import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-! # The complete set of arrays with finite rows

A closed set of a space with a countable clopen basis can be tested using
clopen sets. For a countable union of closed sets, the complement of the
union of the first j closed sets is partitioned into countably many
disjoint clopen pieces. Membership in these pieces gives one marked
position for each j at which the point has not entered the union.
-/

namespace Ubiquitous

open Set TopologicalSpace

abbrev BinaryArray := ℕ → ℕ → Bool

/-- Kechris's set P₃. -/
def finiteRows : Set BinaryArray :=
  {ω | ∀ i, {n | ω i n = true}.Finite}

/-- The third multiplicative Borel class, as countable intersections
of countable unions of closed sets. -/
def IsPi03 {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ C : ℕ → ℕ → Set X, (∀ i j, IsClosed (C i j)) ∧ s = ⋂ i, ⋃ j, C i j

/-- The finite-rows set itself belongs to the third multiplicative Borel class. -/
theorem finiteRows_isPi03 : IsPi03 finiteRows := by
  let C (i j : ℕ) : Set BinaryArray := ⋂ n ∈ Ioi j, {ω | ω i n = false}
  have hc (i j : ℕ) : IsClosed (C i j) := by
    refine isClosed_iInter fun n => isClosed_iInter fun _ => ?_
    exact isClosed_singleton.preimage ((continuous_apply n).comp (continuous_apply i))
  refine ⟨C, hc, ?_⟩
  ext ω
  simp only [finiteRows, mem_ofPred_eq, mem_iInter, mem_iUnion]
  apply forall_congr'
  intro i
  simp only [C, mem_iInter, mem_Ioi, mem_ofPred_eq, Set.finite_iff_bddAbove]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, fun n hn => ?_⟩
    cases h : ω i n with
    | false => rfl
    | true => exact False.elim ((not_le_of_gt hn) (hj h))
  · rintro ⟨j, hj⟩
    refine ⟨j, fun n hn => ?_⟩
    by_contra! hnj
    have := hj n hnj
    change ω i n = true at hn
    simp_all

private theorem clopen_partition {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (hb : IsTopologicalBasis {s : Set X | IsClopen s}) {U : Set X} (hU : IsOpen U) :
    ∃ B : ℕ → Set X, (∀ j, IsClopen (B j)) ∧ (∀ x, x ∈ U ↔ ∃ j, x ∈ B j) ∧
      ∀ x j k, x ∈ B j → x ∈ B k → j = k := by
  classical
  obtain ⟨s, hs, hc, hUs⟩ := hb.exists_countable_biUnion_of_isOpen hU
  have hcnt : (insert (∅ : Set X) s).Countable := hc.insert _
  obtain ⟨V, hV⟩ := hcnt.exists_eq_range ⟨∅, Set.mem_insert _ _⟩
  have hcV (j) : IsClopen (V j) := by
    have hh : V j ∈ insert (∅ : Set X) s := hV ▸ ⟨j, rfl⟩
    rcases hh with he | he
    · rw [he]; exact isClopen_empty
    · exact hs he
  have hcover (x : X) : x ∈ U ↔ ∃ j, x ∈ V j := by
    rw [hUs]
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, hu, hxu⟩
      have hv : u ∈ Set.range V := hV ▸ (Set.mem_insert_of_mem _ hu)
      obtain ⟨j, rfl⟩ := hv
      exact ⟨j, hxu⟩
    · rintro ⟨j, hx⟩
      have hh : V j ∈ insert (∅ : Set X) s := hV ▸ ⟨j, rfl⟩
      rcases hh with he | he
      · simp [he] at hx
      · exact ⟨V j, he, hx⟩
  let B (j : ℕ) := V j \ (⋃ k ∈ Finset.range j, V k)
  have hB (x : X) (j : ℕ) : x ∈ B j ↔ x ∈ V j ∧ ∀ k < j, x ∉ V k := by
    simp [B]
  refine ⟨B, fun j => (hcV j).diff (isClopen_biUnion_finset (fun k _ => hcV k)), ?_, ?_⟩
  · intro x
    rw [hcover]
    constructor
    · intro hx
      exact ⟨Nat.find hx, (hB _ _).mpr ⟨Nat.find_spec hx, fun k hk => Nat.find_min hx hk⟩⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, ((hB _ _).mp hj).1⟩
  · intro x j k hj hk
    obtain ⟨hj, hj'⟩ := (hB _ _).mp hj
    obtain ⟨hk, hk'⟩ := (hB _ _).mp hk
    exact le_antisymm (le_of_not_gt (fun h => hj' k h hk)) (le_of_not_gt (fun h => hk' j h hj))

/-- The row-finiteness test is hard on every second-countable space with a
clopen basis, in particular on all zero-dimensional Polish spaces. -/
theorem finiteRows_hard {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (hb : IsTopologicalBasis {s : Set X | IsClopen s}) {s : Set X} (hs : IsPi03 s) :
    ∃ h : X → BinaryArray, Continuous h ∧ h ⁻¹' finiteRows = s := by
  classical
  obtain ⟨C, hC, rfl⟩ := hs
  let O (i j : ℕ) : Set X := (⋃ k ∈ Finset.range (j+1), C i k)ᶜ
  have hO (i j) : IsOpen (O i j) :=
    ((Finset.range (j+1)).finite_toSet.isClosed_biUnion (fun k _ => hC i k)).isOpen_compl
  choose B hB hcover hunique using fun i j => clopen_partition hb (hO i j)
  let h (x : X) (i n : ℕ) := (B i (Nat.unpair n).1 (Nat.unpair n).2).boolIndicator x
  have hbool (x i j k) : h x i (Nat.pair j k) = true ↔ x ∈ B i j k := by
    simp only [h, Nat.unpair_pair]
    exact ((B i j k).mem_iff_boolIndicator x).symm
  refine ⟨h, continuous_pi fun i => continuous_pi fun n =>
    (continuous_boolIndicator_iff_isClopen _).2 (hB _ _ _), ?_⟩
  ext x
  change (∀ i, {n | h x i n = true}.Finite) ↔ _
  simp only [mem_iInter, mem_iUnion]
  apply forall_congr'
  intro i
  constructor
  · intro hf
    by_contra hn
    push Not at hn
    have hall (j : ℕ) : x ∈ O i j := by simp [O, hn]
    choose k hk using fun j => (hcover i j x).1 (hall j)
    have hsub : (Set.univ : Set ℕ) ⊆ (fun n : ℕ => (Nat.unpair n).1) '' {n | h x i n = true} := by
      intro j _
      exact ⟨Nat.pair j (k j), (hbool _ _ _ _).2 (hk j), by simp⟩
    exact Set.infinite_univ ((hf.image _).subset hsub)
  · rintro ⟨j, hj⟩
    let pos (k : ℕ) := if hp : x ∈ O i k then Nat.find ((hcover i k x).1 hp) else 0
    apply ((Finset.range j).finite_toSet.image (fun k => Nat.pair k (pos k))).subset
    intro n hn
    obtain ⟨⟨k,l⟩, rfl⟩ := Nat.pairEquiv.surjective n
    change h x i (Nat.pair k l) = true at hn
    have hl := (hbool _ _ _ _).1 hn
    have ho := (hcover i k x).2 ⟨l, hl⟩
    have hkj : k < j := by
      by_contra! hle
      exact ho (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨Finset.mem_range.mpr (by omega), hj⟩⟩)
    have hpos : pos k = l := by
      unfold pos
      simp only [ho, ↓reduceDIte]
      exact hunique i k x _ _ (Nat.find_spec ((hcover i k x).1 ho)) hl
    exact ⟨k, Finset.mem_range.2 hkj, by change Nat.pair k (pos k) = Nat.pair k l; rw [hpos]⟩

end Ubiquitous
