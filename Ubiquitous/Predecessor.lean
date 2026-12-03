import Ubiquitous.HardnessShift
import Mathlib.Tactic.Module

/-! # Finite predecessor inverses

On each row, a marked position has at most one predecessor and it is strictly
smaller. The recursion below sums the finite backward orbit with weights 2ᵏ.
It gives exact preimages under the adjoint of the regularising factor.
-/

open Filter Set
open scoped Topology InnerProductSpace
noncomputable section
namespace Ubiquitous
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def predAux (e : ℕ × ℕ → H) (ω : BinaryArray) (i j : ℕ) : H := by
  classical
  exact if h : ∃ k, RowEdge ω i k j then
    e (i,j) + (2 : ℂ) • predAux e ω i (Nat.find h)
  else e (i,j)
termination_by j
decreasing_by
  classical
  exact (Nat.find_spec h).2.2.1

def predecessorVector {e : ℕ × ℕ → H} (_he : Orthonormal ℂ e) (ω : BinaryArray)
    (ij : ℕ × ℕ) : H := predAux e ω ij.1 ij.2

private theorem target_none {ω : BinaryArray} {i j : ℕ}
    (h : ¬∃ k, RowEdge ω i k j) : (i,j) ∉ range (@edgeTarget ω) := by
  rintro ⟨⟨⟨i',k,j'⟩,he⟩,eq⟩
  obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp eq
  exact h ⟨k,he⟩

theorem predecessorVector_inverse {e : ℕ × ℕ → H} (he : Orthonormal ℂ e)
    (ω : BinaryArray) (ij : ℕ × ℕ) :
    ((1 : Operator H) - (2 : ℂ) • successorShift he ω).adjoint
      (predecessorVector he ω ij) = e ij := by
  classical
  rcases ij with ⟨i,j⟩
  change ((1 : Operator H) - (2 : ℂ) • successorShift he ω).adjoint (predAux e ω i j) = e (i,j)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [predAux]
    split_ifs with h
    · let k := Nat.find h
      have hk : RowEdge ω i k j := Nat.find_spec h
      have hw : (successorShift he ω).adjoint (e (i,j)) = e (i,k) :=
        successorShift_adjoint_edge he (⟨⟨i,k,j⟩,hk⟩ : RowEdges ω)
      rw [map_add, map_smul, ih k hk.2.2.1]
      simp [map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_one, map_ofNat, hw]
    · have hw := successorShift_adjoint_non_target he (i,j) (target_none h)
      simp [map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_one, map_ofNat, hw]

private theorem predAux_norm {e : ℕ × ℕ → H} (he : Orthonormal ℂ e) (ω : BinaryArray)
    (i j : ℕ) : ‖predAux e ω i j‖ ≤ (2:ℝ)^(j+1) - 1 := by
  classical
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [predAux]
    split_ifs with h
    · let k := Nat.find h
      have hk : k < j := (Nat.find_spec h).2.2.1
      have hgeom : (2:ℝ)^(k+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) hk
      have hprev := ih k hk
      calc
        _ ≤ ‖e (i,j)‖ + ‖(2:ℂ) • predAux e ω i k‖ := norm_add_le _ _
        _ ≤ (2:ℝ)^(j+1) - 1 := by
          rw [he.norm_eq_one, norm_smul, pow_succ]
          norm_num
          linarith
    · rw [he.norm_eq_one, pow_succ]
      nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]

theorem norm_sub_predecessorVector_le {e : ℕ × ℕ → H} (he : Orthonormal ℂ e)
    (ω : BinaryArray) (ij : ℕ × ℕ) :
    ‖predecessorVector he ω ij - e ij‖ ≤ (2 : ℝ)^(Nat.pair ij.1 ij.2 + 1) := by
  rcases ij with ⟨i,j⟩
  calc
    _ ≤ ‖predAux e ω i j‖ + ‖e (i,j)‖ := norm_sub_le _ _
    _ ≤ (2:ℝ)^(j+1) := by rw [he.norm_eq_one]; linarith [predAux_norm he ω i j]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.right_le_pair i j))

private theorem edge_of_agree {ω η : BinaryArray} {i k j : ℕ} (h : RowEdge ω i k j)
    (ha : ∀ s ≤ j, η i s = ω i s) : RowEdge η i k j := by
  obtain ⟨h0,h1,hlt,hm⟩ := h
  exact ⟨(ha _ hlt.le).trans h0,(ha _ le_rfl).trans h1,hlt,
    fun s hs hsj => (ha _ hsj.le).trans (hm s hs hsj)⟩

private theorem predAux_prefix (e : ℕ × ℕ → H) (ω η : BinaryArray) (i j : ℕ)
    (ha : ∀ s ≤ j, η i s = ω i s) : predAux e η i j = predAux e ω i j := by
  classical
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [predAux, predAux]
    by_cases h : ∃ k, RowEdge ω i k j
    · have h' : ∃ k, RowEdge η i k j := ⟨Nat.find h,edge_of_agree (Nat.find_spec h) ha⟩
      rw [dite_eq_left h', dite_eq_left h]
      have heq : Nat.find h' = Nat.find h :=
        (Nat.find_spec h').unique_source (edge_of_agree (Nat.find_spec h) ha)
      rw [heq, ih _ (Nat.find_spec h).2.2.1 (fun s hs => ha s (hs.trans (Nat.find_spec h).2.2.1.le))]
    · have h' : ¬∃ k, RowEdge η i k j := fun ⟨k,hk⟩ =>
        h ⟨k,edge_of_agree hk (fun s hs => (ha s hs).symm)⟩
      rw [dite_eq_right h',dite_eq_right h]

theorem continuous_predecessorVector {e : ℕ × ℕ → H} (he : Orthonormal ℂ e)
    (ij : ℕ × ℕ) : Continuous (fun ω => predecessorVector he ω ij) := by
  classical
  rcases ij with ⟨i,j⟩
  apply continuous_iff_continuousAt.mpr
  intro ω
  apply continuousAt_const.congr_of_eventuallyEq
  have hag : ∀ᶠ η in 𝓝 ω, ∀ k ∈ Finset.range (j+1), η i k = ω i k := by
    apply (Finset.eventually_all _).2
    intro k _
    have hc : Continuous (fun η : BinaryArray => η i k) := (continuous_apply k).comp (continuous_apply i)
    exact hc.continuousAt ((isOpen_discrete ({ω i k} : Set Bool)).mem_nhds rfl)
  filter_upwards [hag] with η h
  exact predAux_prefix e ω η i j (fun s hs => h s (Finset.mem_range.mpr (by omega)))

end Ubiquitous
