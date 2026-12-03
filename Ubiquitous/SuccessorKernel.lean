import Ubiquitous.HardnessShift
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Dense range of the array-coded successor factor

An infinite chain gives an explicit geometric eigenvector for the backward shift.
On a finite row its eigenvector equation instead forces every coefficient to vanish. -/

noncomputable section

namespace Ubiquitous

open Function Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem denseRange_iff_adjoint_ker (X : Operator H) :
    DenseRange X ↔ X.adjoint.ker = ⊥ := by
  change Dense (X.range : Set H) ↔ _
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    X.orthogonal_range]

private theorem mem_ker_factor_iff (W : Operator H) (z : H) :
    z ∈ ((1 : Operator H) - (2 : ℂ) • W).adjoint.ker ↔ z = (2 : ℂ) • W.adjoint z := by
  change (ContinuousLinearMap.adjoint ((1 : Operator H) - (2 : ℂ) • W)) z = 0 ↔ _
  rw [map_sub, ContinuousLinearMap.adjoint_one, map_smulₛₗ]
  rw [map_ofNat]
  simp [sub_eq_zero]

private theorem geometric_backward_eigenvector {f : ℕ → H} (hf : Orthonormal ℂ f)
    (W : Operator H) (h0 : W.adjoint (f 0) = 0) (hs : ∀ n, W.adjoint (f (n+1)) = f n) :
    ∃ z : H, z ≠ 0 ∧ z = (2 : ℂ) • W.adjoint z := by
  let r : ℂ := 1 / 2
  let term (n : ℕ) := r ^ n • f n
  have ht : Summable term := by
    apply Summable.of_norm
    simpa [term, r, norm_smul, norm_pow, hf.norm_eq_one] using summable_geometric_two
  let z := ∑' n, term n
  refine ⟨z, ?_, ?_⟩
  · have h : inner ℂ (f 0) z = 1 := by
      change innerSL ℂ (f 0) (∑' n, term n) = 1
      rw [(innerSL ℂ (f 0)).map_tsum ht, tsum_eq_single 0]
      · simp [term, innerSL_apply_apply, hf.norm_eq_one]
      · intro n hn
        simp [term, innerSL_apply_apply, hf.inner_eq_zero (Ne.symm hn)]
    intro hz
    simp [hz] at h
  · have hm := ht.mapL W.adjoint
    change (∑' n, term n) = (2 : ℂ) • W.adjoint (∑' n, term n)
    rw [W.adjoint.map_tsum ht, hm.tsum_eq_zero_add]
    simp only [term, pow_zero, one_smul, h0, zero_add, map_smul, hs]
    rw [← tsum_const_smul'']
    apply tsum_congr
    intro n
    rw [pow_succ, smul_smul]
    congr 1
    dsimp [r]
    ring

private theorem not_denseRange_of_infinite_row {e : ℕ × ℕ → H} (he : Orthonormal ℂ e)
    (ω : BinaryArray) (i : ℕ) (hinf : {j | ω i j = true}.Infinite) :
    ¬DenseRange ((1 : Operator H) - (2 : ℂ) • successorShift he ω) := by
  classical
  let p := fun j => ω i j = true
  let n := Nat.nth p
  have hmono : StrictMono n := Nat.nth_strictMono hinf
  have hmem (k : ℕ) : ω i (n k) = true := Nat.nth_mem_of_infinite hinf k
  have hrange : range n = {j | ω i j = true} := Nat.range_nth_of_infinite hinf
  have hed (k : ℕ) : RowEdge ω i (n k) (n (k+1)) := by
    refine ⟨hmem k, hmem (k+1), hmono (Nat.lt_succ_self _), ?_⟩
    intro l hl hu
    cases h : ω i l with
    | false => rfl
    | true =>
      obtain ⟨a, rfl⟩ := hrange.ge h
      have := hmono.lt_iff_lt.mp hl
      have := hmono.lt_iff_lt.mp hu
      omega
  have hfirst : (i, n 0) ∉ range (@edgeTarget ω) := by
    rintro ⟨⟨⟨i', a,b⟩, h⟩, heq⟩
    change (i', b) = (i, n 0) at heq
    have hi : i' = i := congrArg Prod.fst heq
    have hb' : b = n 0 := congrArg Prod.snd heq
    subst i'
    have ha : ω i a = true := h.1
    obtain ⟨k, hk⟩ := hrange.ge ha
    have hb : a < b := h.2.2.1
    rw [hb', ← hk] at hb
    exact (hmono.monotone (Nat.zero_le k)).not_gt hb
  let f := fun k => e (i, n k)
  have hf : Orthonormal ℂ f := he.comp (fun k => (i,n k)) (fun a b h =>
    hmono.injective (congrArg Prod.snd h))
  obtain ⟨z, hz, heig⟩ := geometric_backward_eigenvector hf (successorShift he ω)
    (successorShift_adjoint_non_target he _ hfirst)
    (fun k => successorShift_adjoint_edge he ⟨(i,n k,n (k+1)), hed k⟩)
  intro hd
  have hzker := (mem_ker_factor_iff (successorShift he ω) z).mpr heig
  rw [(denseRange_iff_adjoint_ker _).mp hd, Submodule.mem_bot] at hzker
  exact hz hzker

/-- The factor has dense range precisely when every row contains finitely many marks. -/
theorem denseRange_successorFactor_iff {e : ℕ × ℕ → H} (he : Orthonormal ℂ e) (ω : BinaryArray) :
    DenseRange ((1 : Operator H) - (2 : ℂ) • successorShift he ω) ↔ ω ∈ finiteRows := by
  classical
  constructor
  · intro hd i
    by_contra hi
    exact not_denseRange_of_infinite_row he ω i hi hd
  · intro hfin
    rw [denseRange_iff_adjoint_ker, Submodule.eq_bot_iff]
    intro z hz
    have heig := (mem_ker_factor_iff (successorShift he ω) z).mp hz
    have hcoeff (p : ℕ × ℕ) : inner ℂ (e p) z = 2 * inner ℂ (successorShift he ω (e p)) z := by
      calc inner ℂ (e p) z = inner ℂ (e p) ((2 : ℂ) • (successorShift he ω).adjoint z) :=
             congrArg (inner ℂ (e p)) heig
           _ = _ := by rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    have hz' (p : ℕ × ℕ) : inner ℂ (e p) z = 0 := by
      obtain ⟨i,j⟩ := p
      obtain ⟨m, hm⟩ := Set.finite_iff_bddAbove.mp (hfin i)
      suffices h : ∀ d j, m+1-j = d → inner ℂ (e (i,j)) z = 0 by exact h _ _ rfl
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro j hd
        by_cases h : (i,j) ∈ range (@edgeSource ω)
        · obtain ⟨⟨⟨i',a,b⟩, edge⟩, heq⟩ := h
          change (i',a) = (i,j) at heq
          have hi : i' = i := congrArg Prod.fst heq
          have ha : a = j := congrArg Prod.snd heq
          subst i' a
          have hb : b ≤ m := hm edge.2.1
          have hab : j < b := edge.2.2.1
          have hsmall : m+1-b < d := by omega
          have hew : successorShift he ω (e (i,j)) = e (i,b) :=
            successorShift_edge he ⟨(i,j,b),edge⟩
          exact (hcoeff _).trans (by rw [hew, ih _ hsmall b rfl, mul_zero])
        · rw [hcoeff, successorShift_non_source he _ h, inner_zero_left, mul_zero]
    rw [successorShift_adjoint_of_orthogonal he ω hz', smul_zero] at heig
    exact heig

end Ubiquitous
