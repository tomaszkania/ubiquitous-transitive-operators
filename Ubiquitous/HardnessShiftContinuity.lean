import Ubiquitous.HardnessShift
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Strong continuity of the adjoint of the successor shift -/

noncomputable section

namespace Ubiquitous

open Function Set Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem RowEdge.prefix {ω η : BinaryArray} {i j k : ℕ}
    (h : RowEdge ω i k j) (he : ∀ l ≤ j, η i l = ω i l) : RowEdge η i k j := by
  obtain ⟨hk, hj, hkj, hm⟩ := h
  exact ⟨(he k hkj.le).trans hk, (he j le_rfl).trans hj, hkj,
    fun l hkl hlj => (he l hlj.le).trans (hm l hkl hlj)⟩

/-- The adjoint acting on a basis vector depends only on the finite prefix
ending at that vector in its row. -/
theorem successorShift_adjoint_prefix {e : ℕ × ℕ → H} (he : Orthonormal ℂ e)
    {ω η : BinaryArray} (i j : ℕ) (hp : ∀ k ≤ j, η i k = ω i k) :
    (successorShift he η).adjoint (e (i,j)) = (successorShift he ω).adjoint (e (i,j)) := by
  by_cases hx : (i,j) ∈ range (@edgeTarget ω)
  · obtain ⟨⟨⟨r,k,l⟩, h⟩, eq⟩ := hx
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp eq
    exact (successorShift_adjoint_edge he (⟨⟨r,k,l⟩,h.prefix hp⟩ : RowEdges η)).trans
      (successorShift_adjoint_edge he (⟨⟨r,k,l⟩,h⟩ : RowEdges ω)).symm
  · have hy : (i,j) ∉ range (@edgeTarget η) := by
      rintro ⟨⟨⟨r,k,l⟩,h⟩,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp eq
      exact hx ⟨⟨⟨r,k,l⟩,h.prefix (fun b hb => (hp b hb).symm)⟩,rfl⟩
    rw [successorShift_adjoint_non_target he _ hx, successorShift_adjoint_non_target he _ hy]

theorem continuous_successorShift_adjoint_coordinate {e : ℕ × ℕ → H} (he : Orthonormal ℂ e)
    (i j : ℕ) : Continuous (fun ω => (successorShift he ω).adjoint (e (i,j))) := by
  apply continuous_iff_continuousAt.mpr
  intro ω
  have hag : ∀ᶠ η in 𝓝 ω, ∀ k ∈ Finset.range (j+1), η i k = ω i k := by
    apply (Finset.eventually_all _).2
    intro k _
    have hc : Continuous (fun η : BinaryArray => η i k) := (continuous_apply k).comp (continuous_apply i)
    exact hc.continuousAt ((isOpen_discrete ({ω i k} : Set Bool)).mem_nhds rfl)
  apply continuousAt_const.congr_of_eventuallyEq
  filter_upwards [hag] with η h
  exact successorShift_adjoint_prefix he i j (fun k hk => h k (Finset.mem_range.mpr (by omega)))

/-- The vectors at which a uniformly contractive operator family is strongly
continuous form a closed linear subspace. -/
theorem continuous_operator_family_on_closed_span {P I : Type*} [TopologicalSpace P]
    (S : P → Operator H) (hS : ∀ p, ‖S p‖ ≤ 1) (e : I → H)
    (hbasis : ∀ i, Continuous (fun p => S p (e i)))
    (hperp : ∀ z, (∀ i, inner ℂ (e i) z = 0) → Continuous (fun p => S p z)) :
    ∀ z, Continuous (fun p => S p z) := by
  let M : Submodule ℂ H := {
    carrier := {x | Continuous (fun p => S p x)}
    zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using (continuous_const : Continuous (fun _ : P => (0:H)))
    add_mem' := fun {x y} hx hy => by
      simp only [mem_ofPred_eq] at hx hy ⊢
      simp only [map_add]
      exact continuous_add.comp (hx.prodMk hy)
    smul_mem' := fun c x hx => by
      simp only [mem_ofPred_eq] at hx ⊢
      simp only [map_smul]
      exact (continuous_const_smul c).comp hx }
  have hclosed : M.topologicalClosure ≤ M := by
    intro x hx
    change Continuous (fun p => S p x)
    apply continuous_iff_continuousAt.2
    intro p
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (show x ∈ closure (M : Set H) from hx) (ε/3) (by linarith)
    have hcy : Continuous (fun q => S q y) := hy
    have hlip (q : P) (a b : H) : dist (S q a) (S q b) ≤ dist a b := by
      exact ((S q).dist_le_opNorm a b).trans (by simpa using mul_le_mul_of_nonneg_right (hS q) (dist_nonneg : 0 ≤ dist a b))
    filter_upwards [(Metric.tendsto_nhds.1 (hcy.tendsto p)) (ε/3) (by linarith)] with q hq
    have h1 := hlip q x y
    have h2 := hlip p y x
    rw [dist_comm y x] at h2
    have ht := dist_triangle4 (S q x) (S q y) (S p y) (S p x)
    linarith
  let K := (Submodule.span ℂ (range e)).topologicalClosure
  let : CompleteSpace K := (Submodule.span ℂ (range e)).isClosed_topologicalClosure.completeSpace_coe
  have hK : K ≤ M := (Submodule.topologicalClosure_mono (Submodule.span_le.2 (by
    rintro _ ⟨i,rfl⟩; exact hbasis i) : Submodule.span ℂ (range e) ≤ M)).trans hclosed
  intro z
  obtain ⟨x, hx, y, hy, rfl⟩ := K.exists_add_mem_mem_orthogonal z
  apply M.add_mem (hK hx)
  apply hperp
  intro i
  exact (K.mem_orthogonal _).mp hy (e i) ((Submodule.span ℂ (range e)).le_topologicalClosure (Submodule.subset_span ⟨i,rfl⟩))

/-- SOT continuity of the adjoint for the actual array-dependent shift. -/
theorem continuous_successorShift_adjoint {e : ℕ × ℕ → H} (he : Orthonormal ℂ e) (z : H) :
    Continuous (fun ω => (successorShift he ω).adjoint z) := by
  apply continuous_operator_family_on_closed_span (fun ω => (successorShift he ω).adjoint) _ e _ _ z
  · intro ω
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact successorShift_norm_le_one he ω
  · rintro ⟨i,j⟩
    exact continuous_successorShift_adjoint_coordinate he i j
  · intro x hx
    simpa only [successorShift_adjoint_of_orthogonal he _ hx] using (continuous_const : Continuous (fun _ : BinaryArray => (0 : H)))

end Ubiquitous
