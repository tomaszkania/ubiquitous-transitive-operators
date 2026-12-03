import Ubiquitous.Density
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Exact finite-dimensional compressions of a similarity orbit -/

noncomputable section
open scoped ComplexInnerProductSpace InnerProductSpace
open Filter Topology

namespace Ubiquitous.Density

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every target operator has exactly the same compression to a given
finite-dimensional subspace as a bounded similarity of the transitive seed. -/
theorem exact_compression {T : Operator H} (hT : Transitive T) (hH : ¬ Module.Finite ℂ H)
    {x₀ : H} (hx₀ : x₀ ≠ 0) (A : Operator H) (E : Submodule ℂ H)
    [FiniteDimensional ℂ E] :
    ∃ S : H ≃L[ℂ] H, ∀ x y : E, ⟪(y : H), S (T (S.symm x))⟫ = ⟪(y : H), A x⟫ := by
  classical
  let F := E ⊔ E.map A.toLinearMap
  letI : FiniteDimensional ℂ F := by dsimp [F]; infer_instance
  have hr : Module.rank ℂ E ≤ Module.rank ℂ Fᗮ := by
    apply (Module.rank_lt_aleph0 ℂ E).le.trans
    rw [← not_lt, Module.rank_lt_aleph0_iff]
    intro hf
    letI : Module.Finite ℂ Fᗮ := hf
    exact hH (Module.Finite.equiv (F.prodEquivOfIsCompl Fᗮ F.isCompl_orthogonal))
  obtain ⟨J, hJ⟩ := rank_le_iff_exists_linearMap.mp hr
  let B : E →ₗ[ℂ] H := A.toLinearMap.comp E.subtype + Fᗮ.subtype.comp J
  let G := E.subtype.coprod B
  have hG : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,z⟩ hz
    change (u : H) + (A z + (J z : H)) = 0 at hz
    have hmem : (J z : H) ∈ F := by
      have he : (J z : H) = -((u : H) + A z) := by
        apply eq_neg_iff_add_eq_zero.mpr
        simpa only [add_comm, add_left_comm, add_assoc] using hz
      rw [he]
      exact F.neg_mem (F.add_mem (show (u : H) ∈ F from Submodule.mem_sup_left u.property)
        (show A z ∈ F from Submodule.mem_sup_right ⟨z,z.property,rfl⟩))
    have hJzero : (J z : H) = 0 :=
      (F.isCompl_orthogonal.disjoint.le_bot ⟨hmem,(J z).property⟩ :
        (J z : H) ∈ (⊥ : Submodule ℂ H))
    have hz0 : z = 0 := hJ (by apply Subtype.ext; simpa using hJzero)
    subst z
    simp at hz
    ext <;> simp_all
  let b := Module.finBasis ℂ E
  let u := fun i => (b i : H)
  let v := fun i => B (b i)
  have hpair : LinearIndependent ℂ (Sum.elim u v) := by
    have hi := (b.prod b).linearIndependent.map' G (LinearMap.ker_eq_bot.mpr hG)
    convert hi using 1
    funext j
    cases j <;> simp [u, v, G, LinearMap.coprod_apply]
  obtain ⟨S,hS⟩ := similarity_interpolates hT hH hx₀ u v hpair
  let L : E →ₗ[ℂ] H :=
    S.toLinearMap.comp (T.toLinearMap.comp (S.symm.toLinearMap.comp E.subtype))
  have hL : L = B := b.ext (fun i => hS i)
  refine ⟨S, fun x y => ?_⟩
  change ⟪(y : H), L x⟫ = _
  rw [hL]
  change ⟪(y : H), A x + (J x : H)⟫ = _
  rw [inner_add_right, Submodule.inner_right_of_mem_orthogonal
    (show (y : H) ∈ F from Submodule.mem_sup_left y.property) (J x).property, add_zero]

/-- The unscaled similarity orbit is dense in the full WOT operator space. -/
theorem dense_similarity_orbit {T : Operator H} (hT : Transitive T) (hH : ¬ Module.Finite ℂ H)
    {x₀ : H} (hx₀ : x₀ ≠ 0) :
    Dense (Set.range (fun S : H ≃L[ℂ] H =>
      ContinuousLinearMapWOT.ofCLM (S.toContinuousLinearMap.comp (T.comp S.symm.toContinuousLinearMap)))) := by
  classical
  intro A
  let E (s : Finset H) := Submodule.span ℂ (s : Set H)
  haveI (s : Finset H) : FiniteDimensional ℂ (E s) := by dsimp [E]; infer_instance
  choose S hS using fun s : Finset H => exact_compression hT hH hx₀ A.toCLM (E s)
  let B (s : Finset H) := ContinuousLinearMapWOT.ofCLM ((S s).toContinuousLinearMap.comp
    (T.comp (S s).symm.toContinuousLinearMap))
  apply mem_closure_of_tendsto (f := B) (b := atTop)
  · apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({x,y} : Finset H)] with s hs
    have hx : x ∈ E s := Submodule.subset_span (hs (by simp))
    have hy : y ∈ E s := Submodule.subset_span (hs (by simp))
    exact (hS s ⟨x,hx⟩ ⟨y,hy⟩).symm
  · exact Eventually.of_forall fun s => ⟨S s,rfl⟩

theorem transitive_similarity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : Operator H} (hT : Transitive T) (S : H ≃L[ℂ] E) :
    Transitive (S.toContinuousLinearMap.comp (T.comp S.symm.toContinuousLinearMap)) := by
  intro M hM hi
  let N := M.comap S.toLinearMap
  have hN : IsClosed (N : Set H) := hM.preimage S.continuous
  have hn : Set.MapsTo T (N : Set H) (N : Set H) := by
    intro x hx
    change S (T x) ∈ M
    have h := hi (show S x ∈ M from hx)
    simpa using h
  rcases hT N hN hn with hb | ht
  · left
    apply le_antisymm _ bot_le
    intro x hx
    have h : S.symm x ∈ N := by change S (S.symm x) ∈ M; simpa
    rw [hb] at h
    have he : S.symm x = 0 := h
    simpa using congrArg S he
  · right
    apply top_unique
    intro x _
    have h : S.symm x ∈ N := by rw [ht]; trivial
    change S (S.symm x) ∈ M at h
    simpa using h

theorem dense_transitive_operators [Nontrivial H] {T : Operator H}
    (hT : Transitive T) (hH : ¬ Module.Finite ℂ H) :
    Dense {B : H →WOT[ℂ] H | Transitive B.toCLM} := by
  obtain ⟨x,hx⟩ := exists_ne (0 : H)
  apply (dense_similarity_orbit hT hH hx).mono
  rintro _ ⟨S, rfl⟩
  exact transitive_similarity hT S

end Ubiquitous.Density
