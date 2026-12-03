import Ubiquitous.Density

/-! # Norm degeneration to finite independent chains

The diagonal multiplier on a chain of length `n+1` has weights
`s^n, …, s, 1`. Its value at zero is the projection onto the terminal
vectors and the orthogonal complement of the finite chain space.
-/

noncomputable section
open scoped BigOperators ComplexInnerProductSpace Classical
open Topology Filter

namespace Ubiquitous.Density

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I : Type*} [Fintype I] {v : I → H}

private abbrev chainSpace (v : I → H) := Submodule.span ℂ (Set.range v)

private instance chainFinite (v : I → H) : FiniteDimensional ℂ (chainSpace v) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range v)

omit [Fintype I] in
private theorem chain_mem (i : I) : v i ∈ chainSpace v :=
  Submodule.subset_span ⟨i,rfl⟩

private def axis (hv : LinearIndependent ℂ v) (i : I) : Operator H :=
  (((Module.Basis.span hv).coord i).toContinuousLinearMap.comp
    (chainSpace v).orthogonalProjectionOnto).smulRight (v i)

private theorem axis_on (hv : LinearIndependent ℂ v) (i j : I) :
    axis hv i (v j) = (if i = j then (1 : ℂ) else 0) • v i := by
  classical
  let b := Module.Basis.span hv
  have he : (chainSpace v).orthogonalProjectionOnto (v j) = b j := by
    simpa only [b, Module.Basis.coe_span_apply] using
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (b j)
  simp [axis, he, b, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

private def diagonalMultiplier (hv : LinearIndependent ℂ v) (w : I → ℕ) (s : ℂ) : Operator H :=
  (chainSpace v)ᗮ.starProjection + ∑ i, (s ^ w i) • axis hv i

private theorem diagonal_on (hv : LinearIndependent ℂ v) (w : I → ℕ) (s : ℂ) (j : I) :
    diagonalMultiplier hv w s (v j) = s ^ w j • v j := by
  classical
  simp only [diagonalMultiplier, add_apply,
    Submodule.starProjection_orthogonal_apply_eq_zero (chain_mem j), zero_add,
    sum_apply, smul_apply, axis_on]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · simp

private theorem diagonal_off (hv : LinearIndependent ℂ v) (w : I → ℕ) (s : ℂ) {x : H}
    (hx : x ∈ (chainSpace v)ᗮ) : diagonalMultiplier hv w s x = x := by
  simp [diagonalMultiplier, axis, Submodule.starProjection_eq_self_iff.mpr hx,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx]

private theorem ext_chain (hv : LinearIndependent ℂ v) {A B : Operator H}
    (hvect : ∀ i, A (v i) = B (v i))
    (hoff : ∀ x ∈ (chainSpace v)ᗮ, A x = B x) : A = B := by
  let E := chainSpace v
  have he : A.toLinearMap.comp E.subtype = B.toLinearMap.comp E.subtype :=
    (Module.Basis.span hv).ext (fun i => by simpa [E] using hvect i)
  have hon (u : E) : A u = B u := LinearMap.congr_fun he u
  ext x
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := E) x
  rw [map_add, map_add, hon ⟨y,hy⟩, hoff z hz]

private theorem diagonal_inverse (hv : LinearIndependent ℂ v) (w : I → ℕ) {s : ℂ} (hs : s ≠ 0) :
    (diagonalMultiplier hv w s⁻¹).comp (diagonalMultiplier hv w s) = 1 := by
  apply ext_chain hv
  · intro i
    simp [diagonal_on, smul_smul, hs]
  · intro x hx
    simp [diagonal_off hv w _ hx]

private def diagonalEquiv (hv : LinearIndependent ℂ v) (w : I → ℕ) {s : ℂ} (hs : s ≠ 0) :
    H ≃L[ℂ] H :=
  ContinuousLinearEquiv.equivOfInverse (diagonalMultiplier hv w s) (diagonalMultiplier hv w s⁻¹)
    (fun x => congrArg (fun A : Operator H => A x) (diagonal_inverse hv w hs))
    (fun x => by
      have h := congrArg (fun A : Operator H => A x) (diagonal_inverse hv w (inv_ne_zero hs))
      simpa using h)

private theorem continuous_diagonal (hv : LinearIndependent ℂ v) (w : I → ℕ) :
    Continuous (diagonalMultiplier hv w) := by
  unfold diagonalMultiplier
  fun_prop

variable {ι : Type*} [Fintype ι]

/-- A fixed similarity reproduces all non-terminal columns at once. -/
theorem similarity_interpolates_chains {T : Operator H} (hT : Transitive T)
    (hH : ¬ Module.Finite ℂ H) {x₀ : H} (hx₀ : x₀ ≠ 0)
    {n : ℕ} (u : ι × Fin (n+1) → H) (hu : LinearIndependent ℂ u) :
    ∃ S : H ≃L[ℂ] H, ∀ i (j : Fin n), S (T (S.symm (u (i,j.castSucc)))) = u (i,j.succ) := by
  classical
  let e := (Fintype.equivFin ι).prodCongr (Equiv.refl (Fin (n+1)))
  let k := fun p : ι × Fin (n+1) => (finProdFinEquiv (e p)).val
  have hk : Function.Injective k := Fin.val_injective.comp (finProdFinEquiv.injective.comp e.injective)
  let orbit (j : ℕ) := (T.toLinearMap ^ j) x₀
  obtain ⟨S,hS⟩ := exists_equiv_family _ _ ((orbit_linearIndependent hT hH hx₀).comp k hk) hu
  refine ⟨S, fun i j => ?_⟩
  have hnext : k (i,j.succ) = k (i,j.castSucc) + 1 := by simp [k,e,finProdFinEquiv]; omega
  have hfirst : S (orbit (k (i,j.castSucc))) = u (i,j.castSucc) := hS _
  have hsecond : S (orbit (k (i,j.succ))) = u (i,j.succ) := hS _
  rw [← hfirst, S.symm_apply_apply]
  rw [hnext] at hsecond
  simpa [orbit, pow_succ', Module.End.mul_apply] using hsecond

/-- Scalar similarities of the transitive seed approximate the extension by
zero of any finite family of independent chains of the same length. -/
theorem approximate_chains {T : Operator H} (hT : Transitive T)
    (hH : ¬ Module.Finite ℂ H) {x₀ : H} (hx₀ : x₀ ≠ 0)
    {n : ℕ} (u : ι × Fin (n+1) → H) (hu : LinearIndependent ℂ u) (N : Operator H)
    (hnext : ∀ i (j : Fin n), N (u (i,j.castSucc)) = u (i,j.succ))
    (hlast : ∀ i, N (u (i,Fin.last n)) = 0)
    (hoff : ∀ x ∈ (Submodule.span ℂ (Set.range u))ᗮ, N x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℂ, a ≠ 0 ∧ ∃ S : H ≃L[ℂ] H,
      ‖a • (S.toContinuousLinearMap.comp (T.comp S.symm.toContinuousLinearMap)) - N‖ < ε := by
  classical
  obtain ⟨S,hS⟩ := similarity_interpolates_chains hT hH hx₀ u hu
  let A := S.toContinuousLinearMap.comp (T.comp S.symm.toContinuousLinearMap)
  let w := fun p : ι × Fin (n+1) => n-p.2.val
  let D := diagonalMultiplier hu w
  let remainder (s : ℂ) := s • ((D s).comp (A.comp (D 0)))
  have heq {s : ℂ} (hs : s ≠ 0) :
      s • ((D s).comp (A.comp (D s⁻¹))) - N = remainder s := by
    apply ext_chain hu
    · rintro ⟨i,j⟩
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp [D, remainder, w, diagonal_on, hlast]
      · have hw : w (i,l.castSucc) = w (i,l.succ) + 1 := by
          change n - l.val = n - (l.val+1) + 1
          omega
        have hscalar : s * ((s⁻¹) ^ w (i,l.castSucc) * s ^ w (i,l.succ)) = 1 := by
          rw [hw, pow_succ, inv_pow]
          field_simp
        have hzero : (0 : ℂ) ^ w (i,l.castSucc) = 0 := by rw [hw]; simp
        have hA : A (u (i,l.castSucc)) = u (i,l.succ) := hS i l
        simp only [D, remainder, sub_apply, smul_apply,
          ContinuousLinearMap.comp_apply, diagonal_on, map_smul, hnext, hA, hzero,
          zero_smul, map_zero, smul_zero, smul_smul, hscalar, one_smul, sub_self]
    · intro x hx
      simp only [D, remainder, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, diagonal_off hu w _ hx, hoff x hx, sub_zero]
  have hc : Continuous remainder := by
    have hD : Continuous D := continuous_diagonal hu w
    exact continuous_id.smul (hD.clm_comp_const _)
  have hsmall : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖remainder s‖ < ε := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply (continuous_norm.comp hc).continuousAt.eventually_lt continuousAt_const
    simpa [remainder] using hε
  have hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  obtain ⟨s,hs,hh⟩ := (hne.and hsmall).exists
  have hs' : s ≠ 0 := hs
  let U := S.trans (diagonalEquiv hu w hs')
  refine ⟨s,hs',U,?_⟩
  change ‖s • ((D s).comp (A.comp (D s⁻¹))) - N‖ < ε
  rw [heq hs']
  exact hh

end Ubiquitous.Density
