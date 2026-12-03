import Ubiquitous.DensityRealisation
import Ubiquitous.DensityChains
import Ubiquitous.DensityWeak
import Ubiquitous.JordanDegeneration

/-! # Norm approximation of the finite models by transitive contractions -/

noncomputable section
namespace Ubiquitous.Density

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

private theorem forward_sub (B C : Operator K) (n : ℕ) :
    forward B n - forward C n = forward (B-C) n := by
  ext x i
  refine Fin.cases (by simp) (fun j => ?_) i
  simp

private theorem realise_sub {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (J : L →ₗᵢ[ℂ] H) (B C : Operator L) :
    realise J B - realise J C = realise J (B-C) := by ext x; simp [realise]

/-- The extension by zero of a finite, invertibly weighted block is a norm
limit of nonzero scalar multiples of similarities of the seed. -/
theorem approximate_invertible_block {T : Operator H} (hT : Transitive T)
    (hH : ¬ Module.Finite ℂ H) {x₀ : H} (hx₀ : x₀ ≠ 0)
    (e : K ≃L[ℂ] K) (n : ℕ) (J : Blocks n K →ₗᵢ[ℂ] H) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Operator H, Transitive S ∧ ‖S-realise J (forward e.toContinuousLinearMap n)‖ < ε := by
  let b := chainBasis e n
  let u := J.toLinearMap ∘ b
  have hu : LinearIndependent ℂ u := b.linearIndependent.map' J.toLinearMap
    (LinearMap.ker_eq_bot.mpr J.injective)
  have hs : Submodule.span ℂ (Set.range u) = LinearMap.range J.toLinearMap := by
    change Submodule.span ℂ (Set.range (J.toLinearMap ∘ b)) = _
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  let N := realise J (forward e.toContinuousLinearMap n)
  have hn (i) (j : Fin n) : N (u (i,j.castSucc)) = u (i,j.succ) := by
    change realise J _ (J _) = J _
    rw [realise_embedding, forward_chainBasis]
  have ht (i) : N (u (i,Fin.last n)) = 0 := by
    change realise J _ (J _) = 0
    rw [realise_embedding, forward_last_chainBasis, map_zero]
  have ho : ∀ x ∈ (Submodule.span ℂ (Set.range u))ᗮ, N x = 0 := by
    intro x hx
    rw [hs] at hx
    change x ∈ J.toContinuousLinearMap.rangeᗮ at hx
    rw [ContinuousLinearMap.orthogonal_range] at hx
    change J.toContinuousLinearMap.adjoint x = 0 at hx
    simp [N,realise,hx]
  obtain ⟨a,ha,S,hS⟩ := approximate_chains hT hH hx₀ u hu N hn ht ho hε
  exact ⟨_,(transitive_smul_iff _ ha).mpr (transitive_similarity hT S),hS⟩

/-- Arbitrary finite weights follow by operator-norm approximation. -/
theorem approximate_block {T : Operator H} (hT : Transitive T)
    (hH : ¬ Module.Finite ℂ H) {x₀ : H} (hx₀ : x₀ ≠ 0)
    (C : Operator K) (n : ℕ) (J : Blocks n K →ₗᵢ[ℂ] H) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Operator H, Transitive S ∧ ‖S-realise J (forward C n)‖ < ε := by
  obtain ⟨e,he⟩ := exists_equiv_near C (half_pos hε)
  obtain ⟨S,hS,heS⟩ := approximate_invertible_block hT hH hx₀ e n J (half_pos hε)
  refine ⟨S,hS,?_⟩
  have heN : ‖realise J (forward e.toContinuousLinearMap n)-realise J (forward C n)‖ < ε/2 := by
    rw [realise_sub, forward_sub]
    exact ((realise_norm_le J _).trans (forward_norm_le _ n)).trans_lt he
  exact (norm_sub_le_norm_sub_add_norm_sub _ (realise J (forward e.toContinuousLinearMap n)) _).trans_lt (by linarith)

/-- Radial retraction preserves transitivity and controls the perturbation
at any contraction. -/
theorem contract_approximant (S N : Operator H) (hS : Transitive S) (hN : ‖N‖ ≤ 1) :
    ∃ Q : Operator H, ‖Q‖ ≤ 1 ∧ Transitive Q ∧ ‖Q-N‖ ≤ 2*‖S-N‖ := by
  by_cases hs : ‖S‖ ≤ 1
  · exact ⟨S,hs,hS,by linarith [norm_nonneg (S-N)]⟩
  have hpos : 0 < ‖S‖ := by linarith
  let c : ℂ := (‖S‖ : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (by exact_mod_cast hpos.ne')
  have hcn : ‖c‖ = ‖S‖⁻¹ := by simp [c, Real.norm_eq_abs, norm_nonneg]
  have hQ : ‖c • S‖ = 1 := by rw [norm_smul,hcn, inv_mul_cancel₀ hpos.ne']
  refine ⟨c • S,hQ.le,(transitive_smul_iff _ hc).mpr hS,?_⟩
  have hscale : ‖c • S - S‖ = ‖S‖-1 := by
    have hdiff : c • S-S = (c-1) • S := by rw [sub_smul, one_smul]
    rw [hdiff, norm_smul]
    change ‖((‖S‖ : ℂ)⁻¹ - 1)‖ * ‖S‖ = _
    rw [← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by have := (inv_le_one₀ hpos).mpr (le_of_not_ge hs); linarith)]
    field_simp <;> ring
  have hSN := norm_sub_norm_le S N
  exact (norm_sub_le_norm_sub_add_norm_sub _ S _).trans (by rw [hscale]; linarith)

end Ubiquitous.Density
