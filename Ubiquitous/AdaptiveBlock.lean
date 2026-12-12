/-
The assembly of the endpoint estimates adapts Minimal/Lemma2.lean.
Copyright (c) 2026 Anthropic, PBC. Released under Apache 2.0.
See vendor/anthropic/LICENSE and vendor/anthropic/NOTICE.
Modifications: prescribed slot count, positive real coefficient, explicit power identity.
-/
import Ubiquitous.Padding
import Ubiquitous.Chain
import Minimal.Lemma2

/-! # The finite-dimensional modification used for Theorem 1.1

The upstream step chooses one admissible dimension. Here all sufficiently
large dimensions are available, after the perturbation tolerance has been
fixed. The dimension can therefore satisfy new divisibility requirements.
-/

open Polynomial Module IspMinimal
open scoped InnerProductSpace
noncomputable section
namespace Ubiquitous

/-- All sufficiently long multiplier lists exist, with the original bounds. -/
theorem admissible_all_large (q : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ b : ℕ, 2*q ≤ b ∧ 1 ≤ b ∧ ∀ d ≥ b, ∃ u, AdmissibleMultipliers q r d u := by
  obtain ⟨b,hb,hb',u,h⟩ := IspMinimal.exists_multipliers q r hr
  exact ⟨b,hb,hb',pad_multipliers hr.le hb' (u := u) h⟩

/-- A new block with the reach and splitting estimates, on every sufficiently
large number of slots. The positive real coefficient is retained in the output. -/
theorem adaptive_block {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (t : K →L[ℂ] K) (q : ℕ) (ht : IsBlock t q)
    (hq : 1 ≤ q) (τ : ℝ) (hτ : 0 < τ) (hn : ‖t‖ + τ ≤ 1) :
    ∃ b : ℕ, 2*q ≤ b ∧ ∀ d ≥ b,
      ∃ (u : Fin (d+1) → ℂ) (S : Pw d K →L[ℂ] Pw d K) (ε μ : ℝ),
        AdmissibleMultipliers q τ d u ∧ 0 < ε ∧ 0 < μ ∧ IsBlock S (q*(d+1)) ∧
        S ^ q = (ε : ℂ) • yOp t u (τ : ℂ) ∧ ‖S - lift d t‖ ≤ τ ∧ ‖S‖ ≤ 1 ∧
        (∀ v w : Pw d K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1/2 ≤ ‖Vminus d K v‖ →
          1/2 ≤ ‖Vplus d K w‖ → ∃ A ∈ I1 S, μ ≤ (⟪w, A v⟫_ℂ).re) ∧
        (∀ Ap Am : K →L[ℂ] K, Ap ∈ I1 t → Am ∈ I1 t →
          ∃ G ∈ I1 S, ‖G - sepOp d Ap Am‖ ≤ 24 * Lconst t * τ) ∧
        ∃ e : Pw d K, Submodule.span ℂ (Set.range fun p : Fin q × Fin (d+1) =>
          (lift d t ^ (p.1 : ℕ)) ((yOp t u (τ : ℂ) ^ (p.2 : ℕ)) e)) = ⊤ ∧
          ∀ i j : ℕ, i < q → (S ^ i) ((yOp t u (τ : ℂ) ^ j) e) =
            (lift d t ^ i) ((yOp t u (τ : ℂ) ^ j) e) := by
  obtain ⟨b,hb,hb',hall⟩ := admissible_all_large q hτ
  refine ⟨b,hb,?_⟩
  intro d hd
  obtain ⟨u,hu⟩ := hall d hd
  obtain ⟨h0,hl,hr,hprod⟩ := hu
  have ht1 : ‖t‖ ≤ 1 := by linarith
  have hτ1 : τ ≤ 1 := by linarith [norm_nonneg t]
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have habs : ‖(τ : ℂ)‖ ≤ τ := by simp [Real.norm_of_nonneg hτ.le]
  obtain ⟨e,hspan,R,hR⟩ := exists_block_coordinates t q ht hq u hprod (τ : ℂ) hτC
  let ε := τ / (‖R‖ + 1)
  have he : 0 < ε := div_pos hτ (by positivity)
  have heC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  have hpert : ‖(ε : ℂ) • R‖ ≤ τ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg he.le]
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  let S := lift d t + (ε : ℂ) • R
  obtain ⟨hblock,hpow,hcoords⟩ := hR ε heC
  have ha : ‖S - lift d t‖ ≤ τ := by simpa [S] using hpert
  have hS : ‖S‖ ≤ 1 := (norm_add_le _ _).trans ((add_le_add (norm_lift_le t) hpert).trans hn)
  have hqual : ∀ v w : Pw d K, Vminus d K v ≠ 0 → Vplus d K w ≠ 0 →
      ∃ A ∈ Alg2 S, ⟪w,A v⟫_ℂ ≠ 0 := by
    intro v w hv hw
    refine qual_reach t q ht.pow_eq_zero hq (hb.trans hd) u (τ : ℂ) (ε : ℂ) S
      hblock hpow v w ?_ ?_
    · intro h
      exact hv (by rw [Vminus_apply,h,smul_zero])
    · intro h
      exact hw (by rw [Vplus_apply,h,smul_zero])
  obtain ⟨μ,hμ,hreach⟩ := reach_of_qual S (Vminus d K) (Vplus d K) hqual
  refine ⟨u,S,ε,μ,⟨h0,hl,hr,hprod⟩,he,hμ,hblock,hpow,ha,hS,hreach,?_,e,hspan,hcoords⟩
  exact split (hb'.trans hd) t ht1 u h0 hl τ hτ1 hr (τ : ℂ) habs S ha hS hq heC hpow
    (Lconst t) (Lconst_spec t)

end Ubiquitous
