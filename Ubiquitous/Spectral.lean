import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A spectral-radius estimate from small powers -/
noncomputable section
namespace Ubiquitous

/-- It suffices to control one positive power for each positive tolerance.
The exponents may depend without restriction on the tolerance. -/
theorem spectralRadius_zero_of_small_powers {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] (T : A)
    (h : ∀ r : ℝ, 0 < r → ∃ k : ℕ, 0 < k ∧ ‖T ^ k‖ ≤ r ^ k) :
    spectralRadius ℂ T = 0 := by
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm _ zero_le
  apply iSup₂_le
  intro z hz
  have heq : z = 0 := by
    by_contra hn
    have hz0 := norm_pos_iff.mpr hn
    obtain ⟨k,hk,hpow⟩ := h (‖z‖ / 2) (half_pos hz0)
    have hle := (spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow T k hz)).trans hpow
    rw [norm_pow] at hle
    have hbad := (pow_le_pow_iff_left₀ (norm_nonneg z) (half_pos hz0).le hk.ne').mp hle
    exact (not_le_of_gt (half_lt_self hz0)) hbad
  simp [heq]

end Ubiquitous
