import Ubiquitous.TensorModelBounds
import Ubiquitous.HistoryAmpliation

/-! # Tensor charts and model bounds for the history-dependent tower -/

open IspMinimal
noncomputable section
namespace Ubiquitous.Spaceability.TensorWords

variable (P : HistoryPolicy)

/-- The tensor-word chart on the level actually selected by the history policy. -/
def policyChart (n : ℕ) := familyChart P.coordinates (LinearIsometryEquiv.refl ℂ ℂ) n

/-- An old normalised top power acts by replacing its birth-level prefix. -/
theorem policyChart_iter_top {b n : ℕ} (h : b ≤ n) (x : (P.level n).K) :
    policyChart P n (P.amplifications.iter h (levelTop (P.level b)) x) =
      Words.unit (firstWord (fun j => (P.coordinates j).d) n) (lastWord (fun j => (P.coordinates j).d) n) b
        (policyChart P n x) :=
  familyChart_iter_top P.coordinates (LinearIsometryEquiv.refl ℂ ℂ) P.amplifications
    levelTop_base (fun _ _ => rfl) h x

/-- The operators indexed as in the main construction, starting at the first positive level. -/
def policyModel (P : HistoryPolicy) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {J : ∀ n, (P.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed P.tower.V J)
    (i : ℕ) : Operator H := P.amplifications.hat hJ (i+1) (levelTop (P.level (i+1)))

theorem policyModel_bounds (P : HistoryPolicy) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {J : ∀ n, (P.level n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed P.tower.V J)
    (a : ℕ → ℂ) (s : Finset ℕ) :
    coefficientNorm a s ≤ ‖∑ i ∈ s, a i • policyModel P hJ i‖ ∧
      ‖∑ i ∈ s, a i • policyModel P hJ i‖ ≤ 2*coefficientNorm a s :=
  familyModel_bounds P.coordinates (LinearIsometryEquiv.refl ℂ ℂ) P.amplifications (J := J) hJ
    levelTop_base (fun _ _ => rfl) a s

end Ubiquitous.Spaceability.TensorWords
