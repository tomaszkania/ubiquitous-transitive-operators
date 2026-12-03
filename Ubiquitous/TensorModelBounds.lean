import Ubiquitous.TensorStageBounds
import Ubiquitous.CoordinatesLift
import Ubiquitous.SpaceabilityStep

/-! # Bounds for the model family on the chosen tower -/

open IspMinimal
noncomputable section
namespace Ubiquitous.Spaceability.TensorWords

/-- The normalised highest nonzero power on a finite level, including level zero. -/
def levelTop (a : Level) : Operator a.K := (‖a.T^(a.q-1)‖ : ℂ)⁻¹ • (a.T^(a.q-1))

theorem levelTop_base : levelTop baseLevel = 1 := by
  change ((‖(0 : Operator ℂ) ^ (1-1 : ℕ)‖ : ℝ) : ℂ)⁻¹ • (0 : Operator ℂ) ^ (1-1 : ℕ) = 1
  simp

section Family
variable {F : ℕ → Level} {l : ∀ n, Link n (F n) (F (n+1))}
    (c : ∀ n, StepCoordinates n (F n) (F (n+1)) (l n))
    (base : (F 0).K ≃ₗᵢ[ℂ] ℂ) (D : Ampliations (fun n => (l n).V))

/-- The charts and estimates use only the recorded coordinates at each stage. -/
def familyChart (n : ℕ) := stageChart (fun j => (F j).K) (fun j => (c j).d) base (fun j => (c j).repr) n

theorem familyChart_iter_top (h0 : levelTop (F 0) = 1)
    (hup : ∀ n A, D.up n A = (c n).diagonal A) {b n : ℕ} (h : b ≤ n) (x : (F n).K) :
    familyChart c base n (D.iter h (levelTop (F b)) x) =
      Words.unit (firstWord (fun j => (c j).d) n) (lastWord (fun j => (c j).d) n) b
        (familyChart c base n x) := by
  apply iter_corner_word (fun j => (c j).d) base (fun j => (c j).repr) D (fun j => levelTop (F j))
  · exact h0
  · exact fun j y => selected_normalised_top_power (c j) y
  · intro j B y
    rw [hup]
    exact (c j).repr.apply_symm_apply _

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : ∀ n, (F n).K →ₗᵢ[ℂ] H} (hJ : IsEmbed (fun n => (l n).V) J)

def familyModel (i : ℕ) : Operator H := D.hat hJ (i+1) (levelTop (F (i+1)))

include base in
theorem familyModel_bounds (h0 : levelTop (F 0) = 1)
    (hup : ∀ n A, D.up n A = (c n).diagonal A) (a : ℕ → ℂ) (s : Finset ℕ) :
    coefficientNorm a s ≤ ‖∑ i ∈ s, a i • familyModel (F := F) (l := l) D hJ i‖ ∧
      ‖∑ i ∈ s, a i • familyModel (F := F) (l := l) D hJ i‖ ≤ 2*coefficientNorm a s := by
  apply model_bounds_of_corner_coordinates (fun j => (c j).d) base (fun j => (c j).repr) D
    (fun j => levelTop (F j)) hJ _ h0 _ _ a s
  · intro j; exact (Nat.le_add_right 1 1).trans (c j).two_le_d
  · exact fun j y => selected_normalised_top_power (c j) y
  · intro j B y
    rw [hup]
    exact (c j).repr.apply_symm_apply _

end Family

variable (cap : ℕ → Level → ℝ) (hc : ∀ n a, 0 < cap n a)
    (m : ℕ → Level → ℕ) (hm : ∀ n a, 0 < m n a)

local notation "L" => chosenLevel cap hc m hm
local notation "C" => chosenCoordinates cap hc m hm
local notation "D" => chosenAmpliations cap hc m hm

def chosenChart (n : ℕ) := familyChart C (LinearIsometryEquiv.refl ℂ ℂ) n

theorem chosenChart_iter_top {b n : ℕ} (h : b ≤ n) (x : (L n).K) :
    chosenChart cap hc m hm n ((D).iter h (levelTop (L b)) x) =
      Words.unit (firstWord (fun j => (C j).d) n) (lastWord (fun j => (C j).d) n) b
        (chosenChart cap hc m hm n x) :=
  familyChart_iter_top C (LinearIsometryEquiv.refl ℂ ℂ) D levelTop_base (fun _ _ => rfl) h x

def chosenModel (cap : ℕ → Level → ℝ) (hc : ∀ n a, 0 < cap n a)
    (m : ℕ → Level → ℕ) (hm : ∀ n a, 0 < m n a)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : ∀ n, (chosenLevel cap hc m hm n).K →ₗᵢ[ℂ] H}
    (hJ : IsEmbed (controlledTower cap hc m hm).V J) (i : ℕ) : Operator H :=
  (chosenAmpliations cap hc m hm).hat hJ (i+1) (levelTop (chosenLevel cap hc m hm (i+1)))

theorem chosenModel_bounds (cap : ℕ → Level → ℝ) (hc : ∀ n a, 0 < cap n a)
    (m : ℕ → Level → ℕ) (hm : ∀ n a, 0 < m n a)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : ∀ n, (chosenLevel cap hc m hm n).K →ₗᵢ[ℂ] H}
    (hJ : IsEmbed (controlledTower cap hc m hm).V J) (a : ℕ → ℂ) (s : Finset ℕ) :
    coefficientNorm a s ≤ ‖∑ i ∈ s, a i • chosenModel cap hc m hm hJ i‖ ∧
      ‖∑ i ∈ s, a i • chosenModel cap hc m hm hJ i‖ ≤ 2*coefficientNorm a s :=
  familyModel_bounds (chosenCoordinates cap hc m hm) (LinearIsometryEquiv.refl ℂ ℂ)
    (chosenAmpliations cap hc m hm) (J := J) hJ levelTop_base (fun _ _ => rfl) a s

end Ubiquitous.Spaceability.TensorWords
