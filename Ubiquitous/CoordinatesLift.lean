import Ubiquitous.AdaptiveTower
import Ubiquitous.AmpliationLimit

/-! # Ampliations and norm tracking for the selected block construction -/

open IspMinimal
noncomputable section
namespace Ubiquitous
namespace StepCoordinates

variable {n : ℕ} {a b : Level} {l : Link n a b} (c : StepCoordinates n a b l)

def diagonal (A : Operator a.K) : Operator b.K :=
  c.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lift c.d A).comp c.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem diagonal_zero : c.diagonal 0 = 0 := by
  ext x
  change c.repr.symm (lift c.d 0 (c.repr x)) = 0
  rw [lift_zero]
  simp

theorem diagonal_dist (A B : Operator a.K) : ‖c.diagonal A-c.diagonal B‖ ≤ ‖A-B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖c.repr.symm (lift c.d A (c.repr x))-c.repr.symm (lift c.d B (c.repr x))‖ ≤ _
  rw [← map_sub,c.repr.symm.norm_map]
  change ‖(lift c.d A - lift c.d B) (c.repr x)‖ ≤ _
  rw [← lift_sub,← c.repr.norm_map x]
  exact (lift c.d (A-B)).le_of_opNorm_le (norm_lift_le _) _

theorem diagonal_embed (A : Operator a.K) (v : a.K) :
    c.diagonal A (l.V v) = l.V (A v) := by
  apply c.repr.injective
  change c.repr (c.repr.symm (lift c.d A (c.repr (l.V v)))) = c.repr (l.V (A v))
  rw [c.repr.apply_symm_apply,c.embed_eq,c.embed_eq,lift_Vmap]

theorem diagonal_close : ‖b.T-c.diagonal a.T‖ ≤ b.τ := by
  apply ContinuousLinearMap.opNorm_le_bound _ b.τ_pos.le
  intro x
  change ‖b.T x-c.repr.symm (lift c.d a.T (c.repr x))‖ ≤ _
  rw [← c.repr.norm_map, map_sub,c.operator_eq,c.repr.apply_symm_apply,← c.repr.norm_map x]
  exact (c.S-lift c.d a.T).le_of_opNorm_le c.dist_le _

end StepCoordinates

variable (cap : ℕ → Level → ℝ) (hc : ∀ n a, 0 < cap n a)
  (m : ℕ → Level → ℕ) (hm : ∀ n a, 0 < m n a)

/-- The selected tower carries the diagonal maps on all operators. -/
def chosenAmpliations : Ampliations (controlledTower cap hc m hm).V where
  up n := (chosenCoordinates cap hc m hm n).diagonal
  zero_eq n := (chosenCoordinates cap hc m hm n).diagonal_zero
  dist_le n := (chosenCoordinates cap hc m hm n).diagonal_dist
  intertwine n := (chosenCoordinates cap hc m hm n).diagonal_embed

/-- Transitivity and global operator-norm tracking on the same realised tower. -/
theorem controlled_norm_limit :
    let a := controlledTower cap hc m hm
    let L := chosenAmpliations cap hc m hm
    ∃ (J : ∀ n, a.K n →ₗᵢ[ℂ] ℓ2) (hJ : IsEmbed a.V J) (T : Operator ℓ2),
      ‖T‖ ≤ 1 ∧ a.IsLimit J T ∧ Transitive T ∧
        ∀ n, ‖T-L.hat hJ n (a.T n)‖ ≤ 2*a.τ (n+1) := by
  let a := controlledTower cap hc m hm
  obtain ⟨J,hJ⟩ := exists_embed a.K a.V a.rank_lt
  exact ⟨J,hJ,norm_tracked_limit a J hJ (chosenAmpliations cap hc m hm)
    (fun n => (chosenCoordinates cap hc m hm n).diagonal_close)⟩

end Ubiquitous
