import Ubiquitous.EndpointStrong
import Ubiquitous.CoordinatesLift

/-! # The endpoint projections on the constructed Hilbert space -/

open IspMinimal Filter Topology
noncomputable section
namespace Ubiquitous

namespace StepCoordinates
variable {n : ℕ} {a b : Level} {l : Link n a b} (c : StepCoordinates n a b l)

/-- The orthogonal projection onto the first and last copies of the old level. -/
def endpoint : Operator b.K :=
  c.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Eminus c.d a.K + Eplus c.d a.K).comp c.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem endpoint_norm_le : ‖c.endpoint‖ ≤ 1 := by
  have hn : ‖Eminus c.d a.K + Eplus c.d a.K‖ ≤ 1 := by
    unfold Eminus Eplus
    rw [coord_add]
    apply norm_coord_le
    intro j
    have hz := zero_ne_last (show 1 ≤ c.d by have := c.two_le_d; omega)
    by_cases hj : j = 0
    · subst j
      rw [if_pos rfl,if_neg hz,add_zero]
      exact ContinuousLinearMap.norm_id_le
    · rw [if_neg hj,zero_add]
      split
      · exact ContinuousLinearMap.norm_id_le
      · simp
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖c.repr.symm ((Eminus c.d a.K+Eplus c.d a.K) (c.repr x))‖ ≤ _
  rw [c.repr.symm.norm_map,← c.repr.norm_map x]
  exact (Eminus c.d a.K + Eplus c.d a.K).le_of_opNorm_le hn _

theorem endpoint_fix (x : a.K) : c.endpoint (l.V x) = l.V x := by
  apply c.repr.injective
  change c.repr (c.repr.symm ((Eminus c.d a.K + Eplus c.d a.K) (c.repr (l.V x)))) = _
  rw [c.repr.apply_symm_apply,c.embed_eq]
  ext j
  unfold Eminus Eplus
  rw [coord_add,coord_apply]
  have hz := zero_ne_last (show 1 ≤ c.d by have := c.two_le_d; omega)
  by_cases hj : j=0
  · subst j; simp [hz]
  · by_cases hl : j=Fin.last c.d
    · simp [hj,hl,hz.symm]
    · simp [hj,hl,Vmap_apply_ne hj hl]
end StepCoordinates

end Ubiquitous
