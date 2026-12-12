import Ubiquitous.SpaceabilityConclusion
import Ubiquitous.SpaceabilityTransport
import Ubiquitous.HilbertBasis
import Ubiquitous.WeakClosurePolicy
import Ubiquitous.HistoryEndpoint
import Ubiquitous.ScheduledEndpoint

/-! # Theorem 1.1 on a separable infinite-dimensional complex Hilbert space

The endpoint estimates, the normalised model powers and the word
coordinates are all taken on the same realised history tower. -/

noncomputable section

open IspMinimal Polynomial Filter Topology TopologicalSpace

namespace Ubiquitous
namespace HistoryPolicy

variable (P : HistoryPolicy) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {J : ∀ n, P.tower.K n →ₗᵢ[ℂ] H} (hJ : IsEmbed P.tower.V J)

/-- The old operators in the endpoint tests converge in operator norm. -/
theorem oldOperator_tendsto (T : Operator H)
    (hnear : ∀ n, ‖T-P.amplifications.hat hJ n (P.level n).T‖ ≤ 2*(P.level (n+1)).τ) :
    Tendsto (P.oldOperator hJ) atTop (𝓝 T) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  apply squeeze_zero' (g := fun n : ℕ => 2*(1/2:ℝ)^n)
    (Eventually.of_forall fun _ => dist_nonneg) _ (by simpa using hlim.const_mul 2)
  apply Eventually.of_forall
  intro n
  rw [dist_comm,dist_eq_norm]
  have hτ : (P.level (n+1)).τ ≤ (1/2:ℝ)^n :=
    (P.tower.τ_half n).trans ((half_le_self (P.tower.τ_pos n).le).trans (P.tower.τ_le_pow n))
  exact (hnear n).trans (mul_le_mul_of_nonneg_left hτ (by norm_num))

end HistoryPolicy

namespace Spaceability.Scheduled
open TensorWords

private theorem error_series :
    HasSum (fun i : ℕ => (1/2:ℝ)^(i+4)) (1/8:ℝ) := by
  rw [show (1/8:ℝ) = 2*(1/2:ℝ)^4 by norm_num]
  simpa only [pow_add] using hasSum_geometric_two.mul_right ((1/2:ℝ)^4)

/-- The scheduled construction on the canonical complex Hilbert space. -/
theorem spaceability_l2 : Claims.spaceability ℓ2 := by
  let P := policy
  obtain ⟨J,hJ⟩ := exists_embed P.tower.K P.tower.V P.tower.rank_lt
  obtain ⟨T,hT,_,htr,hnear⟩ := norm_tracked_limit P.tower J hJ P.amplifications
    (fun n => (P.coordinates n).diagonal_close)
  let S (n : ℕ) : Operator ℓ2 := P.amplifications.hat hJ n (L n).T
  have hS (n : ℕ) : ‖S n‖ ≤ 1 :=
    (P.amplifications.norm_hat hJ n (L n).T).le.trans (P.tower.norm_T_le_one n)
  have hnil (n : ℕ) : (S n)^(L n).q = 0 := by
    let F := P.amplifications.hatHom P.algebraAmplifications hJ n
    exact (map_pow F (P.tower.T n) (L n).q).symm.trans
      ((congrArg F (L n).block.pow_eq_zero).trans (map_zero F))
  let A := policyModel P hJ
  have heq (i : ℕ) : aeval (S (i+1)) (powerPolynomial i) = A i := by
    have hlocal : aeval (L (i+1)).T (powerPolynomial i) = levelTop (L (i+1)) :=
      powerPolynomial_apply (L (i+1)).T i
    exact (P.amplifications.hat_aeval P.algebraAmplifications hJ (i+1) (P.tower.T (i+1))
      (powerPolynomial i)).symm.trans (congrArg (P.amplifications.hat hJ (i+1)) hlocal)
  let e (i : ℕ) : ℝ := (1/2:ℝ)^(i+4)
  have hpert (i : ℕ) : ‖aeval T (powerPolynomial i) - A i‖ ≤ e i := by
    rw [← heq]
    exact analytic_term_bound T S hT hS hnear i
  obtain ⟨hρ,_,hprod⟩ := analytic_inputs T S hT hS hnil hnear
  exact spaceability_of_finite_estimates T htr hρ powerPolynomial powerPolynomial_coeff_zero A
    (P.oldOperator hJ) (P.endpointProjection hJ) (P.oldOperator_tendsto hJ T hnear)
    (P.endpointProjection_tendsto hJ) (P.endpointProjection_norm hJ)
    (policyModel_bounds P hJ) e error_series.summable error_series.tsum_eq.le hpert
    (WeakClosure.policy_coordinate_pairs P hJ)
    (WeakClosure.policy_finite_evaluation_tails P hJ _ e error_series.summable hpert)
    Γ (fun n => zero_lt_one.trans_le (Γ_one_le n)) hprod (scheduled_endpoint_tests hJ T hT hnear)

end Spaceability.Scheduled

/-- The commuting Hilbertian subspace is WOT-closed in the entire algebra.
Its operators are quasinilpotent and every nonzero member is transitive. -/
theorem theoremC (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (hinf : ¬FiniteDimensional ℂ H) :
    Claims.spaceability H := by
  obtain ⟨u⟩ := exists_equiv_l2 H hinf
  exact spaceability_of_unitary_equiv u.symm Spaceability.Scheduled.spaceability_l2

end Ubiquitous
