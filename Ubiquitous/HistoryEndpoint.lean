import Ubiquitous.HistoryAmpliation

/-! # Strong convergence of the selected endpoint projections -/

open IspMinimal Filter Topology
noncomputable section
namespace Ubiquitous.HistoryPolicy
variable (P : HistoryPolicy) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {J : ∀ n, P.tower.K n →ₗᵢ[ℂ] H} (hJ : IsEmbed P.tower.V J)

theorem endpointProjection_norm (n : ℕ) : ‖P.endpointProjection hJ n‖ ≤ 1 := by
  cases n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n =>
    change ‖P.amplifications.hat hJ (n+1) (P.coordinates n).endpoint‖ ≤ 1
    exact (P.amplifications.norm_hat hJ (n+1) (P.coordinates n).endpoint).le.trans (P.coordinates n).endpoint_norm_le

theorem endpointProjection_tendsto (x : H) :
    Tendsto (fun n => P.endpointProjection hJ n x) atTop (𝓝 x) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply strong_identity_of_fixed_stages (fun n => J n) hJ.dense
    (fun n => P.endpointProjection hJ (n+1)) (fun n => P.endpointProjection_norm hJ (n+1)) _ x
  intro n v
  let A := (P.coordinates n).endpoint
  let w := (P.link n).V v
  have ha := P.amplifications.hat_action hJ A (Nat.le_refl (n+1)) w
  have hb := P.amplifications.iter_same (n+1) A
  calc P.endpointProjection hJ (n+1) (J n v) =
       P.endpointProjection hJ (n+1) (J (n+1) w) :=
         congrArg (P.endpointProjection hJ (n+1)) (hJ.comp n v).symm
       _ = J (n+1) (P.amplifications.iter (Nat.le_refl (n+1)) A w) := ha
       _ = J (n+1) (A w) := congrArg (fun B : Operator (P.tower.K (n+1)) => J (n+1) (B w)) hb
       _ = J (n+1) w := congrArg (J (n+1)) ((P.coordinates n).endpoint_fix v)
       _ = J n v := hJ.comp n v

end Ubiquitous.HistoryPolicy
