import Ubiquitous.Statements
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Finite tests for relative strong-star density -/
noncomputable section
namespace Ubiquitous
open Filter Set Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Passing all finite tests while keeping the contraction bound gives
density for the actual relative strong-star topology. -/
theorem strongStarDensity_of_finite_tests
    (approx : ∀ (A : Operator H), ‖A‖ ≤ 1 → ∀ (F : Finset H) (ε : ℝ), 0 < ε →
      ∃ S : Operator H, ‖S‖ ≤ 1 ∧ Transitive S ∧ ∀ x ∈ F,
        ‖(S-A) x‖ < ε ∧ ‖(S.adjoint-A.adjoint) x‖ < ε) : Claims.strongStarDensity H := by
  classical
  letI : TopologicalSpace (Operator H) := strongStarTopology H
  intro A
  let rad (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have hrad (n : ℕ) : 0 < rad n := by dsimp [rad]; positivity
  choose S hS htr happrox using fun p : Finset H × ℕ => approx A.val A.property p.1 (rad p.2) (hrad p.2)
  let f (p : Finset H × ℕ) : {T : Operator H // ‖T‖ ≤ 1} := ⟨S p,hS p⟩
  have conv (x : H) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ p in (atTop : Filter (Finset H × ℕ)),
        dist (S p x) (A.val x) < ε ∧ dist ((S p).adjoint x) (A.val.adjoint x) < ε := by
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop (({x} : Finset H),n)] with p hp
    obtain ⟨h1,h2⟩ := happrox p x (hp.1 (Finset.mem_singleton_self x))
    have hr : rad p.2 < ε := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hp.2)) hn
    simpa [dist_eq_norm] using And.intro (h1.trans hr) (h2.trans hr)
  have hlim : Tendsto f atTop (𝓝 A) := by
    apply tendsto_subtype_rng.mpr
    rw [show (𝓝 A.val) = Filter.comap
          (fun T : Operator H => ((T : H → H), (T.adjoint : H → H)))
          (𝓝 ((A.val : H → H), (A.val.adjoint : H → H))) from nhds_induced ..]
    apply tendsto_comap_iff.mpr
    apply Filter.Tendsto.prodMk_nhds
    · apply tendsto_pi_nhds.mpr
      intro x
      exact Metric.tendsto_nhds.mpr fun ε hε => (conv x ε hε).mono fun _ h => h.1
    · apply tendsto_pi_nhds.mpr
      intro x
      exact Metric.tendsto_nhds.mpr fun ε hε => (conv x ε hε).mono fun _ h => h.2
  exact mem_closure_of_tendsto hlim (Eventually.of_forall htr)

end Ubiquitous
