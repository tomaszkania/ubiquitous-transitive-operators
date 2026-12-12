import Ubiquitous.TheoremA
import Ubiquitous.TheoremB
import Ubiquitous.TheoremC
import Ubiquitous.StrongHardness
import Ubiquitous.WOTCompact
import Mathlib.Topology.Baire.Lemmas

/-! # Remaining assertions of the paper

* Section 2 and Proposition 2.2 (`theoremA`): `(B₁, WOT)` is a compact Polish space, so the
  meagre set of transitive contractions has a dense comeagre complement.
* Remark 4.4: Π⁰₃-hardness and failure of Σ⁰₃ in `(B₁, SOT)`.
* The final clause of Theorem 1.1: `B₁ ∩ 𝓜` is WOT-compact and its non-zero
  members are transitive contractions. -/

noncomputable section

open TopologicalSpace MeasureTheory

namespace Ubiquitous

/-- Definitional check: the density claim of Corollary 5.2 is stated for the
strong-star topology on the contraction ball, and not for the norm topology. -/
theorem strongStarDensity_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    Claims.strongStarDensity H ↔
      @Dense {T : Operator H // ‖T‖ ≤ 1}
        (@instTopologicalSpaceSubtype (Operator H) (fun T => ‖T‖ ≤ 1) (strongStarTopology H))
        {T | Transitive T.val} :=
  Iff.rfl

/-- Definitional check: the topology on `SOTBall` is pointwise norm convergence. -/
theorem sotBall_topology (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    (inferInstance : TopologicalSpace (SOTBall H)) =
      TopologicalSpace.induced (fun T : SOTBall H => ((T.1 : Operator H) : H → H))
        (Pi.topologicalSpace (Y := fun _ : H => H)) :=
  rfl

/-- Proposition 2.2 together with the ambient facts from Section 2: the WOT
contraction ball is compact and Polish, the transitive contractions form a
meagre coanalytic set, and their complement is comeagre, dense and analytic. -/
theorem theoremA_polish {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (hinf : ¬FiniteDimensional ℂ H) :
    CompactSpace (WOTBall H) ∧ PolishSpace (WOTBall H) ∧
      IsMeagre (transitiveContractions H) ∧
      (transitiveContractions H)ᶜ ∈ residual (WOTBall H) ∧
      Dense (transitiveContractions H)ᶜ ∧
      AnalyticSet (transitiveContractions H)ᶜ := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  obtain ⟨hm, ha⟩ := theoremA hinf
  exact ⟨inferInstance, inferInstance, hm, hm, dense_of_mem_residual hm, ha⟩

/-- Remark 4.4 from any one transitive operator: hardness in the strong
operator topology. -/
theorem theoremB_sot_of_transitive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hinf : ¬FiniteDimensional ℂ H) (T : Operator H) (hT : Transitive T) :
    Claims.sotHardness H ∧ ¬ IsSigma03 (transitiveContractionsSOT H) := by
  cases subsingleton_or_nontrivial H with
  | inl hs =>
    let := hs
    exact (hinf inferInstance).elim
  | inr hn =>
    let := hn
    obtain ⟨hn3, hh⟩ := transitiveContractionsSOT_descriptive_lower_bound hinf T hT
    exact ⟨fun _ _ _ hb _ hs => hh hb hs, hn3⟩

/-- Remark 4.4 on every separable infinite-dimensional Hilbert space. -/
theorem theoremB_sot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (hinf : ¬FiniteDimensional ℂ H) :
    Claims.sotHardness H ∧ ¬ IsSigma03 (transitiveContractionsSOT H) := by
  obtain ⟨T, ht⟩ := exists_transitive_contraction_on H hinf
  exact theoremB_sot_of_transitive hinf T.val.toCLM ht

/-- The inclusion of the WOT ball into the operators with the WOT is continuous. -/
theorem continuous_wotBall_val {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    @Continuous (WOTBall H) (Operator H) _ (weakOperatorTopology H)
      (fun T => T.val.toCLM) :=
  continuous_induced_rng.2 continuous_subtype_val

/-- The trace on the unit ball of any WOT-closed set of operators is WOT-compact. -/
theorem isCompact_wotBall_of_isClosed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : Set (Operator H)}
    (hM : @IsClosed _ (weakOperatorTopology H) M) :
    IsCompact {T : WOTBall H | T.val.toCLM ∈ M} := by
  let : TopologicalSpace (Operator H) := weakOperatorTopology H
  exact (hM.preimage continuous_wotBall_val).isCompact

/-- Theorem 1.1 with its final clause: the unit ball of the
subspace is WOT-compact, and its non-zero members are transitive contractions. -/
theorem theoremC_ball (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (hinf : ¬FiniteDimensional ℂ H) :
    ∃ M : Submodule ℂ (Operator H),
      @IsClosed _ (weakOperatorTopology H) (M : Set (Operator H)) ∧
      Nonempty ((lp (fun _ : ℕ => ℂ) 2) ≃L[ℂ] M) ∧
      (∀ S ∈ M, ∀ T ∈ M, Commute S T) ∧
      (∀ T ∈ M, spectralRadius ℂ T = 0) ∧
      (∀ T ∈ M, T ≠ 0 → Transitive T) ∧
      IsCompact {T : WOTBall H | T.val.toCLM ∈ M} ∧
      {T : WOTBall H | T.val.toCLM ∈ M ∧ T.val.toCLM ≠ 0} ⊆ transitiveContractions H := by
  obtain ⟨M, hcl, hiso, hcomm, hq, htr⟩ := theoremC H hinf
  exact ⟨M, hcl, hiso, hcomm, hq, htr, isCompact_wotBall_of_isClosed hcl,
    fun T hT => htr _ hT.1 hT.2⟩

end Ubiquitous
