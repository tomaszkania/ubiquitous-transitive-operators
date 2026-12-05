import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Operators and operator topologies

The ambient operator norm is used for all norm bounds. Weak and strong-star
topologies are specified explicitly to avoid accidentally using the norm topology
for density, category, or closedness.
-/

noncomputable section

namespace Ubiquitous

abbrev Operator (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Every closed invariant complex linear subspace is trivial. -/
def Transitive (T : Operator H) : Prop :=
  ∀ M : Submodule ℂ H, IsClosed (M : Set H) →
    Set.MapsTo T (M : Set H) (M : Set H) → M = ⊥ ∨ M = ⊤

/-- Weak operator topology, pulled back from mathlib's WOT type copy. -/
@[instance_reducible] def weakOperatorTopology (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    TopologicalSpace (Operator H) :=
  TopologicalSpace.induced (fun T : Operator H => ContinuousLinearMapWOT.ofCLM T) inferInstance

/-- The contraction ball with the relative WOT. -/
abbrev WOTBall (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :=
  {T : H →WOT[ℂ] H // ‖T.toCLM‖ ≤ 1}

/-- The set denoted by script N in the paper. -/
def transitiveContractions (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    Set (WOTBall H) := {T | Transitive T.val.toCLM}

/-- The contraction ball, to be equipped with the relative strong operator topology.
It is a separate type so that no other topology on operators can be selected. -/
def SOTBall (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :=
  {T : Operator H // ‖T‖ ≤ 1}

/-- The strong operator topology on the ball: pointwise norm convergence. -/
instance (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] : TopologicalSpace (SOTBall H) :=
  TopologicalSpace.induced (fun T : SOTBall H => ((T.1 : Operator H) : H → H)) inferInstance

/-- The transitive contractions, viewed in the strong operator topology. -/
def transitiveContractionsSOT (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    Set (SOTBall H) := {T | Transitive T.1}

/-- The topology of pointwise norm convergence for the operator and its adjoint. -/
@[instance_reducible] def strongStarTopology (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : TopologicalSpace (Operator H) :=
  TopologicalSpace.induced (fun T : Operator H => ((T : H → H), (T.adjoint : H → H)))
    inferInstance

/-- Non-zero scalar multiples have precisely the same closed invariant subspaces. -/
theorem transitive_smul_iff (T : Operator H) {c : ℂ} (hc : c ≠ 0) :
    Transitive (c • T) ↔ Transitive T := by
  constructor
  · intro ht M hM hi
    apply ht M hM
    intro x hx
    exact M.smul_mem c (hi hx)
  · intro ht M hM hi
    apply ht M hM
    intro x hx
    have h : c • T x ∈ M := hi hx
    simpa [smul_smul, hc] using M.smul_mem c⁻¹ h

end Ubiquitous
