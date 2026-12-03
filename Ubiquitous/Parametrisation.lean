import Ubiquitous.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # A Polish parametrisation of the contraction ball

A 1-Lipschitz map on a countable dense subset extends to the Hilbert space.
Evaluation of the extension at any fixed vector is continuous for pointwise
convergence of the original data. Linearity is a closed condition on the data.
-/

open Set Topology
noncomputable section
namespace Ubiquitous

private abbrev LipData {H : Type*} [MetricSpace H] (D : Set H) :=
  {f : D → H // LipschitzWith 1 f}

private theorem continuous_eval_extension {H : Type*} [MetricSpace H] [CompleteSpace H]
    {D : Set H} (hd : Dense D) (x : H) :
    Continuous (fun f : LipData D => hd.extend f.val x) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨r, hr, hru⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  obtain ⟨z, hzr, hzD⟩ := Metric.dense_iff.mp hd x r hr
  let z' : D := ⟨z, hzD⟩
  refine ⟨fun f => f.val z', (continuous_apply z').comp continuous_subtype_val, ?_⟩
  intro f
  apply hru
  change dist (hd.extend f.val x) (f.val z') < r
  rw [← hd.extend_eq f.property.continuous z']
  have h := (hd.lipschitzWith_extend f.property).dist_le_mul x z
  exact (by simpa using h : dist (hd.extend f.val x) (hd.extend f.val z) ≤ dist x z).trans_lt
    (by simpa [Metric.mem_ball, dist_comm] using hzr)

universe u

/-- A Polish parameter space surjects continuously onto the WOT contraction ball.
In fact evaluation at each fixed vector is norm-continuous on the parameter space. -/
theorem polishParametrisation (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SecondCountableTopology H] :
    ∃ (P : Type u) (t : TopologicalSpace P) (_ : @PolishSpace P t) (f : P → WOTBall H),
      Continuous f ∧ Function.Surjective f ∧
        ∀ x : H, Continuous (fun p => (f p).val.toCLM x) := by
  classical
  obtain ⟨D, hcount, hd⟩ := TopologicalSpace.exists_countable_dense H
  let : Countable D := hcount.to_subtype
  let : PolishSpace (LipData D) := (isClosed_setOfPred_lipschitzWith (α := D) (β := H) 1).polishSpace
  let E (f : LipData D) := hd.extend f.val
  have he (x : H) : Continuous (fun f : LipData D => E f x) := continuous_eval_extension hd x
  let L : Set (LipData D) := {f | (∀ x y, E f (x+y) = E f x + E f y) ∧
    ∀ (c : ℂ) x, E f (c • x) = c • E f x}
  have hL : IsClosed L := by
    change IsClosed ({f | ∀ x y, E f (x + y) = E f x + E f y} ∩
      {f | ∀ (c : ℂ) x, E f (c • x) = c • E f x})
    simp only [Set.ofPred_forall]
    exact (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (he _) ((he x).add (he y))).inter
      (isClosed_iInter fun c => isClosed_iInter fun x => isClosed_eq (he _) ((he x).const_smul c))
  let : PolishSpace L := hL.polishSpace
  let op (p : L) : Operator H :=
    { toLinearMap := { toFun := E p.val, map_add' := p.property.1,
                       map_smul' := p.property.2 }
      cont := (hd.lipschitzWith_extend p.val.property).continuous }
  have hop (p : L) : ‖op p‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_of_lipschitz (K := 1) (hd.lipschitzWith_extend p.val.property)
  let param (p : L) : WOTBall H := ⟨ContinuousLinearMapWOT.ofCLM (op p), hop p⟩
  have hnorm (x : H) : Continuous (fun p : L => (param p).val.toCLM x) :=
    (he x).comp continuous_subtype_val
  refine ⟨L, inferInstance, inferInstance, param, ?_, ?_, hnorm⟩
  · apply Continuous.subtype_mk
    apply ContinuousLinearMapWOT.continuous_iff.mpr
    intro x y
    exact continuous_const.inner (hnorm x)
  · rintro ⟨T, hT⟩
    let d : LipData D := ⟨fun z => T.toCLM z.val,
      by
        intro a b
        exact ContinuousLinearMap.lipschitzWith_of_opNorm_le (K := 1) hT a.val b.val⟩
    have hE : E d = (T.toCLM : H → H) := hd.extend_unique (fun _ => rfl) T.toCLM.continuous
    have hmem : d ∈ L := by
      change (∀ x y, E d (x+y) = E d x + E d y) ∧ ∀ (c : ℂ) x, E d (c • x) = c • E d x
      rw [hE]
      exact ⟨map_add _, map_smul _⟩
    refine ⟨⟨d,hmem⟩, Subtype.ext ?_⟩
    apply ContinuousLinearMapWOT.toCLM_injective
    ext x
    exact congrFun hE x

end Ubiquitous
