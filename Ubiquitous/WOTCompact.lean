import Ubiquitous.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.Polish

/-! # The contraction ball is compact in the weak operator topology

Section 2 of the paper: the matrix coefficients identify `B₁` with a closed
subset of a product of compact discs, so `(B₁, WOT)` is compact; for
separable `H` countably many coefficients separate points, so the ball is
moreover Polish. Consequently the ball is a Baire space and the meagre set
of Proposition 2.2 is a genuinely small subset of a non-meagre space. -/

noncomputable section

open Set Topology TopologicalSpace
open scoped InnerProductSpace ComplexConjugate

namespace Ubiquitous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- Sesquilinear forms bounded by the product of the norms. The value at
`(x, y)` stands for the matrix coefficient `⟪y, T x⟫`. -/
def contractionForms : Set (H × H → ℂ) :=
  {f | (∀ p : H × H, ‖f p‖ ≤ ‖p.1‖ * ‖p.2‖) ∧
    (∀ x x' y : H, f (x + x', y) = f (x, y) + f (x', y)) ∧
    (∀ (c : ℂ) (x y : H), f (c • x, y) = c * f (x, y)) ∧
    (∀ x y y' : H, f (x, y + y') = f (x, y) + f (x, y')) ∧
    (∀ (c : ℂ) (x y : H), f (x, c • y) = conj c * f (x, y))}

omit [CompleteSpace H] in
theorem isCompact_contractionForms : IsCompact (contractionForms H) := by
  have hK : IsCompact (Set.pi univ fun p : H × H => Metric.closedBall (0 : ℂ) (‖p.1‖ * ‖p.2‖)) :=
    isCompact_univ_pi fun p => isCompact_closedBall _ _
  refine hK.of_isClosed_subset ?_ ?_
  · have hev (p : H × H) : Continuous fun f : H × H → ℂ => f p := continuous_apply p
    simp only [contractionForms, ofPred_and, ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun p => ?_) (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_)))
    · exact isClosed_le (continuous_norm.comp (hev p)) continuous_const
    · exact isClosed_iInter fun x => isClosed_iInter fun x' => isClosed_iInter fun y =>
        isClosed_eq (hev _) ((hev _).add (hev _))
    · exact isClosed_iInter fun c => isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_eq (hev _) (continuous_const.mul (hev _))
    · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun y' =>
        isClosed_eq (hev _) ((hev _).add (hev _))
    · exact isClosed_iInter fun c => isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_eq (hev _) (continuous_const.mul (hev _))
  · intro f hf p _
    simpa only [Metric.mem_closedBall, dist_zero_right] using hf.1 p

/-- The bounded form `(x, y) ↦ conj (f (x, y))`, conjugate-linear in `x`. -/
def formOf (f : H × H → ℂ) (hf : f ∈ contractionForms H) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => conj (f (x, y)))
    (fun x x' y => by simp only [hf.2.1, map_add])
    (fun c x y => by simp only [hf.2.2.1, map_mul, smul_eq_mul])
    (fun x y y' => by simp only [hf.2.2.2.1, map_add])
    (fun c x y => by
      simp only [hf.2.2.2.2, map_mul, Complex.conj_conj, RingHom.id_apply, smul_eq_mul])).mkContinuous₂ 1
    (fun x y => by
      simpa only [LinearMap.mk₂'ₛₗ_apply, Complex.norm_conj, one_mul] using hf.1 (x, y))

/-- The operator whose matrix coefficients are prescribed by an element of
`contractionForms`. -/
def operatorOfForm (f : H × H → ℂ) (hf : f ∈ contractionForms H) : Operator H :=
  InnerProductSpace.continuousLinearMapOfBilin (formOf f hf)

theorem inner_operatorOfForm (f : H × H → ℂ) (hf : f ∈ contractionForms H) (x y : H) :
    ⟪y, operatorOfForm f hf x⟫_ℂ = f (x, y) := by
  rw [← inner_conj_symm, operatorOfForm, InnerProductSpace.continuousLinearMapOfBilin_apply]
  simp [formOf]

theorem norm_operatorOfForm_le (f : H × H → ℂ) (hf : f ∈ contractionForms H) :
    ‖operatorOfForm f hf‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  set v := operatorOfForm f hf x
  have hsq : ‖v‖ * ‖v‖ ≤ ‖x‖ * ‖v‖ := by
    calc ‖v‖ * ‖v‖ = ‖⟪v, v⟫_ℂ‖ := by
            rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ), inner_self_re_eq_norm]
      _ = ‖f (x, v)‖ := by rw [inner_operatorOfForm]
      _ ≤ ‖x‖ * ‖v‖ := hf.1 (x, v)
  rcases (norm_nonneg v).eq_or_lt with h | h
  · rw [← h, one_mul]; exact norm_nonneg x
  · rw [one_mul]; exact le_of_mul_le_mul_right hsq h

omit [CompleteSpace H] in
/-- The matrix coefficients of a contraction form an element of `contractionForms`. -/
theorem coefficients_mem_contractionForms (T : Operator H) (hT : ‖T‖ ≤ 1) :
    (fun p : H × H => ⟪p.2, T p.1⟫_ℂ) ∈ contractionForms H := by
  refine ⟨fun p => ?_, fun x x' y => ?_, fun c x y => ?_, fun x y y' => ?_, fun c x y => ?_⟩
  · calc ‖⟪p.2, T p.1⟫_ℂ‖ ≤ ‖p.2‖ * ‖T p.1‖ := norm_inner_le_norm _ _
      _ ≤ ‖p.2‖ * ‖p.1‖ := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact (T.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg p.1))
      _ = ‖p.1‖ * ‖p.2‖ := mul_comm _ _
  · simp only [map_add, inner_add_right]
  · simp only [map_smul, inner_smul_right]
  · simp only [inner_add_left]
  · simp only [inner_smul_left]

/-- The map from bounded forms onto the WOT contraction ball. -/
def ballOfForm (f : contractionForms H) : WOTBall H :=
  ⟨ContinuousLinearMapWOT.ofCLM (operatorOfForm f.1 f.2), norm_operatorOfForm_le f.1 f.2⟩

theorem continuous_ballOfForm : Continuous (ballOfForm (H := H)) := by
  apply Continuous.subtype_mk
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro x y
  change Continuous fun f : contractionForms H => ⟪y, operatorOfForm f.1 f.2 x⟫_ℂ
  simp only [inner_operatorOfForm]
  exact (continuous_apply (x, y)).comp continuous_subtype_val

theorem surjective_ballOfForm : Function.Surjective (ballOfForm (H := H)) := by
  rintro ⟨T, hT⟩
  refine ⟨⟨_, coefficients_mem_contractionForms T.toCLM hT⟩, Subtype.ext ?_⟩
  apply ContinuousLinearMapWOT.ext_inner
  intro x y
  change ⟪y, operatorOfForm _ _ x⟫_ℂ = ⟪y, T.toCLM x⟫_ℂ
  rw [inner_operatorOfForm]

/-- Section 2: the contraction ball is compact in the weak operator topology. -/
instance compactSpace_wotBall : CompactSpace (WOTBall H) :=
  haveI := isCompact_iff_compactSpace.mp (isCompact_contractionForms (H := H))
  surjective_ballOfForm.compactSpace continuous_ballOfForm

/-- The relative weak operator topology on the ball is Hausdorff. -/
instance t2Space_wotBall : T2Space (WOTBall H) := inferInstance

/-- Compact Hausdorff spaces satisfy the Baire category theorem. -/
instance baireSpace_wotBall : BaireSpace (WOTBall H) := inferInstance

/-- The matrix coefficients `T ↦ ⟪y, T x⟫` are continuous on the WOT ball. -/
theorem continuous_wotBall_coeff (x y : H) :
    Continuous fun T : WOTBall H => ⟪y, T.val.toCLM x⟫_ℂ :=
  (ContinuousLinearMapWOT.continuous_iff.mp continuous_id x y).comp continuous_subtype_val

/-- Section 2: for separable `H`, the contraction ball with the WOT is a
compact Polish space. -/
instance polishSpace_wotBall [SeparableSpace H] : PolishSpace (WOTBall H) := by
  obtain ⟨d, hd⟩ := exists_dense_seq H
  let F : WOTBall H → (ℕ × ℕ → ℂ) := fun T p => ⟪d p.2, T.val.toCLM (d p.1)⟫_ℂ
  have hF : Continuous F := continuous_pi fun p => continuous_wotBall_coeff (d p.1) (d p.2)
  have hinj : Function.Injective F := by
    intro S T hST
    have hcoeff (i j : ℕ) : ⟪d j, S.val.toCLM (d i)⟫_ℂ = ⟪d j, T.val.toCLM (d i)⟫_ℂ :=
      congrFun hST (i, j)
    have hdi (i : ℕ) : S.val.toCLM (d i) = T.val.toCLM (d i) := by
      have hfun : (fun y => ⟪y, S.val.toCLM (d i)⟫_ℂ) = fun y => ⟪y, T.val.toCLM (d i)⟫_ℂ :=
        hd.equalizer (by fun_prop) (by fun_prop) (funext fun j => hcoeff i j)
      exact ext_inner_left ℂ fun y => congrFun hfun y
    have hall : (S.val.toCLM : H → H) = T.val.toCLM :=
      hd.equalizer S.val.toCLM.continuous T.val.toCLM.continuous (funext hdi)
    apply Subtype.ext
    apply ContinuousLinearMapWOT.ext_inner
    intro x y
    change ⟪y, S.val.toCLM x⟫_ℂ = ⟪y, T.val.toCLM x⟫_ℂ
    rw [congrFun hall x]
  exact (hF.isClosedEmbedding hinj).polishSpace

end Ubiquitous
