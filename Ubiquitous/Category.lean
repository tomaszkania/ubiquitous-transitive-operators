import Ubiquitous.Parametrisation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.GDelta.Basic

/-! # Orbit witnesses and descriptive complexity

A whole orbit is included in the projection witness. This makes its recurrence a closed
condition even when the operators carry the weak operator topology. -/

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Ubiquitous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nonzero vector orthogonal to the orbit detects failure of transitivity. -/
theorem not_transitive_iff_orbitWitness (T : Operator H) :
    ¬ Transitive T ↔ ∃ x y : H, x ≠ 0 ∧ y ≠ 0 ∧
      ∀ n : ℕ, inner ℂ y ((T ^ n) x) = 0 := by
  classical
  constructor
  · intro hn
    unfold Transitive at hn
    push Not at hn
    obtain ⟨M, hM, hInv, hbot, htop⟩ := hn
    let : CompleteSpace M := hM.completeSpace_coe
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hperp : Mᗮ ≠ ⊥ := fun h => htop (M.orthogonal_eq_bot_iff.mp h)
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
    refine ⟨x, y, hx0, hy0, fun n => M.mem_orthogonal' y |>.mp hy _ ?_⟩
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa [pow_succ'] using hInv ih
  · rintro ⟨x, y, hx, hy, horb⟩ hT
    let M : Submodule ℂ H :=
      { carrier := {z | ∀ n : ℕ, inner ℂ y ((T ^ n) z) = 0}
        zero_mem' := by simp
        add_mem' := by intro a b ha hb n; rw [map_add, inner_add_right, ha n, hb n, zero_add]
        smul_mem' := by intro c a ha n; rw [map_smul, inner_smul_right, ha n, mul_zero] }
    have hclosed : IsClosed (M : Set H) := by
      change IsClosed {z : H | ∀ n : ℕ, inner ℂ y ((T ^ n) z) = 0}
      rw [show {z : H | ∀ n : ℕ, inner ℂ y ((T ^ n) z) = 0} =
        ⋂ n : ℕ, {z : H | inner ℂ y ((T ^ n) z) = 0} by ext; simp]
      exact isClosed_iInter fun n => isClosed_eq (continuous_const.inner (T ^ n).continuous)
        continuous_const
    have hInv : MapsTo T (M : Set H) M := by
      intro z hz n
      simpa [pow_succ] using hz (n + 1)
    rcases hT M hclosed hInv with h | h
    · have hxm : x ∈ M := horb
      exact hx (by simpa [h] using hxm)
    · have hym : y ∈ M := by rw [h]; trivial
      have hzero := hym 0
      exact hy (by simpa using hzero)

omit [CompleteSpace H] in
/-- The equation `T p (x p) = z p` is closed under bounded weak-operator convergence
and norm convergence of both vectors. -/
theorem isClosed_operator_graph_eq {P : Type*} [TopologicalSpace P]
    (T : P → Operator H) (R : ℝ) (hbound : ∀ p, ‖T p‖ ≤ R)
    (hc : ∀ h v : H, Continuous (fun p => inner ℂ v (T p h)))
    {x z : P → H} (hx : Continuous x) (hz : Continuous z) :
    IsClosed {p | T p (x p) = z p} := by
  have hsets : {p | T p (x p) = z p} =
      ⋂ h : H, ⋂ v : H, {p | ‖inner ℂ v (z p) - inner ℂ v (T p h)‖ ≤
        ‖v‖ * (R * ‖x p - h‖)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro he h v
      rw [← he, ← inner_sub_right, ← map_sub]
      exact (norm_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
        (((T p).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound p) (norm_nonneg _)))
        (norm_nonneg _)
    · intro h
      have h0 := h (x p) (z p - T p (x p))
      rw [← inner_sub_right, sub_self, norm_zero, mul_zero, mul_zero] at h0
      have : z p - T p (x p) = 0 := inner_self_eq_zero.mp
        (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
      exact (sub_eq_zero.mp this).symm
  rw [hsets]
  exact isClosed_iInter fun h => isClosed_iInter fun v => isClosed_le
    (((continuous_const.inner hz).sub (hc h v)).norm)
    (continuous_const.mul (continuous_const.mul ((hx.sub continuous_const).norm)))

/-- In a Polish parametrisation with continuous matrix coefficients and a uniform norm bound,
operators having a non-trivial closed invariant subspace form an analytic set. -/
theorem analyticSet_not_transitive {P : Type*} [TopologicalSpace P] [PolishSpace P]
    [SecondCountableTopology H] (T : P → Operator H) (R : ℝ) (hbound : ∀ p, ‖T p‖ ≤ R)
    (hc : ∀ h v : H, Continuous (fun p => inner ℂ v (T p h))) :
    AnalyticSet {p | ¬ Transitive (T p)} := by
  classical
  let W := P × (ℕ → H) × H
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let witness : Set W := {w | w.2.1 0 ≠ 0 ∧ w.2.2 ≠ 0 ∧
    (∀ n, T w.1 (w.2.1 n) = w.2.1 (n + 1)) ∧ ∀ n, inner ℂ w.2.2 (w.2.1 n) = 0}
  have cv (n : ℕ) : Continuous (fun w : W => w.2.1 n) :=
    (continuous_apply n).comp (continuous_fst.comp continuous_snd)
  have cy : Continuous (fun w : W => w.2.2) := continuous_snd.comp continuous_snd
  have cO (n : ℕ) : IsClosed {w : W | T w.1 (w.2.1 n) = w.2.1 (n + 1)} :=
    isClosed_operator_graph_eq (fun w : W => T w.1) R (fun w => hbound w.1)
      (fun h v => (hc h v).comp continuous_fst) (cv n) (cv (n+1))
  have ci (n : ℕ) : IsClosed {w : W | inner ℂ w.2.2 (w.2.1 n) = 0} :=
    isClosed_eq (cy.inner (cv n)) continuous_const
  have hm : MeasurableSet witness := by
    change MeasurableSet {w : W | _ ∧ _ ∧ (∀ n, _) ∧ ∀ n, _}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact ((isClosed_eq (cv 0) continuous_const).isOpen_compl.measurableSet).inter <|
      ((isClosed_eq cy continuous_const).isOpen_compl.measurableSet).inter <|
        (MeasurableSet.iInter (fun n => (cO n).measurableSet)).inter
          (MeasurableSet.iInter (fun n => (ci n).measurableSet))
  have heq : Prod.fst '' witness = {p | ¬ Transitive (T p)} := by
    ext p
    constructor
    · rintro ⟨⟨q, s, y⟩, ⟨hx, hy, hs, ho⟩, rfl⟩
      refine (not_transitive_iff_orbitWitness _).mpr ⟨s 0, y, hx, hy, ?_⟩
      have hn (n : ℕ) : ((T q) ^ n) (s 0) = s n := by
        induction n with
        | zero => simp
        | succ n ih => simpa [pow_succ', ih] using hs n
      intro n
      rw [hn n]
      exact ho n
    · intro h
      obtain ⟨x,y,hx,hy,ho⟩ := (not_transitive_iff_orbitWitness _).mp h
      refine ⟨⟨p, (fun n : ℕ => ((T p) ^ n) x), y⟩, ?_, rfl⟩
      exact ⟨by simpa using hx, hy, fun n => by simp [pow_succ'], ho⟩
  rw [← heq]
  exact hm.analyticSet.image_of_continuous continuous_fst

/-- A continuous Polish parametrisation of the contraction ball suffices to obtain the
coanalytic upper bound in the actual weak operator topology. -/
theorem analyticSet_compl_transitiveContractions_of_parametrisation
    [SecondCountableTopology H] {P : Type*} [TopologicalSpace P] [PolishSpace P]
    (f : P → WOTBall H) (hf : Continuous f) (hs : Function.Surjective f) :
    AnalyticSet (transitiveContractions H)ᶜ := by
  have hw := ContinuousLinearMapWOT.continuous_iff.mp (continuous_subtype_val.comp hf)
  have ha := analyticSet_not_transitive (fun p => (f p).val.toCLM) 1 (fun p => (f p).property) hw
  have heq : f '' {p | ¬ Transitive (f p).val.toCLM} = (transitiveContractions H)ᶜ := by
    ext T
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro ht
      obtain ⟨p, rfl⟩ := hs T
      exact ⟨p, ht, rfl⟩
  exact heq ▸ ha.image_of_continuous hf

/-- The set of transitive contractions is coanalytic in the weak operator topology. -/
theorem analyticSet_compl_transitiveContractions [SecondCountableTopology H] :
    AnalyticSet (transitiveContractions H)ᶜ := by
  obtain ⟨P, t, hp, f, hf, hs, _⟩ := polishParametrisation H
  exact analyticSet_compl_transitiveContractions_of_parametrisation f hf hs

end Ubiquitous
