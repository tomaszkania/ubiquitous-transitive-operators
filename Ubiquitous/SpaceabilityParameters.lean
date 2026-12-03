import Ubiquitous.SpaceabilityUniform
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # The finite compact coefficient families in the interpolation step -/

noncomputable section

namespace Ubiquitous.Spaceability

open Set Polynomial
open scoped Polynomial

/-- All prefix coefficients are bounded by one and the first coefficient
retained by interpolation has modulus at least the prescribed positive number. -/
def coefficientParameters {N : ℕ} (j : Fin N) (ρ : ℝ) : Set (Fin N → ℂ) :=
  {a | (∀ i, ‖a i‖ ≤ 1) ∧ (∀ i, i<j → a i=0) ∧ ρ ≤ ‖a j‖}

theorem isCompact_coefficientParameters {N : ℕ} (j : Fin N) (ρ : ℝ) :
    IsCompact (coefficientParameters j ρ) := by
  let balls : Set (Fin N → ℂ) := {a | ∀ i, ‖a i‖ ≤ 1}
  have hb : IsCompact balls := by
    simpa [balls, Metric.mem_closedBall, dist_zero_right] using
      (isCompact_pi_infinite (fun _ : Fin N => isCompact_closedBall (0:ℂ) 1))
  have hz : IsClosed {a : Fin N → ℂ | ∀ i, i<j → a i=0} := by
    have he : {a : Fin N → ℂ | ∀ i, i<j → a i=0} =
        ⋂ i ∈ {i : Fin N | i<j}, {a : Fin N → ℂ | a i=0} := by ext a; simp
    rw [he]
    exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const
  have hp : IsClosed {a : Fin N → ℂ | ρ ≤ ‖a j‖} := isClosed_le continuous_const (continuous_apply j).norm
  exact hb.inter_right (hz.inter hp)

/-- The polynomial remaining after dividing out the lowest nonzero power. -/
def shiftedPrefix {N : ℕ} (m : Fin N → ℕ) (c : Fin N → ℂ) (j : Fin N)
    (a : Fin N → ℂ) : ℂ[X] :=
  ∑ i : Fin N, if j ≤ i then monomial (m i-m j) (a i/c i) else 0

theorem shiftedPrefix_continuous {N : ℕ} (m : Fin N → ℕ) (c : Fin N → ℂ) (j : Fin N)
    (s : Set (Fin N → ℂ)) : CoefContinuousOn (shiftedPrefix m c j) s := by
  intro k
  simp only [shiftedPrefix, finsetSum_coeff]
  apply continuousOn_finsetSum
  intro i _
  by_cases hij : j ≤ i
  · by_cases hk : m i-m j=k
    · simp only [if_pos hij, coeff_monomial, if_pos hk]
      have h : Continuous (fun x : Fin N → ℂ => x i) := continuous_apply i
      exact h.continuousOn.div_const (c i)
    · simp [hij,coeff_monomial,hk,continuousOn_const]
  · simp [hij,continuousOn_const]

theorem shiftedPrefix_constant {N : ℕ} (m : Fin N → ℕ) (hm : StrictMono m)
    (c : Fin N → ℂ) (j : Fin N) (a : Fin N → ℂ) : (shiftedPrefix m c j a).coeff 0=a j/c j := by
  simp only [shiftedPrefix,finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    by_cases hji : j ≤ i
    · have hlt : m j<m i := hm (lt_of_le_of_ne hji hne.symm)
      simp [hji,coeff_monomial,show m i-m j≠0 by omega]
    · simp [hji]
  · simp

/-- The factorisation of the unshifted prefix uses precisely the mandated
vanishing of the coordinates before the first nonzero coefficient. -/
theorem prefix_factorisation {N : ℕ} (m : Fin N → ℕ) (hm : Monotone m)
    (c : Fin N → ℂ) (j : Fin N) (a : Fin N → ℂ) (ha : ∀ i, i<j → a i=0) :
    (∑ i : Fin N, monomial (m i) (a i/c i))=X^(m j)*shiftedPrefix m c j a := by
  rw [shiftedPrefix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hji : j ≤ i
  · rw [if_pos hji, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    have he : m j+(m i-m j)=m i := by have := hm hji; omega
    rw [mul_left_comm,← pow_add,he]
  · simp [hji,ha i (lt_of_not_ge hji)]

/-- The compact interpolation theorem applied to the actual normalised
monomial prefix of the spaceability construction. -/
theorem uniform_prefix_interpolation {N : ℕ} (m : Fin N → ℕ) (hm : StrictMono m)
    (c : Fin N → ℂ) (hc : ∀ i,c i≠0) (j : Fin N) (ρ : ℝ) (hρ : 0<ρ)
    (l width : ℕ) (ho : m j%2=1) (p : ℂ[X]) :
    ∃ (cs : List ((Fin N → ℂ) → ℂ)) (C : ℝ), cs.length=width ∧ 0 ≤ C ∧
      (∀ g∈cs, ContinuousOn g (coefficientParameters j ρ) ∧
        ∀ a ∈ coefficientParameters j ρ, ‖g a‖ ≤ C) ∧ ∀ a ∈ coefficientParameters j ρ,
        ∃ t : ℂ[X], let co := cs.map (fun g => g a)
                     let v := ∑ i : Fin N, monomial (m i) (a i/c i)
                     let u := X*(shiftedPrefix m c j a)^l
                     X^(m j+1)*p=endpointJet (m j) v u (m j+1) co + X^(m j+1+width)*t ∧
                     X^(m j+1)*p=endpointJet (m j) v (-u) (m j+1) co + X^(m j+1+width)*t := by
  have hn (a) (ha : a ∈ coefficientParameters j ρ) : (shiftedPrefix m c j a).coeff 0 ≠ 0 := by
    rw [shiftedPrefix_constant m hm]
    apply div_ne_zero _ (hc j)
    exact norm_pos_iff.mp (hρ.trans_le ha.2.2)
  obtain ⟨cs,C,hcs,hC,hb,hinterp⟩ := compact_endpoint_interpolation _ (isCompact_coefficientParameters j ρ)
    (shiftedPrefix m c j) (fun _ => p) (shiftedPrefix_continuous _ _ _ _)
    (fun _ => continuousOn_const) hn (m j) l width ho
  refine ⟨cs,C,hcs,hC,hb,fun a ha => ?_⟩
  dsimp only
  rw [prefix_factorisation m hm.monotone c j a ha.2.1]
  exact hinterp a ha

/-- A fixed finite set contains the support of every member of the
interpolating family after the new block has been chosen. -/
def jetDegrees (m : ℕ) (v u : ℂ[X]) (r : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => (endpointMonomial m r v u).support ∪ jetDegrees m v u (r+1) n

private theorem jet_support (m : ℕ) (v u : ℂ[X]) (r : ℕ) (cs : List ℂ) :
    (endpointJet m v u r cs).support ⊆ jetDegrees m v u r cs.length := by
  induction cs generalizing r with
  | nil => simp [endpointJet,jetDegrees]
  | cons c cs ih =>
    intro i hi
    by_contra hn
    simp only [jetDegrees,List.length_cons,Finset.mem_union,not_or] at hn
    have ha := Polynomial.notMem_support_iff.mp hn.1
    have hb := Polynomial.notMem_support_iff.mp (fun h => hn.2 (ih (r+1) h))
    exact (Polynomial.mem_support_iff.mp hi) (by simp [endpointJet, coeff_C_mul,ha,hb])

private theorem jet_coeff_continuous {Z : Type*} [TopologicalSpace Z] {s : Set Z}
    (m : ℕ) (v u : ℂ[X]) (r : ℕ) (cs : List (Z → ℂ)) (hc : ∀ c ∈ cs, ContinuousOn c s) :
    CoefContinuousOn (fun a => endpointJet m v u r (cs.map fun c => c a)) s := by
  induction cs generalizing r with
  | nil => intro k; simp [endpointJet,continuousOn_const]
  | cons c cs ih =>
    intro k
    simp only [List.map_cons,endpointJet,coeff_add,coeff_C_mul]
    exact ((hc c (by simp)).mul continuousOn_const).add
      (ih (r+1) (fun d hd => hc d (by simp [hd])) k)

/-- Uniform coefficient costs of the actual one-variable interpolants
after substituting their block parameter. The weight may encode either
the first-order Lipschitz bound or the second-order mixed-product cost. -/
theorem uniform_interpolant_cost {Z : Type*} [TopologicalSpace Z] (s : Set Z) (hs : IsCompact s)
    (m : ℕ) (v u : ℂ[X]) (r : ℕ) (cs : List (Z → ℂ)) (hc : ∀ c ∈ cs, ContinuousOn c s)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) : ∃ Γ : ℝ, 0<Γ ∧ ∀ a ∈ s,
      let q := endpointJet m v u r (cs.map (fun c => c a))
      (∑ i ∈ q.support, ‖q.coeff i‖ * w i) ≤ Γ := by
  let q := fun a => endpointJet m v u r (cs.map (fun c => c a))
  let D := jetDegrees m v u r cs.length
  have hh : ContinuousOn (fun a => ∑ i ∈ D, ‖(q a).coeff i‖ * w i) s :=
    continuousOn_finsetSum D (fun i _ => ((jet_coeff_continuous m v u r cs hc i).norm).mul continuousOn_const)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hh
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun a ha => ?_⟩
  have hsub : (q a).support ⊆ D := by simpa [q,D] using jet_support m v u r (cs.map fun c => c a)
  have hn : 0 ≤ ∑ i ∈ D, ‖(q a).coeff i‖ * w i := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hw i)
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => mul_nonneg (norm_nonneg _) (hw i))).trans
  exact (by simpa [Real.norm_eq_abs,abs_of_nonneg hn] using hB a ha : _ ≤ B).trans (le_max_right _ _)

end Ubiquitous.Spaceability
