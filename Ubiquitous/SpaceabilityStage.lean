import Ubiquitous.SpaceabilityEndpoint
import Ubiquitous.SpaceabilityParameters
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Choosing the interpolation bound before choosing the enlarged block -/

noncomputable section

namespace Ubiquitous.Spaceability

open Polynomial Set IspMinimal
open scoped NNReal Polynomial

private theorem monomial_bounds {N : ℕ} (a c : Fin N → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (m : Fin N → ℕ) (mask : Fin N → Prop) [DecidablePred mask] (k : ℕ) :
    let f : ℂ[X] := ∑ i : Fin N, if mask i then monomial (m i) (a i/c i) else 0
    f.natDegree ≤ Finset.univ.sup m ∧ ‖f.coeff k‖₊ ≤ ∑ i : Fin N, ‖c i‖₊⁻¹ := by
  dsimp only
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    by_cases h : mask i
    · simpa [h] using (natDegree_monomial_le (m:=m i) (a i/c i)).trans (Finset.le_sup hi)
    · simp [h]
  · rw [finsetSum_coeff]
    apply (nnnorm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    by_cases h : mask i
    · by_cases he : m i=k
      · have hb : ‖a i‖₊ ≤ 1 := by exact_mod_cast ha i
        simpa [h,he,coeff_monomial,div_eq_mul_inv] using
          mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ‖c i‖₊⁻¹)
      · simp [h,he,coeff_monomial]
    · simp [h]

/-- At one old stage, all the interpolants for the compact prefix family
have a common error constant. It is chosen before the universally
quantified new block, tolerance, dimension and link parameter. -/
theorem exists_uniform_stage_interpolants {N : ℕ} (m : Fin N → ℕ) (hm : StrictMono m)
    (c : Fin N → ℂ) (hc : ∀ i,c i≠0) (j : Fin N) (ρ : ℝ) (hρ : 0<ρ)
    (l q : ℕ) (hq : q=m j*l) (hle : m j+1 ≤ q) (ho : m j%2=1) (target : ℂ[X]) :
    ∃ (cs : List ((Fin N → ℂ) → ℂ)) (C₀ : ℝ≥0),
      cs.length=q-(m j+1) ∧ (∀ g∈cs, ContinuousOn g (coefficientParameters j ρ)) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [Nontrivial K]
        (t : Operator K) (hnil : t^q=0) (ht : ‖t‖ ≤ 1) (d : ℕ) (hd : 1 ≤ d)
        (τ : ℝ≥0) (hτ : τ ≤ 1) (u : Fin (d+1) → ℂ) (hu : AdmissibleMultipliers q τ d u)
        (S : Operator (Pw d K)) (hSn : ‖S‖ ≤ 1) (hnear : ‖S-lift d t‖ ≤ τ)
        (ε : ℂ) (hε : ε≠0) (hS : S^q=ε • yOp t u (τ:ℂ)) (a : Fin N → ℂ), a ∈ coefficientParameters j ρ →
        let f := ∑ i : Fin N, monomial (m i) (a i/c i)
        let Q := endpointJet (m j) X (C ε⁻¹*X^l) (m j+1) (cs.map fun g => g a)
        let p := X^(m j+1)*target
        ‖aeval (aeval S f) Q - sepOp d (aeval t p) (aeval t p)‖₊ ≤ C₀*τ := by
  obtain ⟨cs,Cc,hcs,hCc,hcont,hinterp⟩ :=
    uniform_prefix_interpolation m hm c hc j ρ hρ l (q-(m j+1)) ho target
  let Cbound : ℝ≥0 := ⟨Cc,hCc⟩
  let D := Finset.univ.sup m + 1
  let Ch : ℝ≥0 := ∑ i : Fin N, ‖c i‖₊⁻¹
  let V := polynomialBound Ch ⟨1,1⟩ D
  let W := (⟨2,2⟩ : EvaluationBound).times (V.power l)
  refine ⟨cs,(endpointBound (m j) (m j+1) Cbound V W cs.length).slope,hcs,
    fun g hg => (hcont g hg).1,?_⟩
  intro K _ _ _ _ t hnil ht d hd τ hτ u hu S hSn hnear ε hε hS a ha
  dsimp only
  let f := ∑ i : Fin N, monomial (m i) (a i/c i)
  let h := shiftedPrefix m c j a
  have hf : f=X^(m j)*h := prefix_factorisation m hm.monotone c j a ha.2.1
  have controlsF (i : ℕ) : f.natDegree < D ∧ ‖f.coeff i‖₊ ≤ Ch := by
    obtain ⟨hu,hv⟩ := monomial_bounds a c ha.1 m (fun _ => True) i
    simp only [if_true] at hu hv
    exact ⟨Nat.lt_succ_of_le hu,hv⟩
  have controlsH (i : ℕ) : h.natDegree < D ∧ ‖h.coeff i‖₊ ≤ Ch := by
    obtain ⟨hu,hv⟩ := monomial_bounds a c ha.1 (fun i => m i-m j) (fun i => j ≤ i) i
    have hl : Finset.univ.sup (fun i => m i-m j) ≤ Finset.univ.sup m :=
      Finset.sup_le fun i hi => (Nat.sub_le _ _).trans (Finset.le_sup hi)
    exact ⟨Nat.lt_succ_of_le (hu.trans hl),hv⟩
  obtain ⟨tail, hp, hn⟩ := hinterp a ha
  have hex : m j+1+(q-(m j+1))=q := by omega
  rw [hex] at hp hn
  let co := cs.map (fun g => g a)
  have hco (g : ℂ) (hg : g ∈ co) : ‖g‖₊ ≤ Cbound := by
    obtain ⟨gg,hgg,rfl⟩ := List.mem_map.mp hg
    exact (hcont gg hgg).2 a ha
  have ep : aeval t (endpointJet (m j) f (X*h^l) (m j+1) co) = aeval t (X^(m j+1)*target) := by
    simpa [hnil] using (congrArg (aeval t) hp).symm
  have en : aeval t (endpointJet (m j) f (-(X*h^l)) (m j+1) co) = aeval t (X^(m j+1)*target) := by
    simpa [hnil] using (congrArg (aeval t) hn).symm
  simpa only [co,List.length_map] using finite_stage_interpolation_estimate d (m j) l (m j+1) D D hd
    (by omega) τ Ch Ch Cbound hτ t S ht hSn hnear u (hq ▸ hu) ε hε (hq ▸ hS)
    f h (X^(m j+1)*target) hf (controlsF 0).1 (controlsH 0).1
    (fun i _ => (controlsF i).2) (fun i _ => (controlsH i).2) co hco ep en

end Ubiquitous.Spaceability
