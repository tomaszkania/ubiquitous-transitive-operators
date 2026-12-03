import Ubiquitous.SpaceabilityInterpolation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Uniform pivot elimination on compact families of polynomial coefficients

The parameter space need not have an ambient polynomial norm. Continuity of
each scalar coefficient suffices, and all division takes place at a nonzero
constant term. Bounds for the coefficients of the interpolation calculation
are obtained before introducing the new block or its parameter ε.
-/

noncomputable section

namespace Ubiquitous.Spaceability

open Polynomial Set
open scoped Polynomial

variable {X₀ : Type*} [TopologicalSpace X₀] {s : Set X₀}

/-- Coefficientwise continuity for a parameter-dependent polynomial. -/
def CoefContinuousOn (p : X₀ → ℂ[X]) (s : Set X₀) :=
  ∀ n : ℕ, ContinuousOn (fun a => (p a).coeff n) s

private theorem CoefContinuousOn.mul' {p q : X₀ → ℂ[X]} (hp : CoefContinuousOn p s)
    (hq : CoefContinuousOn q s) : CoefContinuousOn (fun a => p a*q a) s := by
  intro n
  simp only [coeff_mul]
  exact continuousOn_finsetSum _ fun ij _ => (hp ij.1).mul (hq ij.2)

private theorem CoefContinuousOn.pow' {p : X₀ → ℂ[X]} (hp : CoefContinuousOn p s) (k : ℕ) :
    CoefContinuousOn (fun a => p a ^ k) s := by
  induction k with
  | zero => intro n; simpa using (continuousOn_const : ContinuousOn (fun _ : X₀ => (1:ℂ[X]).coeff n) s)
  | succ k ih => simpa [pow_succ] using ih.mul' hp

private theorem CoefContinuousOn.constantTerm {c : X₀ → ℂ} (hc : ContinuousOn c s) :
    CoefContinuousOn (fun a => C (c a)) s := by
  intro n
  by_cases hn : n=0
  · simpa [hn] using hc
  · simp [coeff_C, hn, continuousOn_const]

/-- Forward substitution carried out simultaneously over the parameter space.
The output coefficients are continuous functions on the admissible set. -/
theorem continuous_interpolate_columns (h p : X₀ → ℂ[X]) (hh : CoefContinuousOn h s)
    (hp : CoefContinuousOn p s) (hne : ∀ a ∈ s, (h a).coeff 0 ≠ 0)
    (e : ℕ → ℕ) (r width : ℕ) :
    ∃ (cs : List (X₀ → ℂ)) (tail : X₀ → ℂ[X]), cs.length=width ∧
      (∀ c ∈ cs, ContinuousOn c s) ∧ ∀ a ∈ s,
        X^r*p a = columnSum (h a) e r (cs.map (fun c => c a)) + X^(r+width)*tail a := by
  induction width generalizing r p with
  | zero => exact ⟨[], p, rfl, by simp, fun a _ => by simp [columnSum]⟩
  | succ width ih =>
    let c := fun a => (p a).coeff 0 / (h a).coeff 0 ^ e r
    have hc : ContinuousOn c s := (hp 0).div ((hh 0).pow _) fun a ha => pow_ne_zero _ (hne a ha)
    let rem := fun a => p a - C (c a) * h a ^ e r
    let p' := fun a => (rem a).divX
    have hp' : CoefContinuousOn p' s := by
      intro n
      simp only [p', rem, coeff_divX, coeff_sub]
      exact (hp (n+1)).sub ((CoefContinuousOn.constantTerm hc).mul' (hh.pow' _) (n+1))
    obtain ⟨cs, tail, hlen, hcont, hrest⟩ := ih p' hp' (r+1)
    refine ⟨c::cs, tail, by simp [hlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with hev | hs
      · simpa [hev] using hc
      · exact hcont v hs
    · intro a ha
      have pivot : c a * (h a).coeff 0 ^ e r = (p a).coeff 0 :=
        div_mul_cancel₀ _ (pow_ne_zero _ (hne a ha))
      have hr0 : (rem a).coeff 0 = 0 := by
        have ev : c a * (h a).eval 0 ^ e r = (p a).eval 0 := by
          simpa only [coeff_zero_eq_eval_zero] using pivot
        simp [rem, coeff_zero_eq_eval_zero, ev]
      have hdiv : X*p' a = rem a := by simpa [hr0, p'] using X_mul_divX_add (rem a)
      have he : p a = X*p' a + C (c a)*h a ^ e r := by rw [hdiv]; unfold rem; ring
      calc
        X^r*p a = C (c a)*(X^r*h a ^ e r) + X^(r+1)*p' a := by rw [he, pow_succ]; ring
        _ = _ := by
          rw [hrest a ha, show r+1+width = r+(width+1) by omega]
          simp [columnSum, add_assoc]

private theorem list_coefficients_bounded (cs : List (X₀ → ℂ)) (hs : IsCompact s)
    (hc : ∀ g ∈ cs, ContinuousOn g s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ cs, ∀ a ∈ s, ‖g a‖ ≤ C := by
  induction cs with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons g cs ih =>
    obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn (hc g (by simp))
    obtain ⟨R,hR,hr⟩ := ih (fun f hf => hc f (by simp [hf]))
    refine ⟨max D R, hR.trans (le_max_right _ _), ?_⟩
    intro f hf a ha
    rcases List.mem_cons.mp hf with he|hf
    · subst f; exact (hD a ha).trans (le_max_left _ _)
    · exact (hr f hf a ha).trans (le_max_right _ _)

/-- Uniform interpolation on a compact family, with a common degree and a
common bound on every output coefficient, valid simultaneously at both signs. -/
theorem compact_endpoint_interpolation (s : Set X₀) (hs : IsCompact s)
    (h p : X₀ → ℂ[X]) (hh : CoefContinuousOn h s) (hp : CoefContinuousOn p s)
    (hne : ∀ a ∈ s, (h a).coeff 0 ≠ 0) (m l width : ℕ) (hm : m%2=1) :
    ∃ (cs : List (X₀ → ℂ)) (C : ℝ), cs.length = width ∧ 0 ≤ C ∧
      (∀ c ∈ cs, ContinuousOn c s ∧ ∀ a ∈ s, ‖c a‖ ≤ C) ∧
      ∀ a ∈ s, ∃ t : ℂ[X], let co := cs.map (fun g => g a)
                            let v := X^m*h a
                            let u := X*h a^l
                            X^(m+1)*p a = endpointJet m v u (m+1) co + X^(m+1+width)*t ∧
                            X^(m+1)*p a = endpointJet m v (-u) (m+1) co + X^(m+1+width)*t := by
  obtain ⟨cs,tail,hlen,hcont,he⟩ := continuous_interpolate_columns h p hh hp hne
    (correctionExponent m l) (m+1) width
  obtain ⟨C,hC,hb⟩ := list_coefficients_bounded cs hs hcont
  refine ⟨cs,C,hlen,hC,(fun c hc => ⟨hcont c hc,hb c hc⟩),?_⟩
  intro a ha
  refine ⟨tail a, ?_⟩
  dsimp only
  rw [endpointJet_even m (m+1) hm (by omega), endpointJet_eval m l (m+1) _ _ (by omega)]
  exact ⟨he a ha, he a ha⟩

end Ubiquitous.Spaceability
