import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Div

/-! # Enlarging the list of multipliers

The slot count is `d+1`. A zero inserted immediately after the first slot
preserves the endpoint values, the bound on intermediate multipliers and the
polynomial congruence. Iteration permits every larger slot count.
-/

open Polynomial
noncomputable section
namespace Ubiquitous

def AdmissibleMultipliers (q : ℕ) (r : ℝ) (d : ℕ) (u : Fin (d+1) → ℂ) : Prop :=
  u 0 = -1 ∧ u (Fin.last d) = 1 ∧
  (∀ i, i ≠ 0 → i ≠ Fin.last d → ‖u i‖ ≤ r) ∧
  (X : ℂ[X]) ^ q ∣ (∏ i, (1 - C (u i) * X)) - 1

theorem pad_multipliers_once {q d : ℕ} {r : ℝ} (hr : 0 ≤ r) (hd : 1 ≤ d)
    {u : Fin (d+1) → ℂ} (h : AdmissibleMultipliers q r d u) :
    ∃ v, AdmissibleMultipliers q r (d+1) v := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d-1, by omega⟩
  rcases h with ⟨h0, hl, hm, hp⟩
  let v : Fin (k+1+1+1) → ℂ :=
    Fin.cons (u 0) (Fin.cons 0 (fun i : Fin (k+1) => u i.succ))
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · simpa [v] using h0
  · simpa [v, ← Fin.succ_last] using hl
  · intro i
    refine Fin.cases (by simp) (fun j => ?_) i
    refine Fin.cases (by simp [v, hr]) (fun a hne hlast => ?_) j
    simp only [v, Fin.cons_succ]
    apply hm a.succ (Fin.succ_ne_zero _)
    intro he
    apply hlast
    rw [he, Fin.succ_last]
  · have prod_eq : (∏ i, (1 - C (v i) * X : ℂ[X])) =
        ∏ i, (1 - C (u i) * X : ℂ[X]) := by
      conv_lhs => rw [Fin.prod_univ_succ]; simp only [v, Fin.cons_zero, Fin.cons_succ]
      conv_lhs => rhs; rw [Fin.prod_univ_succ]
      rw [Fin.prod_univ_succ (fun i => (1 - C (u i) * X : ℂ[X]))]
      simp
    simpa [prod_eq] using hp

theorem pad_multipliers {q d : ℕ} {r : ℝ} (hr : 0 ≤ r) (hd : 1 ≤ d)
    {u : Fin (d+1) → ℂ} (h : AdmissibleMultipliers q r d u) :
    ∀ D ≥ d, ∃ v, AdmissibleMultipliers q r D v := by
  intro D hD
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hD
  induction k with
  | zero => exact ⟨u,h⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih (by omega)
    exact pad_multipliers_once (d := d+k) hr (by omega) hv

end Ubiquitous
