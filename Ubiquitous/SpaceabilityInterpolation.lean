import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# Finite interpolation on the two endpoint slots

The columns of the interpolation calculation have distinct leading degrees and
nonzero pivots. `finite_endpoint_interpolation` constructs their coefficients
and a polynomial remainder divisible by `X^d`. `endpointJet_even` and
`endpointJet_sq_dvd` give the sign symmetry and the second-order vanishing
used to apply this calculation on a nilpotent block.
-/

noncomputable section

namespace Ubiquitous.Spaceability

open Polynomial
open scoped Polynomial

/-- The selected monomial of weight `r` in the two endpoint variables. -/
def endpointMonomial {A : Type*} [Monoid A] (m r : ℕ) (v u : A) : A :=
  if r % 2 = 0 then u ^ r else v * u ^ (r - m)

/-- The power of `h` in the leading column after substitution. -/
def correctionExponent (m l r : ℕ) : ℕ :=
  if r % 2 = 0 then l * r else l * (r - m) + 1

theorem endpointMonomial_eval {A : Type*} [CommRing A] (m l r : ℕ) (hm : m ≤ r)
    (z h : A) :
    endpointMonomial m r (z ^ m * h) (z * h ^ l) = z ^ r * h ^ correctionExponent m l r := by
  unfold endpointMonomial correctionExponent
  split
  · rw [mul_pow, pow_mul]
  · have hmr : m + (r - m) = r := by omega
    calc
      (z ^ m * h) * (z * h ^ l) ^ (r - m) =
          (z ^ m * z ^ (r - m)) * (h * h ^ (l * (r - m))) := by
            rw [mul_pow, pow_mul]; ring
      _ = z ^ r * h ^ (l * (r - m) + 1) := by rw [← pow_add, hmr, pow_succ']

theorem endpointMonomial_even {A : Type*} [CommRing A] (m r : ℕ)
    (hm : m % 2 = 1) (hr : m < r) (v u : A) :
    endpointMonomial m r v (-u) = endpointMonomial m r v u := by
  unfold endpointMonomial
  split <;> rename_i h
  · have he : Even r := ⟨r / 2, by omega⟩
    rw [he.neg_pow]
  · have he : Even (r - m) := ⟨(r - m) / 2, by omega⟩
    rw [he.neg_pow]

private theorem sq_dvd_power {A : Type*} [CommRing A] (u : A) (s : ℕ) (hs : 2 ≤ s) :
    u ^ 2 ∣ u ^ s := by
  refine ⟨u ^ (s - 2), ?_⟩
  rw [← pow_add, show 2 + (s - 2) = s by omega]

theorem endpointMonomial_sq_dvd {A : Type*} [CommRing A] (m r : ℕ)
    (hm : m % 2 = 1) (hr : m < r) (v u : A) :
    u ^ 2 ∣ endpointMonomial m r v u := by
  unfold endpointMonomial
  split <;> rename_i h
  · exact sq_dvd_power u r (by omega)
  · obtain ⟨b, hb⟩ := sq_dvd_power u (r - m) (by omega)
    exact ⟨v * b, by rw [hb]; ring⟩

variable {K : Type*} [Field K]

/-- Evaluation of the finite two-variable interpolant from a list of coefficients. -/
def endpointJet (m : ℕ) (v u : K[X]) (r : ℕ) : List K → K[X]
  | [] => 0
  | c :: cs => C c * endpointMonomial m r v u + endpointJet m v u (r+1) cs

/-- The polynomial obtained by summing the weighted one-variable columns. -/
def columnSum (h : K[X]) (e : ℕ → ℕ) (r : ℕ) : List K → K[X]
  | [] => 0
  | c :: cs => C c * (X ^ r * h ^ e r) + columnSum h e (r+1) cs

theorem endpointJet_eval (m l r : ℕ) (h : K[X]) (cs : List K) (hr : m ≤ r) :
    endpointJet m (X ^ m * h) (X * h ^ l) r cs = columnSum h (correctionExponent m l) r cs := by
  induction cs generalizing r with
  | nil => rfl
  | cons c cs ih =>
    simp only [endpointJet, columnSum, endpointMonomial_eval m l r hr]
    rw [ih (r + 1) (by omega)]

theorem endpointJet_even (m r : ℕ) (hm : m % 2 = 1) (hr : m < r) (cs : List K)
    (v u : K[X]) : endpointJet m v (-u) r cs = endpointJet m v u r cs := by
  induction cs generalizing r with
  | nil => rfl
  | cons c cs ih =>
    simp only [endpointJet, endpointMonomial_even m r hm hr]
    rw [ih (r + 1) (by omega)]

theorem endpointJet_sq_dvd (m r : ℕ) (hm : m % 2 = 1) (hr : m < r) (cs : List K)
    (v u : K[X]) : u ^ 2 ∣ endpointJet m v u r cs := by
  induction cs generalizing r with
  | nil => exact dvd_zero _
  | cons c cs ih =>
    obtain ⟨b, hb⟩ := endpointMonomial_sq_dvd m r hm hr v u
    obtain ⟨d, hd⟩ := ih (r + 1) (by omega)
    exact ⟨C c * b + d, by simp only [endpointJet, hb, hd]; ring⟩

/-- Successive pivot elimination in the truncated polynomial algebra. The
list is the output of the forward solve and `tail` is its exact remainder. -/
theorem interpolate_columns (h : K[X]) (hh : h.eval 0 ≠ 0) (e : ℕ → ℕ)
    (r width : ℕ) (p : K[X]) :
    ∃ (cs : List K) (tail : K[X]), cs.length = width ∧
      X ^ r * p = columnSum h e r cs + X ^ (r + width) * tail := by
  induction width generalizing r p with
  | zero => exact ⟨[], p, rfl, by simp [columnSum]⟩
  | succ width ih =>
    let c : K := p.eval 0 / h.eval 0 ^ e r
    have pivot : c * h.eval 0 ^ e r = p.eval 0 :=
      div_mul_cancel₀ _ (pow_ne_zero _ hh)
    have hx : X ∣ p - C c * h ^ e r := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      simp [pivot]
    obtain ⟨p', hp'⟩ := hx
    have hp : p = X * p' + C c * h ^ e r := sub_eq_iff_eq_add.mp hp'
    obtain ⟨cs, tail, hlen, hi⟩ := ih (r+1) p'
    refine ⟨c :: cs, tail, by simp [hlen], ?_⟩
    calc
      X ^ r * p = C c * (X ^ r * h ^ e r) + X ^ (r + 1) * p' := by
        rw [hp, pow_succ]; ring
      _ = columnSum h e r (c :: cs) + X ^ (r + (width + 1)) * tail := by
        rw [hi, show r + 1 + width = r + (width + 1) by omega]
        simp [columnSum, add_assoc]

/-- The exact equality in `K[X]/(X^d)` required in the endpoint interpolation.
Both signs use the very same coefficients. -/
theorem finite_endpoint_interpolation (m l d : ℕ) (hm : m % 2 = 1) (hd : m+1 ≤ d)
    (h p : K[X]) (hh : h.eval 0 ≠ 0) (hp : X ^ (m+1) ∣ p) :
    ∃ (cs : List K) (tail : K[X]), cs.length = d-(m+1) ∧
      p = endpointJet m (X ^ m * h) (X * h ^ l) (m+1) cs + X ^ d * tail ∧
      p = endpointJet m (X ^ m * h) (-(X * h ^ l)) (m+1) cs + X ^ d * tail := by
  obtain ⟨p', rfl⟩ := hp
  obtain ⟨cs, tail, hlen, hmain⟩ :=
    interpolate_columns h hh (correctionExponent m l) (m+1) (d-(m+1)) p'
  rw [show m + 1 + (d - (m + 1)) = d by omega] at hmain
  rw [← endpointJet_eval m l (m + 1) h cs (by omega)] at hmain
  refine ⟨cs, tail, hlen, hmain, ?_⟩
  rw [endpointJet_even m (m + 1) hm (by omega)]
  exact hmain

/-- The diagonal terms disappear from the top power of a block. This
identity works in an arbitrary noncommutative semiring; the diagonal multiplier
need not commute with the slot shift. -/
theorem top_power_removes_diagonal {A : Type*} [Semiring A]
    (x u s : A) (n : ℕ) (hn : x^(n+1) = 0) (hxs : Commute x s) (k : ℕ) :
    x^n * (x*u+s)^k = x^n * s^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz : (x^n * s^k) * x = 0 := by
      calc
        (x^n * s^k) * x = x^n * (x * s^k) := by rw [mul_assoc, (hxs.pow_right k).eq]
        _ = 0 := by rw [← mul_assoc, ← pow_succ, hn, zero_mul]
    rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_add, ← mul_assoc, hz, zero_mul, zero_add,
      mul_assoc]

end Ubiquitous.Spaceability
