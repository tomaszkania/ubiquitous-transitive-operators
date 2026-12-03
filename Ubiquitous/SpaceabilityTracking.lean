import Ubiquitous.SpaceabilityEstimates
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.NoncommRing

/-! # Dimension-independent estimates for the finite interpolants

Bounds are represented by a size and a Lipschitz constant. The recursion
mirrors the noncommutative products evaluated on the enlarged Hilbert space.
The resulting bound depends on the maximum coefficient size, degrees and
input bounds, and does not involve the slot count or `ε`.
-/

noncomputable section

namespace Ubiquitous.Spaceability

open Polynomial
open scoped NNReal Polynomial

structure EvaluationBound where
  size : ℝ≥0
  slope : ℝ≥0

namespace EvaluationBound

variable {A : Type*} [NormedRing A]

/-- `x` and `y` both satisfy the size bound and differ by at most `slope*τ`. -/
def Holds (b : EvaluationBound) (τ : ℝ≥0) (x y : A) : Prop :=
  ‖x‖₊ ≤ b.size ∧ ‖y‖₊ ≤ b.size ∧ ‖x-y‖₊ ≤ b.slope*τ

def plus (b d : EvaluationBound) : EvaluationBound := ⟨b.size+d.size,b.slope+d.slope⟩
def times (b d : EvaluationBound) : EvaluationBound := ⟨b.size*d.size,b.slope*d.size+b.size*d.slope⟩
def scale (C : ℝ≥0) (b : EvaluationBound) : EvaluationBound := ⟨C*b.size,C*b.slope⟩

protected theorem add {b d : EvaluationBound} {τ : ℝ≥0} {x y u v : A}
    (h : b.Holds τ x y) (k : d.Holds τ u v) : (b.plus d).Holds τ (x+u) (y+v) := by
  refine ⟨(nnnorm_add_le _ _).trans (add_le_add h.1 k.1),
    (nnnorm_add_le _ _).trans (add_le_add h.2.1 k.2.1),?_⟩
  change ‖x+u-(y+v)‖₊ ≤ (b.slope+d.slope)*τ
  rw [show x+u-(y+v)=(x-y)+(u-v) by abel, add_mul]
  exact (nnnorm_add_le _ _).trans (add_le_add h.2.2 k.2.2)

protected theorem mul {b d : EvaluationBound} {τ : ℝ≥0} {x y u v : A}
    (h : b.Holds τ x y) (k : d.Holds τ u v) : (b.times d).Holds τ (x*u) (y*v) := by
  refine ⟨(nnnorm_mul_le _ _).trans (mul_le_mul' h.1 k.1),
    (nnnorm_mul_le _ _).trans (mul_le_mul' h.2.1 k.2.1),?_⟩
  change ‖x*u-y*v‖₊ ≤ (b.slope*d.size+b.size*d.slope)*τ
  rw [show x*u-y*v=(x-y)*u+y*(u-v) by noncomm_ring]
  apply (nnnorm_add_le _ _).trans
  calc
    _ ≤ (b.slope*τ)*d.size+b.size*(d.slope*τ) :=
      add_le_add ((nnnorm_mul_le _ _).trans (mul_le_mul' h.2.2 k.1))
        ((nnnorm_mul_le _ _).trans (mul_le_mul' h.2.1 k.2.2))
    _ = _ := by ring

protected theorem smul [NormedAlgebra ℂ A] {b : EvaluationBound} {τ C : ℝ≥0}
    {x y : A} (h : b.Holds τ x y) (c : ℂ) (hc : ‖c‖₊ ≤ C) :
    (b.scale C).Holds τ (c • x) (c • y) := by
  refine ⟨?_,?_,?_⟩
  · change ‖c • x‖₊ ≤ C*b.size
    rw [nnnorm_smul]; exact mul_le_mul' hc h.1
  · change ‖c • y‖₊ ≤ C*b.size
    rw [nnnorm_smul]; exact mul_le_mul' hc h.2.1
  · change ‖c • x - c • y‖₊ ≤ (C*b.slope)*τ
    rw [← smul_sub, nnnorm_smul, mul_assoc]; exact mul_le_mul' hc h.2.2

def power (b : EvaluationBound) : ℕ → EvaluationBound
  | 0 => ⟨1,0⟩
  | n+1 => (b.power n).times b

protected theorem pow [NormOneClass A] {b : EvaluationBound} {τ : ℝ≥0}
    {x y : A} (h : b.Holds τ x y) (n : ℕ) : (b.power n).Holds τ (x^n) (y^n) := by
  induction n with
  | zero => simp [power, Holds]
  | succ n ih => simpa [power, pow_succ] using EvaluationBound.mul ih h

end EvaluationBound

/-- The noncommutative evaluation of the same (ordered) endpoint monomials. -/
def evalEndpoint {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (m : ℕ) (v u : A) (r : ℕ) : List ℂ → A
  | [] => 0
  | c::cs => c • endpointMonomial m r v u + evalEndpoint m v u (r+1) cs

/-- A bound for the evaluation determined solely by the old coefficient and
variable bounds and the finite degrees. -/
def endpointBound (m r : ℕ) (C : ℝ≥0) (v u : EvaluationBound) : ℕ → EvaluationBound
  | 0 => ⟨0,0⟩
  | n+1 =>
    let b := if r%2=0 then u.power r else v.times (u.power (r-m))
    (b.scale C).plus (endpointBound m (r+1) C v u n)

theorem endpoint_tracking {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    (m r : ℕ) (C τ : ℝ≥0) (V W : EvaluationBound) (v v' u u' : A)
    (hv : V.Holds τ v v') (hu : W.Holds τ u u') (cs : List ℂ)
    (hcs : ∀ c ∈ cs, ‖c‖₊ ≤ C) :
    (endpointBound m r C V W cs.length).Holds τ (evalEndpoint m v u r cs) (evalEndpoint m v' u' r cs) := by
  induction cs generalizing r with
  | nil => simp [endpointBound, EvaluationBound.Holds, evalEndpoint]
  | cons c cs ih =>
    simp only [List.length_cons, endpointBound, evalEndpoint]
    apply EvaluationBound.add _ (ih (r+1) (fun d hd => hcs d (by simp [hd])))
    apply EvaluationBound.smul _ c (hcs c (by simp))
    unfold endpointMonomial
    split
    · exact EvaluationBound.pow hu r
    · exact EvaluationBound.mul hv (EvaluationBound.pow hu _)

/-- Polynomial evaluation at one operator agrees with the ordered evaluation
used by the perturbation bound, even though its ambient algebra need not commute. -/
theorem aeval_endpointJet {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (t : A) (m r : ℕ) (cs : List ℂ) (v u : ℂ[X]) :
    aeval t (endpointJet m v u r cs) = evalEndpoint m (aeval t v) (aeval t u) r cs := by
  induction cs generalizing r with
  | nil => simp [endpointJet,evalEndpoint]
  | cons c cs ih =>
    simp only [endpointJet,evalEndpoint,map_add,map_mul,aeval_C,ih, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul]
    unfold endpointMonomial
    split <;> simp

/-- The uniform estimate for a univariate polynomial of bounded degree with
uniformly bounded coefficients. -/
def polynomialBound (C : ℝ≥0) (b : EvaluationBound) : ℕ → EvaluationBound
  | 0 => ⟨0,0⟩
  | n+1 => (polynomialBound C b n).plus ((b.power n).scale C)

theorem polynomial_tracking {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    (b : EvaluationBound) (C τ : ℝ≥0) (x y : A) (hb : b.Holds τ x y)
    (p : ℂ[X]) (n : ℕ) (hn : p.natDegree<n) (hc : ∀ i<n, ‖p.coeff i‖₊≤C) :
    (polynomialBound C b n).Holds τ (aeval x p) (aeval y p) := by
  rw [aeval_eq_sum_range' hn,aeval_eq_sum_range' hn]
  clear hn
  induction n with
  | zero => simp [polynomialBound,EvaluationBound.Holds]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact EvaluationBound.add (ih (fun i hi => hc i (by omega)))
      (EvaluationBound.smul (EvaluationBound.pow hb n) _ (hc n (by omega)))

/-- The stage's perturbation bound with the actual polynomial `Q`, independent
of the dimension of `A`, of the choice of the block, and of `ε`. Its right-hand
side is computed solely from old-stage coefficient and degree bounds. -/
theorem uniform_stage_tracking {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    (m l r nf nh : ℕ) (τ Cf Ch Cc : ℝ≥0) (S x y Z : A) (ε : ℂ) (hε : ε≠0)
    (hS : S^(m*l)=ε • y) (hx : (⟨1,1⟩ : EvaluationBound).Holds τ S x)
    (hy : (⟨2,2⟩ : EvaluationBound).Holds τ y Z)
    (h : ℂ[X]) (f : ℂ[X]) (hf : f=X^m*h) (hdf : f.natDegree<nf) (hdh : h.natDegree<nh)
    (hcf : ∀ i<nf, ‖f.coeff i‖₊≤Cf) (hch : ∀ i<nh, ‖h.coeff i‖₊≤Ch)
    (cs : List ℂ) (hcs : ∀ c ∈ cs, ‖c‖₊≤Cc) :
    let V := polynomialBound Cf ⟨1,1⟩ nf
    let W := (⟨2,2⟩ : EvaluationBound).times ((polynomialBound Ch ⟨1,1⟩ nh).power l)
    let Q := endpointJet m X (C ε⁻¹ * X^l) r cs
    ‖aeval (aeval S f) Q - evalEndpoint m (aeval x f) (Z*(aeval x h)^l) r cs‖₊ ≤
      (endpointBound m r Cc V W cs.length).slope*τ := by
  dsimp only
  rw [aeval_endpointJet, aeval_X, map_mul,aeval_C,map_pow,aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have he : ε⁻¹ • (aeval S f)^l = y*(aeval S h)^l := by
    rw [hf]; exact extract_endpoint_variable S y m l ε hε hS h
  rw [he]
  exact (endpoint_tracking m r Cc τ _ _ _ _ _ _
    (polynomial_tracking _ Cf τ S x hx f nf hdf hcf)
    (EvaluationBound.mul hy (EvaluationBound.pow (polynomial_tracking _ Ch τ S x hx h nh hdh hch) l))
    cs hcs).2.2

end Ubiquitous.Spaceability
