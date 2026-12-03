import Ubiquitous.SpaceabilityTracking
import Ubiquitous.Padding
import Minimal.Lemma2Split

/-! # The finite interpolation estimate in the actual endpoint slots -/

noncomputable section

namespace Ubiquitous.Spaceability

open IspMinimal Polynomial
open scoped NNReal Polynomial

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The diagonal endpoint approximation written in the two conventions used
by the finite block estimates. -/
theorem signedEndpoint_eq (d : ℕ) (T : Operator K) : Zop d T=sepOp d T (-T) := by
  unfold Zop sepOp
  apply coord_congr
  intro i
  unfold sigma
  split_ifs <;> simp

/-- The two equal endpoint entries are the endpoint projection multiplied
by the diagonal amplification of their common value. -/
theorem sepOp_eq_endpointProjection_mul_lift (d : ℕ) (hd : 1 ≤ d) (A : Operator K) :
    sepOp d A A = (Eminus d K+Eplus d K)*lift d A := by
  unfold sepOp Eminus Eplus lift
  rw [coord_add,coord_mul]
  apply coord_congr
  intro i
  by_cases hl : i=Fin.last d
  · subst i; simp [Ne.symm (zero_ne_last hd)]
  by_cases hf : i=0
  · simp [hl,hf,zero_ne_last hd]
  · simp [hl,hf]

/-- Coordinatewise application, as a unital complex algebra homomorphism. -/
def coordHom (d : ℕ) :
    (Fin (d+1) → Operator K) →ₐ[ℂ] Operator (Pw d K) where
  toFun := coord
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' c := by rfl

private theorem evalEndpoint_coord (d m r : ℕ) (v u : Fin (d+1) → Operator K) (cs : List ℂ) :
    evalEndpoint m (coord v) (coord u) r cs = coord (fun i => evalEndpoint m (v i) (u i) r cs) := by
  let φ := coordHom (K:=K) d
  have hm (r : ℕ) : endpointMonomial m r (coord v) (coord u) =
      φ (fun i => endpointMonomial m r (v i) (u i)) := by
    unfold endpointMonomial
    split
    · change (φ u)^r=φ (u^r); rw [map_pow]
    · change φ v*(φ u)^(r-m)=φ (v*u^(r-m)); rw [map_mul,map_pow]
  induction cs generalizing r with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalEndpoint]
    rw [hm,ih]
    change c • φ _ + φ _ = φ _
    rw [← map_smul,← map_add]
    rfl

private theorem evalEndpoint_zero {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (m r : ℕ) (hr : m<r) (v : A) (cs : List ℂ) : evalEndpoint m v 0 r cs=0 := by
  induction cs generalizing r with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalEndpoint, endpointMonomial,ih (r+1) (by omega)]
    split <;> simp [zero_pow (show r≠0 by omega),zero_pow (show r-m≠0 by omega)]

/-- Evaluating the endpoint interpolation in the diagonal model gives the
same target in the first and last slots, with zero in all intermediate slots. -/
theorem evalEndpoint_endpoint_slots (d m r : ℕ) (hr : m<r) (t : Operator K)
    (f h p : ℂ[X]) (l : ℕ) (cs : List ℂ)
    (hpos : aeval t (endpointJet m f (X*h^l) r cs) = aeval t p)
    (hneg : aeval t (endpointJet m f (-(X*h^l)) r cs) = aeval t p) :
    evalEndpoint m (aeval (lift d t) f) ((sepOp d t (-t))*(aeval (lift d t) h)^l) r cs =
      sepOp d (aeval t p) (aeval t p) := by
  rw [aeval_endpointJet] at hpos hneg
  simp only [map_neg, map_mul, map_pow, aeval_X] at hpos hneg
  rw [aeval_lift,aeval_lift,lift_pow]
  unfold sepOp lift
  rw [coord_mul, evalEndpoint_coord]
  apply coord_congr
  intro i
  by_cases hl : i=Fin.last d
  · simpa [hl] using hpos
  by_cases hf : i=0
  · simpa only [if_neg hl, if_pos hf,neg_mul] using hneg
  · simp [hl,hf,evalEndpoint_zero _ _ hr]

/-- The finite interpolation bound with the actual enlarged-space operators.
The output constant is entirely determined by the old prefix degrees and
coefficient bounds, prior to choosing any new block size. -/
theorem finite_stage_interpolation_estimate [FiniteDimensional ℂ K] [Nontrivial K]
    (d m l r nf nh : ℕ) (hd : 1 ≤ d) (hr : m<r)
    (τ Cf Ch Cc : ℝ≥0) (hτ : τ ≤ 1) (t : Operator K) (S : Operator (Pw d K))
    (ht : ‖t‖ ≤ 1) (hSn : ‖S‖ ≤ 1) (hnear : ‖S-lift d t‖ ≤ τ)
    (u : Fin (d+1) → ℂ) (hu : AdmissibleMultipliers (m*l) τ d u)
    (ε : ℂ) (hε : ε≠0) (hS : S^(m*l)=ε • yOp t u (τ:ℂ)) (f h p : ℂ[X])
    (hf : f=X^m*h) (hdf : f.natDegree<nf) (hdh : h.natDegree<nh)
    (hcf : ∀ i<nf, ‖f.coeff i‖₊ ≤ Cf) (hch : ∀ i<nh, ‖h.coeff i‖₊ ≤ Ch)
    (cs : List ℂ) (hcs : ∀ c ∈ cs, ‖c‖₊ ≤ Cc)
    (hpos : aeval t (endpointJet m f (X*h^l) r cs) = aeval t p)
    (hneg : aeval t (endpointJet m f (-(X*h^l)) r cs) = aeval t p) :
    let V := polynomialBound Cf ⟨1,1⟩ nf
    let W := (⟨2,2⟩ : EvaluationBound).times ((polynomialBound Ch ⟨1,1⟩ nh).power l)
    let Q := endpointJet m X (C ε⁻¹ * X^l) r cs
    ‖aeval (aeval S f) Q - sepOp d (aeval t p) (aeval t p)‖₊ ≤ 
      (endpointBound m r Cc V W cs.length).slope*τ := by
  have hnormτ : ‖(τ:ℂ)‖ = τ := by simp
  have hu' (i) : ‖u i‖ ≤ 1 := by
    by_cases h0 : i=0
    · simp [h0,hu.1]
    by_cases hl : i=Fin.last d
    · simp [hl,hu.2.1]
    exact (hu.2.2.1 i h0 hl).trans (by exact_mod_cast hτ)
  have hylen := norm_yOp_le_two t ht u hu' (τ:ℂ) (by rw [hnormτ]; exact_mod_cast hτ)
  have hZlen := (norm_Zop_le (d:=d) t ht).trans (by norm_num : (1:ℝ) ≤ 2)
  have hdiff := norm_y_sub_Z_le hd t ht u hu.1 hu.2.1 τ hu.2.2.1 (τ:ℂ) hnormτ.le
  have hs : (⟨1,1⟩ : EvaluationBound).Holds τ S (lift d t) := by
    refine ⟨?_,?_,?_⟩
    · exact_mod_cast hSn
    · exact_mod_cast (norm_lift_le (d:=d) t).trans ht
    · change ‖S-lift d t‖₊ ≤ 1*τ; rw [one_mul]; exact_mod_cast hnear
  have hz : (⟨2,2⟩ : EvaluationBound).Holds τ (yOp t u (τ:ℂ)) (Zop d t) := by
    refine ⟨?_,?_,?_⟩
    · exact_mod_cast hylen
    · exact_mod_cast hZlen
    · change ‖yOp t u (τ:ℂ)-Zop d t‖₊ ≤ 2*τ; exact_mod_cast hdiff
  have htrack := uniform_stage_tracking m l r nf nh τ Cf Ch Cc S (lift d t) (yOp t u (τ:ℂ))
    (Zop d t) ε hε hS hs hz h f hf hdf hdh hcf hch cs hcs
  dsimp only at htrack ⊢
  rwa [signedEndpoint_eq,evalEndpoint_endpoint_slots d m r hr t f h p l cs hpos hneg] at htrack

end Ubiquitous.Spaceability
