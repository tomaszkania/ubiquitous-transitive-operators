import Ubiquitous.SpaceabilitySpan

/-! # Compactness of evaluation from uniform tail estimates

Both evaluation maps in the proof have finite sums with bounded scalar
coefficients as approximants.  This argument applies to the adjoint
coefficients as well, without imposing complex linearity on that map.
-/

noncomputable section

open Filter Set Metric
open scoped Topology InnerProductSpace ComplexConjugate

namespace Ubiquitous.WeakClosure
open Spaceability (Coefficients)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Images of the coefficient unit sphere with uniformly vanishing synthesis
tails are relatively compact. The coefficients may be conjugated. -/
theorem compact_evaluation_of_tail_bounds
    (F : Coefficients → H) (b : ℕ → H) (c : Coefficients → ℕ → ℂ)
    (hc : ∀ a : Coefficients, ‖a‖ = 1 → ∀ i, ‖c a i‖ ≤ 1)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hbound : ∀ n a, ‖a‖ = 1 → ‖F a - ∑ i ∈ Finset.range n, c a i • b i‖ ≤ t n) :
    ∃ K : Set H, IsCompact K ∧ ∀ a : Coefficients, ‖a‖ = 1 → F a ∈ K := by
  let S := F '' {a : Coefficients | ‖a‖ = 1}
  have hb : TotallyBounded S := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    have hh : 0 < ε/2 := half_pos hε
    have ev := ht.eventually (gt_mem_nhds hh)
    obtain ⟨n,hn⟩ := ev.exists
    let D : Set (ℕ → ℂ) := univ.pi (fun _ => closedBall 0 1)
    have hD : IsCompact D := isCompact_univ_pi (fun _ => isCompact_closedBall (0:ℂ) 1)
    let L (w : ℕ → ℂ) := ∑ i ∈ Finset.range n, w i • b i
    have hL : Continuous L := by dsimp [L]; fun_prop
    obtain ⟨q,hq,hcover⟩ := Metric.totallyBounded_iff.mp (hD.image hL).totallyBounded (ε/2) hh
    refine ⟨q,hq,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    have hca : c a ∈ D := fun i _ => by simpa [mem_closedBall, dist_zero_right] using hc a ha i
    have hcov := hcover (show L (c a) ∈ L '' D from ⟨_,hca,rfl⟩)
    simp only [mem_iUnion, mem_ball] at hcov ⊢
    obtain ⟨z,hz,hρ⟩ := hcov
    refine ⟨z,hz,?_⟩
    have hd : dist (F a) (L (c a)) ≤ t n := by simpa only [dist_eq_norm, L] using hbound n a ha
    linarith [dist_triangle (F a) (L (c a)) z]
  exact ⟨closure S, isCompact_iff_totallyBounded_isComplete.mpr
    ⟨hb.closure, isClosed_closure.isComplete⟩, fun a ha => subset_closure ⟨a,ha,rfl⟩⟩


/-- A finite consecutive tail is bounded by the projection of the fixed test
vector and the norm of the perturbation in that tail. -/
theorem finite_projected_tail_bound (x z : H) (A B : ℕ → Operator H) (c : ℕ → ℂ)
    (n m : ℕ) (hm : n ≤ m) (C r : ℝ)
    (hmodel : ∀ s : Finset ℕ, ‖∑ j ∈ s, c j • A j‖ ≤ C)
    (hfactor : ∀ j ≥ n, A j z = A j x)
    (herr : ∀ s : Finset ℕ, (∀ j ∈ s, n ≤ j) → ‖∑ j ∈ s, c j • (B j-A j)‖ ≤ r) :
    ‖(∑ j ∈ Finset.range m, c j • B j x) - ∑ j ∈ Finset.range n, c j • B j x‖ ≤ C*‖z‖+r*‖x‖ := by
  let s := Finset.Ico n m
  have hs' (j) (hj : j ∈ s) : n ≤ j := (Finset.mem_Ico.mp hj).1
  rw [← Finset.sum_range_add_sum_Ico _ hm, add_sub_cancel_left]
  have eq : ∑ j ∈ s, c j • B j x =
      (∑ j ∈ s, c j • A j) (z) +
      (∑ j ∈ s, c j • (B j-A j)) x := by
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hfactor j (hs' j hj), smul_sub]
    abel
  change ‖∑ j ∈ s, c j • B j x‖ ≤ _
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add
    ((∑ j ∈ s, c j • A j).le_of_opNorm_le (hmodel s) (z))
    ((∑ j ∈ s, c j • (B j-A j)).le_of_opNorm_le (herr s hs') x))

/-- If the model arrows in every tail factor through a strongly vanishing
projection, then square-summable perturbations have compact evaluations.
The tail perturbation is given as its uniform finite operator-sum bound.
The proof gives the bound `C * ‖P n x‖ + r n * ‖x‖` before passing to the limit. -/
theorem compact_evaluation_of_projected_tails (x : H) (A B : ℕ → Operator H)
    (F : Coefficients → H) (c : Coefficients → ℕ → ℂ)
    (hc : ∀ a : Coefficients, ‖a‖ = 1 → ∀ i, ‖c a i‖ ≤ 1)
    (hs : ∀ a : Coefficients, HasSum (fun i => c a i • B i x) (F a))
    (C : ℝ) (hmodel : ∀ a : Coefficients, ‖a‖ = 1 → ∀ s : Finset ℕ,
      ‖∑ j ∈ s, c a j • A j‖ ≤ C)
    (P : ℕ → Operator H) (hP : Tendsto (fun n => P n x) atTop (𝓝 0))
    (hfactor : ∀ n j, n ≤ j → A j (P n x) = A j x)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (herr : ∀ n a, ‖a‖ = 1 → ∀ s : Finset ℕ, (∀ j ∈ s, n ≤ j) →
      ‖∑ j ∈ s, c a j • (B j - A j)‖ ≤ r n) :
    ∃ K : Set H, IsCompact K ∧ ∀ a : Coefficients, ‖a‖ = 1 → F a ∈ K := by
  apply compact_evaluation_of_tail_bounds F (fun i => B i x) c hc
    (fun n => C * ‖P n x‖ + r n * ‖x‖)
  · simpa only [norm_zero, mul_zero, zero_mul, add_zero] using
      (hP.norm.const_mul C).add (hr.mul_const ‖x‖)
  · intro n a ha
    apply le_of_tendsto (((hs a).tendsto_sum_nat.sub_const _).norm)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact finite_projected_tail_bound x (P n x) A B (c a) n m hm C (r n)
      (hmodel a ha) (hfactor n) (herr n a ha)

/-- Compactness of both evaluation maps arising from the same synthesis map.
Taking adjoints transports its series, the model bound, and the perturbation
bound isometrically. -/
theorem compact_evaluations_of_projected_tails (U : Coefficients →L[ℂ] Operator H)
    (A B : ℕ → Operator H)
    (hs : ∀ a : Coefficients, HasSum (fun i => a i • B i) (U a))
    (C : ℝ) (hmodel : ∀ a : Coefficients, ‖a‖ = 1 → ∀ s : Finset ℕ,
      ‖∑ j ∈ s, a j • A j‖ ≤ C)
    (P Q : ℕ → Operator H)
    (hP : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 0))
    (hQ : ∀ x, Tendsto (fun n => Q n x) atTop (𝓝 0))
    (hfactor : ∀ n j, n ≤ j → ∀ x, A j (P n x) = A j x)
    (hfactor' : ∀ n j, n ≤ j → ∀ x, (A j).adjoint (Q n x) = (A j).adjoint x)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (herr : ∀ n (a : Coefficients), ‖a‖ = 1 → ∀ s : Finset ℕ, (∀ j ∈ s, n ≤ j) →
      ‖∑ j ∈ s, a j • (B j - A j)‖ ≤ r n) :
    (∀ x : H, ∃ K : Set H, IsCompact K ∧ ∀ a : Coefficients, ‖a‖ = 1 → U a x ∈ K) ∧
    (∀ x : H, ∃ K : Set H, IsCompact K ∧ ∀ a : Coefficients, ‖a‖ = 1 → (U a).adjoint x ∈ K) := by
  have hc (a : Coefficients) (ha : ‖a‖=1) (i : ℕ) : ‖a i‖ ≤ 1 :=
    (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) a i).trans_eq ha
  constructor
  · intro x
    apply compact_evaluation_of_projected_tails x A B (fun a => U a x) (fun a i => a i)
      hc _ C hmodel P (hP x) (fun n j hj => hfactor n j hj x) r hr herr
    intro a
    let L := ContinuousLinearMap.apply ℂ H x
    simpa [L] using L.hasSum (hs a)
  · intro x
    apply compact_evaluation_of_projected_tails x (fun j => (A j).adjoint) (fun j => (B j).adjoint)
      (fun a => (U a).adjoint x) (fun a i => conj (a i))
      (fun a ha i => by simpa using hc a ha i) _ C _ Q (hQ x)
      (fun n j hj => hfactor' n j hj x) r hr _
    · intro a
      let L := ContinuousLinearMap.apply ℂ H x
      let R : Operator H →L⋆[ℂ] Operator H := ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
      have hh := R.hasSum (hs a)
      simpa [L, R, map_smulₛₗ] using L.hasSum hh
    · intro a ha s
      have eq : (∑ j ∈ s, a j • A j).adjoint = ∑ j ∈ s, conj (a j) • (A j).adjoint := by simp [map_smulₛₗ]
      rw [← eq, LinearIsometryEquiv.norm_map]
      exact hmodel a ha s
    · intro n a ha s h
      have eq : (∑ j ∈ s, a j • (B j-A j)).adjoint =
          ∑ j ∈ s, conj (a j) • ((B j).adjoint-(A j).adjoint) := by simp [map_smulₛₗ]
      rw [← eq, LinearIsometryEquiv.norm_map]
      exact herr n a ha s h

/-- Geometric decay on a dense union of tensor levels suffices for strong
decay of uniformly contractive prefix projections on the completion. -/
theorem tendsto_zero_of_dense_geometric_bounds (P : ℕ → Operator H) (hP : ∀ n, ‖P n‖ ≤ 1)
    (D : Set H) (hdense : Dense D) (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (hD : ∀ y ∈ D, ∃ m : ℕ, ∀ n ≥ m, ‖P n y‖ ≤ q^(n-m) * ‖y‖) :
    ∀ x : H, Tendsto (fun n => P n x) atTop (𝓝 0) := by
  intro x
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hdense x) (ε/2) (half_pos hε)
  obtain ⟨m,hm⟩ := hD y hy
  have hg : Tendsto (fun n => q^(n-m) * ‖y‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').comp
      (tendsto_sub_atTop_nat m)).mul_const ‖y‖
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max m N, fun n hn => ?_⟩
  have hdiff : dist (P n x) (P n y) ≤ dist x y := by
    simpa only [dist_eq_norm, ← map_sub, one_mul] using (P n).le_of_opNorm_le (hP n) (x-y)
  have hy' := (hm n (le_trans (le_max_left ..) hn)).trans_lt (hN n (le_trans (le_max_right ..) hn))
  rw [dist_zero_right]
  rw [← dist_zero_right (P n y)] at hy'
  linarith [dist_triangle (P n x) (P n y) 0, dist_zero_right (P n x)]

/-- A summable majorant for the operator differences yields the uniform
vanishing tail bounds needed for both evaluations. -/
theorem exists_perturbation_tail_bound (A B : ℕ → Operator H)
    (e : ℕ → ℝ) (he : Summable e) (hB : ∀ i, ‖B i-A i‖ ≤ e i) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ n (a : Coefficients), ‖a‖ = 1 →
      ∀ s : Finset ℕ, (∀ j ∈ s, n ≤ j) → ‖∑ j ∈ s, a j • (B j - A j)‖ ≤ r n := by
  let r (n : ℕ) := (∑' i, e i) - ∑ i ∈ Finset.range n, e i
  refine ⟨r,?_,?_⟩
  · simpa [r] using he.hasSum.tendsto_sum_nat.const_sub (∑' i, e i)
  · intro n a ha s h
    have hdis : Disjoint (Finset.range n) s := by
      apply Finset.disjoint_left.mpr
      intro i hi hsi
      exact (Nat.not_lt_of_ge (h i hsi)) (Finset.mem_range.mp hi)
    have hsum := he.sum_le_tsum ((Finset.range n) ∪ s) (fun j _ => (norm_nonneg _).trans (hB j))
    rw [Finset.sum_union hdis] at hsum
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := e) ?_).trans ?_)
    · intro i _
      have ha' := (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) a i).trans_eq ha
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha').trans (hB i)
    · dsimp [r]; linarith

/-- The two finite-tail inequalities entering the spaceability assembly,
for the original and adjoint arrows simultaneously. -/
theorem finite_evaluation_tails (A B P Q : ℕ → Operator H)
    (C : ℝ) (hC : 0 ≤ C) (hmodel : ∀ a : Coefficients, ‖a‖ = 1 → ∀ s : Finset ℕ,
      ‖∑ j ∈ s, a j • A j‖ ≤ C)
    (hP : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 0))
    (hQ : ∀ x, Tendsto (fun n => Q n x) atTop (𝓝 0))
    (hfactor : ∀ n j, n≤j → ∀ x, A j (P n x) = A j x)
    (hfactor' : ∀ n j, n≤j → ∀ x, (A j).adjoint (Q n x) = (A j).adjoint x)
    (e : ℕ → ℝ) (he : Summable e) (hB : ∀ i, ‖B i-A i‖ ≤ e i) :
    ∀ x : H, ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ n (a : Coefficients), ‖a‖=1 →
      ∀ᶠ m in atTop,
        ‖(∑ i ∈ Finset.range m, a i • B i x) - ∑ i ∈ Finset.range n, a i • B i x‖ ≤ t n ∧
        ‖(∑ i ∈ Finset.range m, conj (a i) • (B i).adjoint x) -
          ∑ i ∈ Finset.range n, conj (a i) • (B i).adjoint x‖ ≤ t n := by
  obtain ⟨r,hr,herr⟩ := exists_perturbation_tail_bound A B e he hB
  intro x
  refine ⟨fun n => C*‖P n x‖+C*‖Q n x‖+r n*‖x‖,?_,?_⟩
  · simpa using (((hP x).norm.const_mul C).add ((hQ x).norm.const_mul C)).add (hr.mul_const ‖x‖)
  · intro n a ha
    filter_upwards [eventually_ge_atTop n] with m hm
    constructor
    · have h := finite_projected_tail_bound x (P n x) A B a n m hm C (r n) (hmodel a ha)
        (fun j hj => hfactor n j hj x) (herr n a ha)
      linarith [mul_nonneg hC (norm_nonneg (Q n x))]
    · have h := finite_projected_tail_bound x (Q n x) (fun j => (A j).adjoint)
        (fun j => (B j).adjoint) (fun j => conj (a j)) n m hm C (r n)
        (fun s => by
          have eq : (∑ j ∈ s, a j • A j).adjoint = ∑ j ∈ s, conj (a j) • (A j).adjoint := by simp [map_smulₛₗ]
          rw [← eq, LinearIsometryEquiv.norm_map]; exact hmodel a ha s)
        (fun j hj => hfactor' n j hj x)
        (fun s hs => by
          have eq : (∑ j ∈ s, a j • (B j-A j)).adjoint =
              ∑ j ∈ s, conj (a j) • ((B j).adjoint-(A j).adjoint) := by simp [map_smulₛₗ]
          rw [← eq, LinearIsometryEquiv.norm_map]; exact herr n a ha s hs)
      linarith [mul_nonneg hC (norm_nonneg (P n x))]

end Ubiquitous.WeakClosure
