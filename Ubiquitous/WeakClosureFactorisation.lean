import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Exact factorisation from approximate coefficient pairs

Analytic iteration used in the final section of the manuscript.  The Hilbert tensor
construction supplies the weakly null approximate pairs and the vanishing mixed terms.
The theorems below promote precisely those data to an exact representing pair, with the
geometric constant from the manuscript. -/

noncomputable section

open Filter
open scoped Topology

namespace Ubiquitous.WeakClosure

/-- An improvement which halves the residual and costs at most its square root in the
parameter metric produces an exact preimage with a quantitative distance bound. -/
theorem exact_of_halving {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MetricSpace Y]
    (F : X → Y) (hF : Continuous F) (z : Y) (x₀ : X)
    (improve : ∀ x : X, ∃ y : X, dist x y ≤ Real.sqrt (dist (F x) z) ∧
      dist (F y) z ≤ (1 / 2 : ℝ) * dist (F x) z) :
    ∃ x, F x = z ∧ dist x₀ x ≤ Real.sqrt (dist (F x₀) z) / (1 - Real.sqrt (1 / 2 : ℝ)) := by
  classical
  choose next hmove hresidual using improve
  let xs : ℕ → X := fun n => Nat.rec x₀ (fun _ x => next x) n
  have hz : xs 0 = x₀ := rfl
  have hs (n : ℕ) : xs (n+1) = next (xs n) := rfl
  have hb (n : ℕ) : dist (F (xs n)) z ≤ dist (F x₀) z * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [hs, pow_succ]
      calc
        _ ≤ (1/2 : ℝ) * dist (F (xs n)) z := hresidual _
        _ ≤ (1/2 : ℝ) * (dist (F x₀) z * (1/2 : ℝ)^n) := by gcongr
        _ = _ := by ring
  have hpow (n : ℕ) : Real.sqrt ((1 / 2 : ℝ) ^ n) = Real.sqrt (1/2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have step (n : ℕ) : dist (xs n) (xs (n+1)) ≤
      Real.sqrt (dist (F x₀) z) * Real.sqrt (1/2 : ℝ)^n := by
    calc
      _ ≤ Real.sqrt (dist (F (xs n)) z) := by rw [hs]; exact hmove _
      _ ≤ Real.sqrt (dist (F x₀) z * (1/2 : ℝ)^n) := Real.sqrt_le_sqrt (hb n)
      _ = _ := by rw [Real.sqrt_mul dist_nonneg, hpow]
  have hq : Real.sqrt (1/2 : ℝ) < 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2), Real.sqrt_nonneg (1/2 : ℝ)]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq step)
  have hr : Tendsto (fun n => dist (F (xs n)) z) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) hb
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul (dist (F x₀) z)
  exact ⟨x, tendsto_nhds_unique ((hF.tendsto x).comp hx) (tendsto_iff_dist_tendsto_zero.mpr hr),
    by simpa only [hz] using dist_le_of_le_geometric_of_tendsto₀ _ _ hq step hx⟩

/-- The factorisation criterion for an additive-in-each-variable coefficient map.
For each nonzero target the approximants represent it to within a quarter of its norm,
with the vector bounds and vanishing cross terms obtained in the paper. -/
theorem exact_vector_factorisation {H D : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    [NormedAddCommGroup D] (Φ : H → H → D)
    (hcont : Continuous fun p : H × H => Φ p.1 p.2)
    (hleft : ∀ x u y, Φ (x+u) y = Φ x y + Φ u y)
    (hright : ∀ x y v, Φ x (y+v) = Φ x y + Φ x v)
    (hseed : ∀ r : D, r ≠ 0 → ∃ u v : ℕ → H,
      (∀ n, ‖u n‖ ≤ Real.sqrt ‖r‖ ∧ ‖v n‖ ≤ Real.sqrt ‖r‖ ∧
        ‖Φ (u n) (v n) - r‖ ≤ ‖r‖ / 4) ∧
      (∀ y, Tendsto (fun n => Φ (u n) y) atTop (𝓝 0)) ∧
      (∀ x, Tendsto (fun n => Φ x (v n)) atTop (𝓝 0))) (d : D) :
    ∃ x y : H, Φ x y = d ∧ ‖x‖ * ‖y‖ ≤ (Real.sqrt ‖d‖ / (1 - Real.sqrt (1/2 : ℝ)))^2 := by
  have h0 : Φ 0 0 = 0 := by
    have h := hleft 0 0 0
    simpa only [zero_add, left_eq_add] using h
  have hr (p : H × H) : ∃ t : H × H,
      dist p t ≤ Real.sqrt (dist (Φ p.1 p.2) d) ∧
      dist (Φ t.1 t.2) d ≤ (1/2 : ℝ) * dist (Φ p.1 p.2) d := by
    let r := d - Φ p.1 p.2
    have hn : dist (Φ p.1 p.2) d = ‖r‖ := by rw [dist_comm, dist_eq_norm]
    by_cases hz : r = 0
    · exact ⟨p, by simp [hn, hz], by simp [hn, hz]⟩
    obtain ⟨u, v, huv, h₁, h₂⟩ := hseed r hz
    have hpos : 0 < ‖r‖ / 8 := div_pos (norm_pos_iff.mpr hz) (by norm_num)
    have small₁ := (Metric.tendsto_nhds.mp (h₁ p.2)) (‖r‖ / 8) hpos
    have small₂ := (Metric.tendsto_nhds.mp (h₂ p.1)) (‖r‖ / 8) hpos
    obtain ⟨n, hn₁, hn₂⟩ := (small₁.and small₂).exists
    simp only [dist_zero_right] at hn₁ hn₂
    refine ⟨(p.1+u n, p.2+v n), ?_, ?_⟩
    · rw [hn, Prod.dist_eq]
      simpa [dist_eq_norm, max_le_iff] using And.intro (huv n).1 (huv n).2.1
    · rw [hn, dist_eq_norm]
      have he : Φ (p.1+u n) (p.2+v n) - d =
          (Φ (u n) (v n) - r) + (Φ (u n) p.2 + Φ p.1 (v n)) := by
        rw [hleft, hright, hright]; dsimp [r]; abel
      change ‖Φ (p.1+u n) (p.2+v n) - d‖ ≤ _
      rw [he]
      have h := norm_add_le (Φ (u n) (v n)-r) (Φ (u n) p.2 + Φ p.1 (v n))
      linarith [norm_add_le (Φ (u n) p.2) (Φ p.1 (v n)), (huv n).2.2]
  obtain ⟨p, hp, hb⟩ := exact_of_halving (fun q : H × H => Φ q.1 q.2) hcont d (0,0) hr
  simp only [Prod.dist_eq, dist_zero_left, h0] at hb
  obtain ⟨hx, hy⟩ := max_le_iff.mp hb
  exact ⟨p.1, p.2, hp, by rw [pow_two]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)⟩

end Ubiquitous.WeakClosure
