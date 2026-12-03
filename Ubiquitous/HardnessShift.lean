import Ubiquitous.Basic
import Ubiquitous.HardnessRows

/-! # The successor partial isometry of a binary array

An edge joins consecutive marked positions in one row. The operator is
constructed as output synthesis composed with input analysis on the Hilbert
space of square-summable coefficients on the actual edge set. -/

noncomputable section

namespace Ubiquitous

open Function Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The two columns are consecutive marked positions in the designated row. -/
def RowEdge (ω : BinaryArray) (i j k : ℕ) : Prop :=
  ω i j = true ∧ ω i k = true ∧ j < k ∧ ∀ l, j < l → l < k → ω i l = false

theorem RowEdge.unique_target {ω : BinaryArray} {i j k l : ℕ}
    (h : RowEdge ω i j k) (g : RowEdge ω i j l) : k = l := by
  obtain ⟨_, hk, hjk, hn⟩ := h
  obtain ⟨_, hl, hjl, hm⟩ := g
  rcases lt_trichotomy k l with hh | hh | hh
  · exact False.elim (by simpa [hk] using hm k hjk hh)
  · exact hh
  · exact False.elim (by simpa [hl] using hn l hjl hh)

theorem RowEdge.unique_source {ω : BinaryArray} {i j k l : ℕ}
    (h : RowEdge ω i j l) (g : RowEdge ω i k l) : j = k := by
  obtain ⟨hj, _, hjl, hn⟩ := h
  obtain ⟨hk, _, hkl, hm⟩ := g
  rcases lt_trichotomy j k with hh | hh | hh
  · exact False.elim (by simpa [hk] using hn k hh hkl)
  · exact hh
  · exact False.elim (by simpa [hj] using hm j hh hjl)

/-- Edges as triples (row, initial column, terminal column). -/
abbrev RowEdges (ω : BinaryArray) := {t : ℕ × ℕ × ℕ // RowEdge ω t.1 t.2.1 t.2.2}

def edgeSource {ω : BinaryArray} (t : RowEdges ω) : ℕ × ℕ := (t.val.1, t.val.2.1)

def edgeTarget {ω : BinaryArray} (t : RowEdges ω) : ℕ × ℕ := (t.val.1, t.val.2.2)

theorem edgeSource_injective (ω : BinaryArray) : Injective (@edgeSource ω) := by
  rintro ⟨⟨i,j,k⟩, h⟩ ⟨⟨p,q,l⟩, g⟩ he
  obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp he
  obtain rfl := h.unique_target g
  rfl

theorem edgeTarget_injective (ω : BinaryArray) : Injective (@edgeTarget ω) := by
  rintro ⟨⟨i,j,k⟩, h⟩ ⟨⟨p,q,l⟩, g⟩ he
  obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp he
  obtain rfl := h.unique_source g
  rfl

/-- The isometric synthesis map for any orthonormal family. -/
def onSynthesis {ι : Type*} {u : ι → H} (hu : Orthonormal ℂ u) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] H := hu.orthogonalFamily.linearIsometry.toContinuousLinearMap

theorem onSynthesis_single {ι : Type*} [DecidableEq ι] {u : ι → H}
    (hu : Orthonormal ℂ u) (i : ι) : onSynthesis hu (lp.single 2 i 1) = u i := by
  simp [onSynthesis, LinearIsometry.toSpanSingleton_apply]

theorem onSynthesis_adjoint_apply {ι : Type*} {u : ι → H}
    (hu : Orthonormal ℂ u) (z : H) (i : ι) : ((onSynthesis hu).adjoint z) i = inner ℂ (u i) z := by
  classical
  calc ((onSynthesis hu).adjoint z) i = inner ℂ (lp.single 2 i (1 : ℂ)) ((onSynthesis hu).adjoint z) := by
          rw [lp.inner_single_left]; simp
       _ = inner ℂ (u i) z := by rw [ContinuousLinearMap.adjoint_inner_right, onSynthesis_single]

/-- The partial isometry maps each source vector to the corresponding target. -/
def successorShift {e : ℕ × ℕ → H} (he : Orthonormal ℂ e) (ω : BinaryArray) : Operator H :=
  (onSynthesis (he.comp edgeTarget (edgeTarget_injective ω))).comp
    (onSynthesis (he.comp edgeSource (edgeSource_injective ω))).adjoint

theorem successorShift_norm_le_one {e : ℕ × ℕ → H} (he : Orthonormal ℂ e) (ω : BinaryArray) :
    ‖successorShift he ω‖ ≤ 1 := by
  unfold successorShift
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
                       (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _) zero_le_one
       _ = 1 := one_mul _

private theorem analysis_on_source {I J : Type*} {e : I → H} (he : Orthonormal ℂ e)
    (s : J → I) (hs : Injective s) (j : J) [DecidableEq J] :
    (onSynthesis (he.comp s hs)).adjoint (e (s j)) = lp.single 2 j 1 := by
  classical
  ext k
  rw [onSynthesis_adjoint_apply, lp.single_apply]
  by_cases hk : k = j
  · subst k; simp [he.norm_eq_one]
  · simp [orthonormal_iff_ite.mp he, hs.eq_iff, hk, Pi.single_eq_of_ne]

private theorem analysis_outside_sources {I J : Type*} {e : I → H} (he : Orthonormal ℂ e)
    (s : J → I) (hs : Injective s) (i : I) (hi : i ∉ range s) :
    (onSynthesis (he.comp s hs)).adjoint (e i) = 0 := by
  ext k
  rw [onSynthesis_adjoint_apply]
  exact he.inner_eq_zero (fun hk => hi ⟨k, hk⟩)

theorem successorShift_edge {e : ℕ × ℕ → H} (he : Orthonormal ℂ e) {ω : BinaryArray}
    (t : RowEdges ω) : successorShift he ω (e (edgeSource t)) = e (edgeTarget t) := by
  classical
  exact (congrArg (onSynthesis (he.comp edgeTarget (edgeTarget_injective ω)))
    (analysis_on_source he edgeSource (edgeSource_injective ω) t)).trans (onSynthesis_single _ t)

theorem successorShift_non_source {e : ℕ × ℕ → H} (he : Orthonormal ℂ e) {ω : BinaryArray}
    (i : ℕ × ℕ) (hi : i ∉ range (@edgeSource ω)) : successorShift he ω (e i) = 0 := by
  exact (congrArg (onSynthesis (he.comp edgeTarget (edgeTarget_injective ω)))
    (analysis_outside_sources he edgeSource (edgeSource_injective ω) i hi)).trans (map_zero _)

theorem successorShift_adjoint_edge {e : ℕ × ℕ → H} (he : Orthonormal ℂ e) {ω : BinaryArray}
    (t : RowEdges ω) : (successorShift he ω).adjoint (e (edgeTarget t)) = e (edgeSource t) := by
  classical
  rw [successorShift, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  exact (congrArg (onSynthesis (he.comp edgeSource (edgeSource_injective ω)))
    (analysis_on_source he edgeTarget (edgeTarget_injective ω) t)).trans (onSynthesis_single _ t)

theorem successorShift_adjoint_non_target {e : ℕ × ℕ → H} (he : Orthonormal ℂ e) {ω : BinaryArray}
    (i : ℕ × ℕ) (hi : i ∉ range (@edgeTarget ω)) : (successorShift he ω).adjoint (e i) = 0 := by
  rw [successorShift, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  exact (congrArg (onSynthesis (he.comp edgeSource (edgeSource_injective ω)))
    (analysis_outside_sources he edgeTarget (edgeTarget_injective ω) i hi)).trans (map_zero _)

theorem successorShift_adjoint_of_orthogonal {e : ℕ × ℕ → H} (he : Orthonormal ℂ e)
    (ω : BinaryArray) {z : H} (hz : ∀ i, inner ℂ (e i) z = 0) : (successorShift he ω).adjoint z = 0 := by
  have ha : (onSynthesis (he.comp edgeTarget (edgeTarget_injective ω))).adjoint z = 0 := by
    ext k
    rw [onSynthesis_adjoint_apply]
    exact hz _
  simp [successorShift, ha]

theorem successorShift_of_orthogonal {e : ℕ × ℕ → H} (he : Orthonormal ℂ e)
    (ω : BinaryArray) {z : H} (hz : ∀ i, inner ℂ (e i) z = 0) : successorShift he ω z = 0 := by
  have ha : (onSynthesis (he.comp edgeSource (edgeSource_injective ω))).adjoint z = 0 := by
    ext k
    rw [onSynthesis_adjoint_apply]
    exact hz _
  simp [successorShift, ha]

end Ubiquitous
