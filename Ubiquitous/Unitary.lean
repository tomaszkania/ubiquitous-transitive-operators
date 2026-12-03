import Ubiquitous.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.FunProp

/-! # Normal operators and the category of transitive contractions

Disjoint continuous functions of a normal operator with two spectral points
produce a nonzero proper invariant kernel. The last result transfers Eisner's
residuality statement for unitaries to meagreness of transitive contractions.
-/

noncomputable section
namespace Ubiquitous
open Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

omit [CompleteSpace H] in
private theorem not_transitive_scalar (r : ℂ) (hinf : ¬FiniteDimensional ℂ H) :
    ¬Transitive (algebraMap ℂ (Operator H) r) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let M := Submodule.span ℂ {x}
  intro h
  have hxM : x ∈ M := Submodule.subset_span (by simp)
  have := h M M.closed_of_finiteDimensional (by
    intro z hz
    exact M.smul_mem r hz)
  rcases this with hm | hm
  · rw [hm] at hxM
    exact hx hxM
  · exact hinf (Module.Finite.of_surjective M.subtype
      (fun z => ⟨⟨z, by rw [hm]; trivial⟩, rfl⟩))

omit [CompleteSpace H] [Nontrivial H] in
private theorem not_transitive_of_zero_product (T A B : Operator H)
    (hA : A ≠ 0) (hB : B ≠ 0) (hz : A * B = 0) (hc : Commute A T) :
    ¬Transitive T := by
  intro h
  have hi : Set.MapsTo T (A.toLinearMap.ker : Set H) (A.toLinearMap.ker : Set H) := by
    intro z hz
    change A z = 0 at hz
    change A (T z) = 0
    have he := DFunLike.congr_fun hc.eq z
    change A (T z) = T (A z) at he
    rw [he, hz, map_zero]
  rcases h A.toLinearMap.ker A.isClosed_ker hi with hk | hk
  · apply hB
    ext z
    have he := DFunLike.congr_fun hz z
    have hm : B z ∈ A.toLinearMap.ker := he
    rwa [hk] at hm
  · apply hA
    ext z
    have hm : z ∈ A.toLinearMap.ker := by rw [hk]; trivial
    exact hm

/-- An infinite-dimensional complex Hilbert space admits no transitive normal operator. -/
theorem not_transitive_of_isStarNormal (T : Operator H) (hn : IsStarNormal T)
    (hinf : ¬FiniteDimensional ℂ H) : ¬Transitive T := by
  let : ContinuousFunctionalCalculus ℂ (Operator H) IsStarNormal := IsStarNormal.instContinuousFunctionalCalculus
  by_cases hs : ∃ a : ℂ, spectrum ℂ T ⊆ {a}
  · obtain ⟨a, ha⟩ := hs
    rw [CFC.eq_algebraMap_of_spectrum_subset_singleton T a ha hn]
    exact not_transitive_scalar a hinf
  have hnsub (a : ℂ) : ¬spectrum ℂ T ⊆ {a} := fun hh => hs ⟨a, hh⟩
  obtain ⟨a, ha, _⟩ := Set.not_subset.mp (hnsub 0)
  obtain ⟨b, hb, hba⟩ := Set.not_subset.mp (hnsub a)
  have hpos : 0 < dist b a := dist_pos.mpr hba
  let r : ℝ := dist b a / 2
  let f : ℂ → ℂ := fun z => ((max 0 (r - dist z a) : ℝ) : ℂ)
  let g : ℂ → ℂ := fun z => ((max 0 (dist z a - r) : ℝ) : ℂ)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hfa : f a ≠ 0 := by simp [f, r, max_eq_right (by positivity : 0 ≤ dist b a / 2), hpos.ne']
  have hgb : g b ≠ 0 := by
    have hd : 0 < dist b a - r := by dsimp [r]; linarith
    change (↑(max 0 (dist b a - r)) : ℂ) ≠ 0
    rw [max_eq_right hd.le]
    exact_mod_cast hd.ne'
  have nonzero (u : ℂ → ℂ) (hu : Continuous u) (z : ℂ) (hzt : z ∈ spectrum ℂ T)
      (hnz : u z ≠ 0) : cfc u T ≠ 0 := by
    intro h
    have hh : cfc u T = cfc (fun _ : ℂ => 0) T := by simpa using h
    exact hnz (eqOn_of_cfc_eq_cfc hh hu.continuousOn continuousOn_const hn hzt)
  apply not_transitive_of_zero_product T (cfc f T) (cfc g T)
    (nonzero f hf a ha hfa) (nonzero g hg b hb hgb)
  · rw [← cfc_mul f g T hf.continuousOn hg.continuousOn]
    have he (z : ℂ) : f z * g z = 0 := by
      by_cases hz : dist z a ≤ r
      · simp [g, max_eq_left (sub_nonpos.mpr hz)]
      · simp [f, max_eq_left (sub_nonpos.mpr (le_of_not_ge hz))]
    simp_rw [he]
    exact cfc_const_zero ℂ T
  · simpa only [cfc_id ℂ T hn] using cfc_commute_cfc f id T

/-- The category conclusion under the residuality theorem for unitaries. -/
theorem isMeagre_transitiveContractions_of_unitary_residual
    (hinf : ¬FiniteDimensional ℂ H)
    (heisner : {t : WOTBall H | t.val.toCLM ∈ unitary (Operator H)} ∈ residual (WOTBall H)) :
    IsMeagre (transitiveContractions H) := by
  apply Filter.mem_of_superset heisner
  intro t ht
  exact not_transitive_of_isStarNormal _ (isStarNormal_of_mem_unitary ht) hinf

end Ubiquitous
