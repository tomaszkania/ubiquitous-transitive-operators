import Ubiquitous.DensityModels
import Ubiquitous.StrongStarTests

/-! # Strong-star approximation inside the unit ball -/

noncomputable section
open scoped BigOperators
namespace Ubiquitous.Density

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem small_error {r b M ε : ℝ} {n : ℕ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hbM : b ≤ M) (hε : 0 < ε) (hn : M^2 / ε^2 < (n : ℝ))
    (h : r^2 = b^2 / (n+1 : ℝ)) : r < ε := by
  have hn' := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn
  have hd : 0 < (n+1 : ℝ) := by positivity
  have hsq : b^2 ≤ M^2 := (sq_le_sq₀ hb (hb.trans hbM)).mpr hbM
  apply (sq_lt_sq₀ hr hε.le).mp
  rw [h, div_lt_iff₀ hd]
  nlinarith [sq_pos_of_pos hε]

/-- The same transitive contraction approximates the prescribed operator and
its adjoint on all vectors in a finite test set. -/
theorem approximate_finite_tests {T : Operator H} (hT : Transitive T)
    (hH : ¬ Module.Finite ℂ H) {x₀ : H} (hx₀ : x₀ ≠ 0)
    (A : Operator H) (hA : ‖A‖ ≤ 1) (F : Finset H) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Operator H, ‖S‖ ≤ 1 ∧ Transitive S ∧ ∀ x ∈ F,
      ‖(S-A) x‖ < ε ∧ ‖(S.adjoint-A.adjoint) x‖ < ε := by
  classical
  let E := Submodule.span ℂ ((F ∪ F.image A ∪ F.image A.adjoint : Finset H) : Set H)
  letI : FiniteDimensional ℂ E := Module.Finite.span_of_finite ℂ (Finset.finite_toSet _)
  have hmem {x : H} (hx : x ∈ F) : x ∈ E ∧ A x ∈ E ∧ A.adjoint x ∈ E := by
    refine ⟨Submodule.subset_span ?_,Submodule.subset_span ?_,Submodule.subset_span ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  let M := 1 + ∑ x ∈ F, ‖x‖
  have hM : 0 < M := by dsimp [M]; positivity
  have hbound {x : H} (hx : x ∈ F) : ‖x‖ ≤ M := by
    have hl := Finset.single_le_sum (f := fun x : H => ‖x‖) (fun y _ => norm_nonneg y) hx
    dsimp [M]
    linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (M^2 / (ε/2)^2)
  obtain ⟨J,hJ⟩ := exists_isometry_fixing hH E (diagonalIsometry n)
  let C := compression E A
  let N := realise J (forward C n)
  have hN : ‖N‖ ≤ 1 := (realise_norm_le J _).trans
    ((forward_norm_le C n).trans ((compression_norm_le E A).trans hA))
  let η := (ε/4)/M
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨P,hP,hPN⟩ := approximate_block hT hH hx₀ C n J hη
  obtain ⟨Q,hQ,hQt,hQN⟩ := contract_approximant P N hP hN
  have hqn : ‖Q-N‖ ≤ 2*η := hQN.trans (by linarith)
  have hqn' : ‖Q.adjoint-N.adjoint‖ ≤ 2*η := by simpa only [← map_sub, LinearIsometryEquiv.norm_map] using hqn
  have htransfer {V W : Operator H} (hv : ‖V-W‖ ≤ 2*η) {x : H} (hx : x ∈ F) :
      ‖V x-W x‖ ≤ ε/2 := by
    calc
      _ ≤ ‖V-W‖ * ‖x‖ := (V-W).le_opNorm x
      _ ≤ (2*η)*M := mul_le_mul hv (hbound hx) (norm_nonneg _) (by positivity)
      _ = ε/2 := by dsimp [η]; field_simp; ring
  refine ⟨Q,hQ,hQt,fun x hx => ?_⟩
  obtain ⟨hxE,hAx,hAx'⟩ := hmem hx
  let y : E := ⟨x,hxE⟩
  have hj (z : E) : J (normalisedDiagonal n z) = (z : H) := hJ z
  have hC : (C y : H) = A x := by
    change ((E.orthogonalProjectionOnto (⟨A x,hAx⟩ : E) : E) : H) = A x
    rw [E.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hC' : (C.adjoint y : H) = A.adjoint x := by
    dsimp [C]
    rw [compression_adjoint]
    change ((E.orthogonalProjectionOnto (⟨A.adjoint x,hAx'⟩ : E) : E) : H) = A.adjoint x
    rw [E.orthogonalProjectionOnto_mem_subspace_eq_self]
  have herr := normalisedDiagonal_errors C n y
  have hc : ‖C‖ ≤ 1 := (compression_norm_le E A).trans hA
  have hc' : ‖C.adjoint‖ ≤ 1 := by simpa using hc
  have hb (B : Operator E) (hB : ‖B‖ ≤ 1) : ‖B y‖ ≤ M :=
    (B.le_opNorm y).trans ((by simpa using mul_le_mul_of_nonneg_right hB (norm_nonneg y) :
      ‖B‖ * ‖y‖ ≤ ‖y‖).trans (hbound hx))
  have hnx : ‖N x-A x‖ < ε/2 := by
    rw [← hC, show x = J (normalisedDiagonal n y) from (hj y).symm, ← hj (C y)]
    change ‖realise J _ (J _) - J _‖ < _
    rw [realise_embedding, ← J.map_sub, J.norm_map]
    exact small_error (norm_nonneg _) (norm_nonneg _) (hb C hc) (half_pos hε) hn herr.1
  have hnx' : ‖N.adjoint x-A.adjoint x‖ < ε/2 := by
    rw [← hC', show x = J (normalisedDiagonal n y) from (hj y).symm, ← hj (C.adjoint y)]
    change ‖(realise J _).adjoint (J _) - J _‖ < _
    rw [realise_adjoint, realise_embedding, ← J.map_sub, J.norm_map]
    exact small_error (norm_nonneg _) (norm_nonneg _) (hb C.adjoint hc') (half_pos hε) hn herr.2
  constructor
  · change ‖Q x-A x‖ < ε
    exact (norm_sub_le_norm_sub_add_norm_sub (Q x) (N x) (A x)).trans_lt
      ((add_lt_add_of_le_of_lt (htransfer hqn hx) hnx).trans_eq (add_halves ε))
  · change ‖Q.adjoint x-A.adjoint x‖ < ε
    exact (norm_sub_le_norm_sub_add_norm_sub (Q.adjoint x) (N.adjoint x) (A.adjoint x)).trans_lt
      ((add_lt_add_of_le_of_lt (htransfer hqn' hx) hnx').trans_eq (add_halves ε))

/-- A single transitive seed suffices for relative strong-star density in the
closed contraction ball. No separability assumption is needed. -/
theorem strongStarDensity_of_transitive [Nontrivial H] {T : Operator H}
    (hT : Transitive T) (hH : ¬ Module.Finite ℂ H) : Claims.strongStarDensity H := by
  obtain ⟨x₀,hx₀⟩ := exists_ne (0 : H)
  exact strongStarDensity_of_finite_tests (approximate_finite_tests hT hH hx₀)

end Ubiquitous.Density
