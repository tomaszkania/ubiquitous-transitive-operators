/-
Adapted from Minimal/Lemma2Setup.lean. Copyright (c) 2026 Anthropic, PBC.
Released under Apache 2.0. See vendor/anthropic/LICENSE and NOTICE.
Modification: export the rectangular coordinates of the cyclic chain.
-/
import Minimal.Lemma2Setup

/-! The proof of the upstream chain lemma determines the powers on each
column. The spaceability proof needs that identity in its conclusion. -/

open Polynomial Module IspMinimal
noncomputable section
namespace Ubiquitous

theorem exists_chain_coordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (L Φ : E →L[ℂ] E) (q D : ℕ) (hq : 1 ≤ q) (_hD : 1 ≤ D) (hc : Commute Φ L)
    (hL : L ^ q = 0) (hΦ : Φ ^ D = 0) (hfin : finrank ℂ E = q * D) (e : E)
    (hspan : Submodule.span ℂ
      (Set.range fun p : Fin q × Fin D => (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e)) = ⊤) :
    ∃ R : E →L[ℂ] E, ∀ ε : ℂ, ε ≠ 0 →
      IsBlock (L + ε • R) (q * D) ∧ (L + ε • R) ^ q = ε • Φ ∧
      ∀ a i : ℕ, a < q → ((L + ε • R) ^ a) ((Φ ^ i) e) = (L ^ a) ((Φ ^ i) e) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hcard : Fintype.card (Fin (r + 1) × Fin D) = finrank ℂ E := by
    rw [hfin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (r + 1) × Fin D) ℂ E,
      ∀ p, b p = (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e) :=
    ⟨basisOfTopLeSpanOfCardEqFinrank _ hspan.ge hcard, fun p => by
      rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩
  obtain ⟨R, hR⟩ : ∃ R : E →L[ℂ] E, ∀ p : Fin (r + 1) × Fin D,
      R (b p) = if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0 :=
    ⟨LinearMap.toContinuousLinearMap (b.constr ℂ fun p : Fin (r + 1) × Fin D =>
      if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0), fun p => by
      rw [LinearMap.coe_toContinuousLinearMap', Basis.constr_basis]⟩
  -- (1)
  have h1 : ∀ a i : ℕ, a < r + 1 →
      R ((L ^ a) ((Φ ^ i) e)) = if a = r then (Φ ^ (i + 1)) e else 0 := by
    intro a i ha
    by_cases hi : i < D
    · have := hR (⟨a, ha⟩, ⟨i, hi⟩)
      rw [hb] at this
      exact this
    · have hi0 : Φ ^ i = 0 := pow_eq_zero_of_le (by omega) hΦ
      have hi1 : Φ ^ (i + 1) = 0 := pow_eq_zero_of_le (by omega) hΦ
      simp [hi0, hi1]
  refine ⟨R, fun ε hε => ?_⟩
  set T : E →L[ℂ] E := L + ε • R with hT
  have hTapp : ∀ v, T v = L v + ε • R v := fun v => rfl
  have hpow : ∀ (A : E →L[ℂ] E) (n : ℕ) (v : E), (A ^ (n + 1)) v = A ((A ^ n) v) := by
    intro A n v
    rw [pow_succ']
    rfl
  -- (2)
  have h2 : ∀ a i : ℕ, a < r + 1 → (T ^ a) ((Φ ^ i) e) = (L ^ a) ((Φ ^ i) e) := by
    intro a i
    induction a with
    | zero => intro _; simp
    | succ a ih =>
      intro ha
      rw [hpow, ih (by omega), hTapp, h1 a i (by omega), ite_eq_right (by omega), smul_zero, add_zero,
        hpow]
  -- (3)
  have h3 : ∀ i : ℕ, (T ^ (r + 1)) ((Φ ^ i) e) = ε • (Φ ^ (i + 1)) e := by
    intro i
    rw [hpow, h2 r i (by omega), hTapp, h1 r i (by omega), ite_eq_left rfl, ← hpow, hL]
    simp
  -- (4)
  have h4 : T ^ (r + 1) = ε • Φ := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    rintro ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
    rw [hb]
    change (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = ε • Φ ((L ^ a) ((Φ ^ i) e))
    have e1 : (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = (T ^ a) ((T ^ (r + 1)) ((Φ ^ i) e)) := by
      rw [← h2 a i ha]
      change (T ^ (r + 1) * T ^ a) _ = (T ^ a * T ^ (r + 1)) _
      rw [← pow_add, ← pow_add, add_comm]
    have e2 : Φ ((L ^ a) ((Φ ^ i) e)) = (L ^ a) ((Φ ^ (i + 1)) e) := by
      rw [hpow]
      change (Φ * L ^ a) _ = (L ^ a * Φ) _
      rw [(hc.pow_right a).eq]
    rw [e1, e2, h3, map_smul, h2 a (i + 1) ha]
  refine ⟨?_, h4, h2⟩
  -- (5)
  have h5 : T ^ ((r + 1) * D) = 0 := by
    rw [pow_mul, h4, _root_.smul_pow, hΦ, smul_zero]
  -- (6)
  refine isBlock_of_cyclic (x0 := e) hfin h5 ?_
  let F : ℂ[X] →ₗ[ℂ] E :=
    { toFun := fun f => aeval T f e
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  have hF : (⊤ : Submodule ℂ E) ≤ LinearMap.range F := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨⟨⟨a, ha⟩, ⟨i, hi⟩⟩, rfl⟩
    refine ⟨(ε⁻¹ ^ i) • X ^ (a + (r + 1) * i), ?_⟩
    rw [map_smul]
    change (ε⁻¹ ^ i) • aeval T (X ^ (a + (r + 1) * i) : ℂ[X]) e = (L ^ a) ((Φ ^ i) e)
    rw [map_pow, aeval_X, pow_add, pow_mul, h4, _root_.smul_pow]
    change (ε⁻¹ ^ i) • (T ^ a) ((ε ^ i) • (Φ ^ i) e) = _
    rw [map_smul, smul_smul, ← mul_pow, inv_mul_cancel₀ hε, one_pow, one_smul, h2 a i ha]
  intro ξ
  exact hF (Submodule.mem_top (x := ξ))


variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

theorem exists_block_coordinates (T : K →L[ℂ] K) (q : ℕ) (hT : IsBlock T q) (hq : 1 ≤ q)
    (u : Fin (d + 1) → ℂ) (hu : (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1) (η : ℂ) (hη : η ≠ 0) :
    ∃ e : Pw d K, Submodule.span ℂ
      (Set.range fun p : Fin q × Fin (d+1) =>
        (lift d T ^ (p.1 : ℕ)) ((yOp T u η ^ (p.2 : ℕ)) e)) = ⊤ ∧
      ∃ R : Pw d K →L[ℂ] Pw d K, ∀ ε : ℂ, ε ≠ 0 →
      IsBlock (lift d T + ε • R) (q * (d+1)) ∧ (lift d T + ε • R) ^ q = ε • yOp T u η ∧
      ∀ a j : ℕ, a < q → ((lift d T + ε • R) ^ a) ((yOp T u η ^ j) e) =
        (lift d T ^ a) ((yOp T u η ^ j) e) := by
  have hT0 := hT.pow_eq_zero
  have hfin := hT.finrank_eq
  obtain ⟨x0, hcyc, -⟩ := hT
  have hspan := span_lift_yOp T q x0 (span_pow_of_cyclic hT0 hcyc) u η hη
  refine ⟨sing 0 x0, hspan, ?_⟩
  exact exists_chain_coordinates (lift d T) (yOp T u η) q (d + 1) hq (by omega)
    (yOp_commute T u η) (by rw [lift_pow, hT0, lift_zero]) (yOp_pow_eq_zero T q hT0 u η hu)
    (by rw [finrank_Pw, hfin]) (sing 0 x0)
    hspan

end Ubiquitous
