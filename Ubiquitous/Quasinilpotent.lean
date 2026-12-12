import Ubiquitous.AdaptiveTower
import Ubiquitous.Spectral
import Ubiquitous.HilbertBasis

/-! # A quasinilpotent transitive contraction from the modified tower

Once the nilpotence index of a level is known, the next tolerance can be
chosen to make that power of the limit arbitrarily small. This is the
quasi-nilpotence in Lemma 3.7(iii).
-/
open Polynomial IspMinimal
noncomputable section
namespace Ubiquitous

theorem exists_quasinilpotent_transitive_contraction :
    ∃ T : Operator ℓ2, ‖T‖ ≤ 1 ∧ Transitive T ∧ spectralRadius ℂ T = 0 := by
  let c (n : ℕ) (s : Level) : ℝ :=
    (1 / (n+1 : ℝ))^s.q / (2 * (ell (X^s.q) + 1))
  have hc (n : ℕ) (s : Level) : 0 < c n s := by
    have := ell_nonneg (X ^ s.q)
    dsimp [c]
    positivity
  let m (_ : ℕ) (_ : Level) : ℕ := 2
  have hm (n : ℕ) (s : Level) : 0 < m n s := by decide
  let a := controlledTower c hc m hm
  obtain ⟨J,T,_,hT,h1,htr⟩ := controlled_limit c hc m hm
  refine ⟨T,h1,htr,spectralRadius_zero_of_small_powers T ?_⟩
  intro r hr
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
  let s := chosenLevel c hc m hm n
  let τ := (chosenLevel c hc m hm (n+1)).τ
  have hτ : 0 < τ := (chosenLevel c hc m hm (n+1)).τ_pos
  have hcap : τ ≤ c n s := (chosenLevel_control c hc m hm n).1
  let p : ℂ[X] := X ^ s.q
  have hcost : 2 * (ell p * τ) ≤ (1 / (n+1 : ℝ)) ^ s.q := by
    have hd : 0 < 2*(ell p + 1) := by have := ell_nonneg p; linarith
    have h := (le_div_iff₀ hd).mp hcap
    nlinarith
  have hnorm := hT.aeval_norm n p
  change ‖aeval T p‖ ≤ ‖aeval s.T p‖ + 2*(ell p*τ) at hnorm
  simp only [p, map_pow, aeval_X, s.block.pow_eq_zero, norm_zero, zero_add] at hnorm
  refine ⟨s.q, s.one_le_q, hnorm.trans (hcost.trans ?_)⟩
  exact pow_le_pow_left₀ (by positivity) hn.le _

end Ubiquitous
