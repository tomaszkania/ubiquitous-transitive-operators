import Ubiquitous.Basic

/-! # The top power of a rectangular Krylov chain -/

noncomputable section

namespace Ubiquitous.Spaceability

/-- The weighted rectangular Krylov chain gives its full top-power identity.
The spanning and coordinate assumptions are the data exported by the strengthened
finite block construction. The proof does not choose a new chain operator. -/
theorem rectangular_top_power {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y S : E →L[ℂ] E) (q D : ℕ) (hq : 1 ≤ q) (hD : 1 ≤ D) (ε : ℂ) (e : E)
    (hc : Commute y x) (hx : x^q = 0) (hy : y^D = 0) (hS : S^q = ε • y)
    (hspan : Submodule.span ℂ (Set.range fun ij : Fin q × Fin D =>
      (x ^ ij.1.val) ((y ^ ij.2.val) e)) = ⊤)
    (hcoord : ∀ i j : ℕ, i < q → (S^i) ((y^j) e) = (x^i) ((y^j) e)) :
    S^(q*D-1) = ε^(D-1) • (x^(q-1) * y^(D-1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r+1 := ⟨q-1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, D = s+1 := ⟨D-1, by omega⟩
  have hnil : S ^ ((r+1)*(s+1)) = 0 := by rw [pow_mul, hS, _root_.smul_pow, hy, smul_zero]
  have htop : (r+1)*(s+1)-1 = r + (r+1)*s := by rw [Nat.mul_succ]; omega
  have hmix (i j : ℕ) : (x^r*y^s)*(x^i*y^j) = x^(r+i)*y^(s+j) := by
    calc
      (x^r*y^s)*(x^i*y^j) = x^r*(y^s*x^i)*y^j := by simp [mul_assoc]
      _ = x^r*(x^i*y^s)*y^j := by rw [((hc.pow_left s).pow_right i).eq]
      _ = x^(r+i)*y^(s+j) := by simp [pow_add, mul_assoc]
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.ext_on_range hspan
  rintro ⟨i,j⟩
  change (S^((r+1)*(s+1)-1)) ((x^i.val) ((y^j.val) e)) =
    ε^s • (((x^r*y^s)*(x^i.val*y^j.val)) e)
  rw [hmix]
  by_cases hi : i.val = 0
  · simp only [hi, pow_zero, one_apply_eq_self, Nat.add_zero]
    rw [htop, pow_add, pow_mul, hS, _root_.smul_pow, mul_apply_eq_comp, smul_apply, map_smul]
    change ε^s • (S^r) ((y^s*y^j.val) e) = ε^s • (x^r) ((y^(s+j.val)) e)
    rw [← pow_add, hcoord r (s+j.val) (by omega)]
  · have hx' : x^(r+i.val) = 0 := pow_eq_zero_of_le (by omega) hx
    have hs' : S^(((r+1)*(s+1)-1)+i.val) = 0 :=
      pow_eq_zero_of_le (by have : 0 < (r+1)*(s+1) := Nat.mul_pos (by omega) (by omega); omega) hnil
    rw [hx', zero_mul, zero_apply, smul_zero, ← hcoord i.val j.val i.isLt]
    change (S^((r+1)*(s+1)-1)*S^i.val) ((y^j.val) e) = 0
    rw [← pow_add, hs', zero_apply]

end Ubiquitous.Spaceability
