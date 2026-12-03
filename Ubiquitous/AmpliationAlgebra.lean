import Ubiquitous.Canonical

/-! # The algebra of operators lifted from a finite level -/

open Filter Set Topology IspMinimal
noncomputable section
namespace Ubiquitous.Ampliations

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  [∀ n, CompleteSpace (K n)] {V : ∀ n, K n →ₗᵢ[ℂ] K (n+1)}
  {J : ∀ n, K n →ₗᵢ[ℂ] H} (L : Ampliations V)

/-- Finite ampliations which also preserve the complex algebra operations. -/
structure AlgebraMaps (L : Ampliations V) where
  hom : ∀ n, Operator (K n) →ₐ[ℂ] Operator (K (n+1))
  agrees : ∀ n A, hom n A = L.up n A

variable (Q : AlgebraMaps L)

def iterHom {b n : ℕ} (h : b ≤ n) : Operator (K b) →ₐ[ℂ] Operator (K n) :=
  Nat.leRecOn h (fun {k} F => (Q.hom k).comp F) (AlgHom.id ℂ _)

theorem iterHom_apply {b n : ℕ} (h : b ≤ n) (A : Operator (K b)) :
    iterHom L Q h A = L.iter h A := by
  induction n,h using Nat.le_induction with
  | base => simp [iterHom,Nat.leRecOn_self,L.iter_same]
  | succ n h ih =>
    rw [iterHom,Nat.leRecOn_succ h,L.iter_succ h]
    exact (Q.agrees _ _).trans (congrArg (L.up n) ih)

/-- The map to the completion is a unital algebra homomorphism. -/
def hatHom (hJ : IsEmbed V J) (b : ℕ) : Operator (K b) →ₐ[ℂ] Operator H where
  toFun := L.hat hJ b
  map_zero' := by
    apply eq_of_agree_on_tail hJ b
    intro n h v
    rw [L.hat_action hJ _ h,← iterHom_apply L Q h,map_zero]
    simp
  map_one' := by
    apply eq_of_agree_on_tail hJ b
    intro n h v
    rw [L.hat_action hJ _ h,← iterHom_apply L Q h,map_one]
    rfl
  map_add' A B := by
    apply eq_of_agree_on_tail hJ b
    intro n h v
    rw [ContinuousLinearMap.add_apply,L.hat_action hJ _ h,L.hat_action hJ _ h,L.hat_action hJ _ h]
    simp only [← iterHom_apply L Q h,map_add,ContinuousLinearMap.add_apply]
  map_mul' A B := by
    apply eq_of_agree_on_tail hJ b
    intro n h v
    change L.hat hJ b (A*B) (J n v) = L.hat hJ b A (L.hat hJ b B (J n v))
    rw [L.hat_action hJ _ h,L.hat_action hJ _ h,L.hat_action hJ _ h]
    simp only [← iterHom_apply L Q h,map_mul]
    rfl
  commutes' c := by
    apply eq_of_agree_on_tail hJ b
    intro n h v
    rw [L.hat_action hJ _ h,← iterHom_apply L Q h,AlgHom.commutes]
    simp [Algebra.algebraMap_eq_smul_one]

include Q in
theorem hat_aeval (hJ : IsEmbed V J) (b : ℕ) (A : Operator (K b)) (p : Polynomial ℂ) :
    L.hat hJ b (Polynomial.aeval A p) = Polynomial.aeval (L.hat hJ b A) p :=
  (Polynomial.aeval_algHom_apply (hatHom L Q hJ b) _ _).symm

end Ubiquitous.Ampliations
