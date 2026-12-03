import Ubiquitous.Coherent

/-! # Iterated diagonal ampliations -/

open Filter Set Topology IspMinimal
noncomputable section
namespace Ubiquitous

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  [∀ n, CompleteSpace (K n)]
  {V : ∀ n, K n →ₗᵢ[ℂ] K (n+1)} {J : ∀ n, K n →ₗᵢ[ℂ] H}

/-- One-step diagonal ampliations on a tower of embedded Hilbert spaces. -/
structure Ampliations (V : ∀ n, K n →ₗᵢ[ℂ] K (n+1)) where
  up : ∀ n, Operator (K n) → Operator (K (n+1))
  zero_eq : ∀ n, up n 0 = 0
  dist_le : ∀ n A B, ‖up n A-up n B‖ ≤ ‖A-B‖
  intertwine : ∀ n A v, up n A (V n v) = V n (A v)

namespace Ampliations
variable (L : Ampliations V)

def iter {b n : ℕ} (h : b ≤ n) (A : Operator (K b)) : Operator (K n) :=
  Nat.leRecOn h (fun {k} => L.up k) A

theorem iter_same (n : ℕ) (A : Operator (K n)) : L.iter (le_refl n) A = A :=
  Nat.leRecOn_self (C := fun k => Operator (K k)) (next := fun {k} => L.up k) A

theorem iter_succ {b n : ℕ} (h : b ≤ n) (A : Operator (K b)) :
    L.iter (Nat.le_succ_of_le h) A = L.up n (L.iter h A) :=
  Nat.leRecOn_succ (C := fun k => Operator (K k)) (next := fun {k} => L.up k) h A

theorem iter_dist_le {b n : ℕ} (h : b ≤ n) (A B : Operator (K b)) :
    ‖L.iter h A-L.iter h B‖ ≤ ‖A-B‖ := by
  induction n, h using Nat.le_induction with
  | base => simp [L.iter_same]
  | succ n h ih => rw [L.iter_succ h,L.iter_succ h]; exact (L.dist_le n _ _).trans ih

theorem iter_norm_le {b n : ℕ} (h : b ≤ n) (A : Operator (K b)) :
    ‖L.iter h A‖ ≤ ‖A‖ := by
  induction n, h using Nat.le_induction with
  | base => rw [L.iter_same]
  | succ n h ih =>
    rw [L.iter_succ h]
    have hu : ‖L.up n (L.iter h A)‖ ≤ ‖L.iter h A‖ := by
      simpa [L.zero_eq] using L.dist_le n (L.iter h A) 0
    exact hu.trans ih

theorem exists_hat (hJ : IsEmbed V J) (b : ℕ) (A : Operator (K b)) :
    ∃ B : Operator H, ‖B‖ ≤ ‖A‖ ∧
      ∀ n (h : b ≤ n) (v : K n), B (J n v) = J n (L.iter h A v) := by
  let A' (k : ℕ) := L.iter (Nat.le_add_right b k) A
  obtain ⟨B,hB,hact⟩ := exists_coherent_ampliation (isEmbed_tail hJ b) A'
    (by intro k v; dsimp [A']; rw [L.iter_succ (Nat.le_add_right b k)]; exact L.intertwine _ _ _)
    (norm_nonneg A) (fun k => L.iter_norm_le _ _)
  refine ⟨B,hB,?_⟩
  intro n hn v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hact k v

def hat (hJ : IsEmbed V J) (b : ℕ) (A : Operator (K b)) : Operator H :=
  (L.exists_hat hJ b A).choose

theorem hat_action (hJ : IsEmbed V J) {b n : ℕ} (A : Operator (K b)) (hn : b ≤ n)
    (v : K n) : L.hat hJ b A (J n v) = J n (L.iter hn A v) :=
  (L.exists_hat hJ b A).choose_spec.2 n hn v

/-- The extension preserves the operator norm. -/
theorem norm_hat (hJ : IsEmbed V J) (b : ℕ) (A : Operator (K b)) :
    ‖L.hat hJ b A‖ = ‖A‖ := by
  apply le_antisymm (L.exists_hat hJ b A).choose_spec.1
  apply A.opNorm_le_bound (norm_nonneg _)
  intro x
  have act := L.hat_action hJ A (le_refl b) x
  rw [L.iter_same] at act
  calc ‖A x‖ = ‖J b (A x)‖ := ((J b).norm_map _).symm
       _ = ‖L.hat hJ b A (J b x)‖ := congrArg norm act.symm
       _ ≤ ‖L.hat hJ b A‖ * ‖J b x‖ := (L.hat hJ b A).le_opNorm _
       _ = _ := by rw [(J b).norm_map]; rfl

theorem hat_dist_le (hJ : IsEmbed V J) (b : ℕ) (A B : Operator (K b)) :
    ‖L.hat hJ b A - L.hat hJ b B‖ ≤ ‖A-B‖ := by
  apply norm_sub_le_of_dense_tests (dense_stages (isEmbed_tail hJ b)) _ _ (norm_nonneg _)
  intro x hx
  obtain ⟨k,v,rfl⟩ := mem_iUnion.mp hx
  have hk := Nat.le_add_right b k
  rw [L.hat_action hJ A hk,L.hat_action hJ B hk,← map_sub,(J _).norm_map,(J _).norm_map]
  exact (L.iter hk A - L.iter hk B).le_of_opNorm_le (L.iter_dist_le hk _ _) v

/-- Equality of bounded operators can be tested on every level of any tail. -/
theorem eq_of_agree_on_tail (hJ : IsEmbed V J) (b : ℕ) (P Q : Operator H)
    (hag : ∀ n, b ≤ n → ∀ v, P (J n v) = Q (J n v)) : P = Q := by
  let s := ⋃ k, Set.range (J (b+k))
  have he : Set.EqOn P Q s := by
    intro x hx
    obtain ⟨k,v,rfl⟩ := Set.mem_iUnion.mp hx
    exact hag _ (Nat.le_add_right _ _) v
  exact ContinuousLinearMap.ext (fun x => he.closure P.continuous Q.continuous
    (dense_stages (isEmbed_tail hJ b) x))

theorem hat_up (hJ : IsEmbed V J) (b : ℕ) (A : Operator (K b)) :
    L.hat hJ (b+1) (L.up b A) = L.hat hJ b A := by
  apply eq_of_agree_on_tail hJ (b+1)
  intro k h v
  rw [L.hat_action hJ _ h,L.hat_action hJ _ ((Nat.le_succ _).trans h)]
  exact congrArg (fun A' : Operator (K k) => J _ (A' v))
    (Nat.leRecOn_succ_left (next := fun {i} => L.up i) A ((Nat.le_succ _).trans h) h)

end Ampliations
end Ubiquitous
