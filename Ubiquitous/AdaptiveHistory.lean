import Ubiquitous.AdaptiveTower

/-! # Choosing the next block from the full finite construction

All preceding spaces, operators, embeddings, multipliers and scale factors
are retained by the finite history. Each choice can therefore use numerical
bounds obtained only after the preceding interpolation problems were solved.
-/

noncomputable section
open IspMinimal

namespace Ubiquitous

/-- A finite initial segment ending at `a`, including all tensor coordinates. -/
inductive TowerHistory : ℕ → Level → Type 1
  | base : TowerHistory 0 baseLevel
  | snoc {n : ℕ} {a b : Level} (previous : TowerHistory n a)
      (link : Link n a b) (coordinates : StepCoordinates n a b link) :
      TowerHistory (n+1) b

namespace TowerHistory

/-- The positive levels with their original zero-based position in the prefix. -/
def positiveLevel : {n : ℕ} → {a : Level} → TowerHistory n a → Fin n → Level
  | _, _, .base => Fin.elim0
  | _, b, .snoc h _ _ => Fin.snoc (positiveLevel h) b

/-- The levels in chronological order, including both endpoints. -/
def levels : {n : ℕ} → {a : Level} → TowerHistory n a → List Level
  | _, _, .base => [baseLevel]
  | _, b, .snoc h _ _ => levels h ++ [b]

/-- Every stored transition includes the original embeddings and block parameters. -/
structure Transition where
  n : ℕ
  old : Level
  new : Level
  link : Link n old new
  coordinates : StepCoordinates n old new link

/-- The available transitions before the next tolerance is chosen. -/
def transitions : {n : ℕ} → {a : Level} → TowerHistory n a → List Transition
  | _, _, .base => []
  | _, _, .snoc h l c => transitions h ++ [⟨_,_,_,l,c⟩]

/-- Product of previous top exponents. The one-dimensional initial space
is excluded. The maximum supplies a positive denominator for every history. -/
def exponentProduct : {n : ℕ} → {a : Level} → TowerHistory n a → ℕ
  | _, _, .base => 1
  | _, b, .snoc h _ _ => exponentProduct h * max 1 (b.q - 1)

theorem exponentProduct_pos {n : ℕ} {a : Level} (h : TowerHistory n a) :
    0 < h.exponentProduct := by
  induction h with
  | base => exact Nat.zero_lt_one
  | snoc h l c ih =>
    exact Nat.mul_pos ih (Nat.zero_lt_one.trans_le (le_max_left _ _))

private theorem one_le_exponent {n : ℕ} {a b : Level} (l : Link n a b) :
    1 ≤ b.q - 1 := by
  have h : a.q < b.q := by simpa only [a.block.finrank_eq, b.block.finrank_eq] using l.rank_lt
  have := a.one_le_q
  omega

theorem last_exponent_dvd {n : ℕ} {a : Level} (h : TowerHistory (n+1) a) :
    a.q - 1 ∣ h.exponentProduct := by
  cases h with
  | snoc h l c =>
    change a.q - 1 ∣ h.exponentProduct * max 1 (a.q-1)
    rw [max_eq_right (one_le_exponent l)]
    exact dvd_mul_left _ _

end TowerHistory

/-- The extra divisor may use the complete finite history. Positivity of the
cap and divisor is recorded at the moment they are specified. -/
structure HistoryPolicy where
  cap : ∀ {n a}, TowerHistory n a → {r : ℝ // 0 < r}
  divisor : ∀ {n a}, TowerHistory n a → {k : ℕ // 0 < k}

namespace HistoryPolicy

variable (P : HistoryPolicy)

def requiredDivisor {n a} (h : TowerHistory n a) :=
  2 * h.exponentProduct * (P.divisor h).val

theorem requiredDivisor_pos {n a} (h : TowerHistory n a) :
    0 < P.requiredDivisor h :=
  Nat.mul_pos (Nat.mul_pos (by decide) h.exponentProduct_pos) (P.divisor h).property

def select {n a} (h : TowerHistory n a) :
    ControlledStep a n (P.cap h).val (P.requiredDivisor h) :=
  Classical.choice (exists_controlled_step a n _ (P.cap h).property _ (P.requiredDivisor_pos h))

def stages : (n : ℕ) → Σ a : Level, TowerHistory n a
  | 0 => ⟨baseLevel,.base⟩
  | n+1 =>
    let previous := stages n
    let s := P.select previous.2
    ⟨s.level,.snoc previous.2 s.link s.coordinates⟩

abbrev level (n : ℕ) : Level := (P.stages n).1
abbrev history (n : ℕ) : TowerHistory n (P.level n) := (P.stages n).2

theorem positiveLevel_history (n : ℕ) (i : Fin n) :
    (P.history n).positiveLevel i = P.level (i.val+1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change Fin.snoc (α := fun _ => Level) (P.history n).positiveLevel (P.level (n+1)) i = _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa using ih j

def link (n : ℕ) : Link n (P.level n) (P.level (n+1)) := (P.select (P.history n)).link

def coordinates (n : ℕ) : StepCoordinates n (P.level n) (P.level (n+1)) (P.link n) :=
  (P.select (P.history n)).coordinates

theorem tolerance_le (n : ℕ) : (P.level (n+1)).τ ≤ (P.cap (P.history n)).val :=
  (P.select (P.history n)).tol_le

theorem divisor_dvd (n : ℕ) : P.requiredDivisor (P.history n) ∣ (P.level (n+1)).q :=
  (P.select (P.history n)).dvd_dim

theorem extra_divisor_dvd (n : ℕ) : (P.divisor (P.history n)).val ∣ (P.level (n+1)).q :=
  (dvd_mul_left _ _).trans (P.divisor_dvd n)

theorem dimension_even (n : ℕ) : 2 ∣ (P.level (n+1)).q :=
  (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans (P.divisor_dvd n)

theorem dimension_lt (n : ℕ) : (P.level n).q < (P.level (n+1)).q := by
  simpa only [(P.level n).block.finrank_eq, (P.level (n+1)).block.finrank_eq]
    using (P.link n).rank_lt

theorem top_exponent_pos (n : ℕ) : 0 < (P.level (n+1)).q - 1 := by
  have := P.dimension_lt n
  have := (P.level n).one_le_q
  omega

theorem top_exponent_odd (n : ℕ) : Odd ((P.level (n+1)).q - 1) := by
  obtain ⟨k,hk⟩ := P.dimension_even n
  have := P.top_exponent_pos n
  exact ⟨k-1, by omega⟩

theorem dimension_dvd_next (n : ℕ) : (P.level n).q ∣ (P.level (n+1)).q :=
  ⟨(P.coordinates n).d+1, (P.coordinates n).dim_eq⟩

theorem dimension_dvd {i n : ℕ} (h : i ≤ n) : (P.level i).q ∣ (P.level n).q := by
  induction n, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih => exact ih.trans (P.dimension_dvd_next k)

/-- Each positive exponent divides every later dimension, beginning with
the dimension of the next block. -/
theorem top_exponent_dvd_later {i n : ℕ} (h : i+2 ≤ n) :
    (P.level (i+1)).q - 1 ∣ (P.level n).q := by
  have h₁ := (P.history (i+1)).last_exponent_dvd
  have h₂ : (P.history (i+1)).exponentProduct ∣ P.requiredDivisor (P.history (i+1)) :=
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact h₁.trans (h₂.trans ((P.divisor_dvd (i+1)).trans (P.dimension_dvd h)))

/-- Once a history has been selected, its prescribed inputs give an ordinary
controlled tower. Its levels agree with the levels stored by the history. -/
def capAt (n : ℕ) (_ : Level) := (P.cap (P.history n)).val
def divisorAt (n : ℕ) (_ : Level) := P.requiredDivisor (P.history n)
theorem capAt_pos (n : ℕ) (a : Level) : 0 < P.capAt n a := (P.cap (P.history n)).property
theorem divisorAt_pos (n : ℕ) (a : Level) : 0 < P.divisorAt n a := P.requiredDivisor_pos _

theorem chosenLevel_eq (n : ℕ) :
    chosenLevel P.capAt P.capAt_pos P.divisorAt P.divisorAt_pos n = P.level n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Classical.choice (exists_controlled_step
      (chosenLevel P.capAt P.capAt_pos P.divisorAt P.divisorAt_pos n) n
      (P.cap (P.history n)).val (P.cap (P.history n)).property
      (P.requiredDivisor (P.history n)) (P.requiredDivisor_pos _))).level = _
    rw [ih]
    rfl

private theorem minimum_le (k n : ℕ) (h : k ≤ n) : (P.level n).μmin ≤ (P.level k).μ := by
  induction n with
  | zero =>
    obtain rfl : k=0 := Nat.le_zero.mp h
    exact (P.level 0).μmin_le
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h₁ | rfl
    · rw [(P.link n).μmin_eq]
      exact (min_le_left _ _).trans (ih (by omega))
    · exact (P.level (n+1)).μmin_le

/-- The upstream limit theorem applied to the actual stored levels and
embeddings. The identifications in the stage estimates are definitional. -/
def tower : Tower where
  K := fun n => (P.level n).K
  T := fun n => (P.level n).T
  V := fun n => (P.link n).V
  Vm := fun n => (P.link n).Vm
  Vp := fun n => (P.link n).Vp
  τ := fun n => (P.level n).τ
  μ := fun n => (P.level n).μ
  τ_pos := fun n => (P.level n).τ_pos
  μ_pos := fun n => (P.level n).μ_pos
  τ_zero := rfl
  μ_zero := rfl
  τ_half := fun n => (P.link n).τ_half
  γ_le := fun n k h => (P.link n).γ_le.trans
    (mul_le_mul_of_nonneg_left (P.minimum_le k n h) (by positivity))
  norm_T := fun n => by
    have h₁ := (P.level n).norm_T
    have h₂ := (P.link n).τ_half
    have h₃ := (P.level (n+1)).τ_pos
    linarith
  inter := fun n => (P.link n).inter
  aeval_le := fun n => (P.link n).aeval_le
  Vm_V := fun n => (P.link n).Vm_V
  Vp_V := fun n => (P.link n).Vp_V
  pyth := fun n => (P.link n).pyth
  reach := fun n => (P.link n).reach
  split := fun n => (P.link n).split
  rank_lt := fun n => (P.link n).rank_lt

theorem limit :
    let a := P.tower
    ∃ (J : ∀ n, a.K n →ₗᵢ[ℂ] ℓ2) (T : Operator ℓ2),
      IsEmbed a.V J ∧ a.IsLimit J T ∧ ‖T‖ ≤ 1 ∧ Transitive T := by
  let a := P.tower
  obtain ⟨J,hJ⟩ := exists_embed a.K a.V a.rank_lt
  obtain ⟨T,hT⟩ := a.exists_limit J hJ
  exact ⟨J,T,hJ,hT,hT.norm_le,fun M hM hi =>
    a.no_invariant_subspace J hJ T hT M hM (fun _ hx => hi hx)⟩

end HistoryPolicy
end Ubiquitous
