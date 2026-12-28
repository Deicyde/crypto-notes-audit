import Std

/- Standalone certificate for the last counting step in Note 219.
   Rounds remaining are counted backwards. The histories can be adaptive. -/
namespace Windows

def tail : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _+1 => 1
  | m+1, j+1 => tail m j + tail m (j+1)

theorem mono (m j : Nat) : tail m j ≤ tail m (j+1) := by
  induction m generalizing j with
  | zero => cases j <;> simp [tail]
  | succ m ih =>
    cases j with
    | zero => simp [tail]
    | succ j => exact Nat.add_le_add (ih j) (ih (j+1))

theorem count_bound (m j : Nat) : tail m j ≤ 2^m := by
  induction m generalizing j with
  | zero => cases j <;> simp [tail]
  | succ m ih =>
    cases j with
    | zero => simp [tail]
    | succ j =>
      rw [tail, Nat.pow_succ]
      have a := ih j
      have b := ih (j+1)
      omega

def fee (m j : Nat) := tail m (j+1) - tail m j

theorem fee_eq (m j : Nat) : tail m j + fee m j = tail m (j+1) := by
  exact Nat.add_sub_of_le (mono m j)

def total (m : Nat) (Y : List Nat) : Nat → Nat
  | 0 => 0
  | j+1 => total m Y j + fee m j * Y.count j

theorem extra (m j r : Nat) (Y : List Nat) :
    total m (j::Y) r = total m Y r + (if j < r then fee m j else 0) := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [total,total,ih]
    by_cases e : j = r
    · subst j
      simp [Nat.mul_add, Nat.add_assoc]
    · rw [List.count_cons_of_ne e]
      split <;> split <;> omega

theorem cap (D b m r : Nat) (Y : List Nat) (few : ∀ j < r, D * Y.count j ≤ b) :
    D * total m Y r ≤ b * tail m r := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [total,Nat.mul_add,← fee_eq m r, Nat.mul_add]
    apply Nat.add_le_add (ih (fun j h => few j (by omega)))
    rw [Nat.mul_left_comm, Nat.mul_comm b]
    exact Nat.mul_le_mul_left _ (few r (by omega))

def mass (m : Nat) (L : List Nat) := (L.map (tail m)).sum

/-- Parent levels, left levels, right levels, then one j for each
exceptional element at positive level j+1. -/
inductive Split (r : Nat) : List Nat → List Nat → List Nat → List Nat → Prop
  | nil : Split r [] [] [] []
  | bottom {L A B Y} : Split r L A B Y → Split r (0::L) (0::A) (0::B) Y
  | left {L A B Y j} : Split r L A B Y → j < r →
      Split r ((j+1)::L) (j::A) ((j+1)::B) Y
  | right {L A B Y j} : Split r L A B Y → j < r →
      Split r ((j+1)::L) ((j+1)::A) (j::B) Y
  | wait {L A B Y j} : Split r L A B Y → j < r →
      Split r ((j+1)::L) ((j+1)::A) ((j+1)::B) (j::Y)

theorem balance {r : Nat} {L A B Y} (h : Split r L A B Y) (m : Nat) :
    mass m A + mass m B = mass (m+1) L + total m Y r := by
  induction h with
  | nil =>
    simp only [mass,List.map_nil,List.sum_nil,Nat.zero_add]
    induction r with
    | zero => rfl
    | succ r ih => simp [total,← ih]
  | bottom _ ih =>
    simp only [mass, List.map_cons, List.sum_cons,tail, Nat.zero_add] at *
    omega
  | left _ _ ih | right _ _ ih =>
    simp only [mass,List.map_cons,List.sum_cons,tail] at *
    omega
  | @wait L A B Y j _ hj ih =>
    rw [extra]
    simp only [hj, ↓reduceIte]
    have a := fee_eq m j
    simp only [mass, List.map_cons, List.sum_cons,tail] at *
    omega

/-- Maximum cumulative cost in a subtree. Round i has allowance i / D. -/
def charge (N r : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => 2 * charge N r m + 4 * (N-m) * tail m r

/-- Each leaf counts its actual support. Only the number supported at
level zero needs a separate upper bound. Neither branch is preferred. -/
inductive Tree (n r N D : Nat) : Nat → List Nat → Nat → Nat → Prop
  | leaf {L u} : D*u ≤ D * mass 0 L + 2*(N+1)*n → Tree n r N D 0 L u (if n < 2^r*u then 1 else 0)
  | fork {L A B Y m a b f g} : Split r L A B Y →
      (∀ j < r, D * Y.count j ≤ 4*(N-m)*n) →
      Tree n r N D m A a f → Tree n r N D m B b g →
      Tree n r N D (m+1) L (a+b) (f+g)

theorem account {n r N D m u f : Nat} {L} (h : Tree n r N D m L u f) :
    D*u ≤ D*mass m L + (charge N r m + 2^m*(2*(N+1)))*n := by
  induction h with
  | leaf e => simpa [charge] using e
  | @fork L A B Y m a b f g pair few _ _ ih₁ ih₂ =>
    have pay := cap _ _ m _ _ few
    rw [Nat.mul_right_comm (4*(N-m)) n] at pay
    have cost := Nat.add_le_add ih₁ ih₂
    rw [Nat.mul_add]
    apply Nat.le_trans cost
    rw [Nat.add_add_add_comm, ← Nat.mul_add, balance pair, Nat.mul_add, charge, Nat.pow_succ]
    apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left pay _) _)
    exact Nat.le_of_eq (by grind)

#print axioms balance
#print axioms cap
#print axioms account

-- Exponential bound on the binomial tail, with no division.
theorem fourth (m j : Nat) : 4^(m+1) * tail m j ≤ 4^j * 5^m := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp [tail]
    | succ j =>
      simp only [tail, Nat.pow_zero, Nat.mul_one]
      exact Nat.le_pow (by omega)
  | succ m ih =>
    cases j with
    | zero => simp [tail]
    | succ j =>
      rw [tail, Nat.pow_succ 4 (m+1), Nat.pow_succ 5 m]
      calc
        _ = 4 * (4^(m+1)*tail m j + 4^(m+1)*tail m (j+1)) := by grind
        _ ≤ 4 * (4^j * 5^m + 4^(j+1) * 5^m) := Nat.mul_le_mul_left _ (Nat.add_le_add (ih j) (ih (j+1)))
        _ = _ := by rw [Nat.pow_succ 4 j]; grind

theorem loss (N m r : Nat) (le : m ≤ N) :
    charge N r m + 2^m * ((N-m)*(N-m+1)) ≤ 2^m * (N*(N+1)) := by
  induction m with
  | zero => simp [charge]
  | succ m ih =>
    have prev := ih (by omega)
    have small := Nat.mul_le_mul_left (4*(N-m)) (count_bound m r)
    have he : N-m = N-(m+1)+1 := by omega
    rw [charge,Nat.pow_succ]
    calc
      _ ≤ (2 * charge N r m + 4 * (N-m) * 2^m) + 2^m * 2 * ((N-(m+1))*(N-(m+1)+1)) :=
        Nat.add_le_add_right (Nat.add_le_add_left small _) _
      _ = 2 * (charge N r m + 2^m * ((N-m)*(N-m+1))) := by rw [he]; grind
      _ ≤ 2 * (2^m * (N*(N+1))) := Nat.mul_le_mul_left _ prev
      _ = _ := by ac_rfl

def denom (r : Nat) := 64 * r * 4^r
def budget (r : Nat) :=
  denom r * tail (5*r) r + charge (5*r) r (5*r) + 2^(5*r) * (2*(5*r+1))

theorem ratio (r : Nat) (h : 4 ≤ r) : 8*2^r * tail (5*r) r ≤ 2^(5*r) := by
  have ex : 2 * 3125^r ≤ 4096^r := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.pow_add, Nat.pow_add 4096, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have main := Nat.mul_le_mul_left (2^r) (fourth (5*r) r)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^(5*r) from Nat.pow_pos (by decide))
  calc
    _ = 2 * (2^r * (4^(5*r+1) * tail (5*r) r)) := by rw [Nat.pow_succ]; grind
    _ ≤ 2 * (2^r * (4^r * 5^(5*r))) := Nat.mul_le_mul_left _ main
    _ = 2 * (8^r * 3125^r) := by rw [Nat.pow_mul 5,← Nat.mul_assoc (2^r),← Nat.mul_pow]
    _ = 8^r * (2 * 3125^r) := by ac_rfl
    _ ≤ 8^r * 4096^r := Nat.mul_le_mul_left _ ex
    _ = _ := by rw [← Nat.mul_pow,← Nat.mul_pow,Nat.pow_mul]

#print axioms fourth
#print axioms loss
#print axioms ratio

theorem overhead (r : Nat) (h : 4 ≤ r) :
    8 * 2^r * ((5*r+1)*(5*r+2)) ≤ denom r := by
  have grows : 4*r ≤ 2^r := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction k with
    | zero => decide
    | succ k ih =>
      rw [← Nat.add_assoc, Nat.pow_succ]
      omega
  have bound : (5*r+1)*(5*r+2) ≤ 32*r*r := by
    have h2 := Nat.mul_le_mul_right r h
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc]
    grind
  calc
    _ ≤ 8 * 2^r * (32*r*r) := Nat.mul_le_mul_left _ bound
    _ = 64*r*(2^r*(4*r)) := by grind
    _ ≤ 64*r*(2^r*2^r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ grows)
    _ = denom r := by rw [← Nat.mul_pow]; rfl

theorem large (r : Nat) (h : 4 ≤ r) : 4 * 2^r * budget r ≤ denom r * 2^(5*r) := by
  have u := Nat.mul_le_mul_left (denom r) (ratio r h)
  have v := Nat.mul_le_mul_left (2^(5*r)) (overhead r h)
  have w := loss (5*r) (5*r) r (Nat.le_refl _)
  simp only [Nat.sub_self,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] at w
  have f : charge (5*r) r (5*r) + 2^(5*r)*(2*(5*r+1)) ≤ 2^(5*r)*((5*r+1)*(5*r+2)) := by
    exact Nat.le_trans (Nat.add_le_add_right w _) (Nat.le_of_eq (by grind))
  have one : 8*2^r * budget r ≤ 2*(denom r*2^(5*r)) := by
    unfold budget
    rw [Nat.add_assoc, Nat.mul_add]
    calc
      _ ≤ 8*2^r*(denom r * tail (5*r) r) + 8*2^r*(2^(5*r)*((5*r+1)*(5*r+2))) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ f) _
      _ = denom r * (8*2^r*tail (5*r) r) + 2^(5*r) * (8*2^r*((5*r+1)*(5*r+2))) := by ac_rfl
      _ ≤ denom r * 2^(5*r) + 2^(5*r) * denom r := Nat.add_le_add u v
      _ = _ := by rw [Nat.mul_comm (2^(5*r)),Nat.two_mul]
  rw [Nat.mul_assoc] at one ⊢
  omega

theorem all_budgets (r : Nat) (h : 1 ≤ r) :
    1024 * 2^r * budget r ≤ 289 * (denom r * 2^(5*r)) := by
  by_cases e : 4 ≤ r
  · have g := large r e
    rw [Nat.mul_assoc] at g ⊢
    omega
  · have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with a | a | a <;> subst r <;> decide

theorem initial (m n r : Nat) : mass m (List.replicate n r) = n * tail m r := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [List.replicate_succ, Nat.succ_mul]
    simp only [mass,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- Sum of the actual supports over all 2^(5r) branch histories, including
history-dependent witnesses and exceptional sets. -/
theorem support {n r u f : Nat} (hr : 1 ≤ r)
    (tree : Tree n r (5*r) (denom r) (5*r) (List.replicate n r) u f) :
    1024 * 2^r * u ≤ 289 * n * 2^(5*r) := by
  have dpos : 0 < denom r := Nat.mul_pos (Nat.mul_pos (by decide) hr) (Nat.pow_pos (by decide))
  have act := account tree
  rw [initial] at act
  have lim : denom r * u ≤ budget r * n := by
    exact Nat.le_trans act (Nat.le_of_eq (by unfold budget; grind))
  apply Nat.le_of_mul_le_mul_left _ dpos
  calc
    _ = 1024*2^r * (denom r*u) := by ac_rfl
    _ ≤ 1024*2^r * (budget r*n) := Nat.mul_le_mul_left _ lim
    _ = 1024*2^r * budget r*n := by ac_rfl
    _ ≤ 289 * (denom r * 2^(5*r))*n := Nat.mul_le_mul_right _ (all_budgets r hr)
    _ = _ := by ac_rfl

theorem failures {n r N D m u f : Nat} {L} (h : Tree n r N D m L u f) :
    n*f ≤ 2^r*u := by
  induction h with
  | leaf _ => split <;> simp <;> omega
  | fork _ _ _ _ a b =>
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add a b

/-- At most 289 out of 1024 histories fail, counted with multiplicity. -/
theorem histories {n r u f : Nat} (hn : 0 < n) (hr : 1 ≤ r)
    (tree : Tree n r (5*r) (denom r) (5*r) (List.replicate n r) u f) :
    1024 * f ≤ 289 * 2^(5*r) := by
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = 1024 * (n*f) := by ac_rfl
    _ ≤ 1024 * (2^r*u) := Nat.mul_le_mul_left _ (failures tree)
    _ = 1024 * 2^r * u := by ac_rfl
    _ ≤ 289 * n * 2^(5*r) := support hr tree
    _ = _ := by ac_rfl

#print axioms overhead
#print axioms large
#print axioms all_budgets
#print axioms support
#print axioms histories
end Windows
