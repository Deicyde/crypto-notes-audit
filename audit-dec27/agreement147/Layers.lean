import Std

/- Edges of a chain are numbered from zero. A true flag marks a change
   in the tuple of all values exposed so far. -/
namespace Chain147

def cuts (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => cuts f i + (f i).toNat

/-- The potential counts how many gates in this layer have reached their
    preferred output. It may reset when an earlier value changes. -/
structure Stage (previous current : Nat → Bool) (width : Nat) where
  potential : Nat → Nat
  bound : ∀ i, potential i ≤ width
  progress : ∀ i, previous i = false → potential i + (current i).toNat ≤ potential (i+1)

variable {previous current : Nat → Bool} {width : Nat}

theorem account (s : Stage previous current width) (n : Nat) :
    cuts current n ≤ (width+1)*cuts previous n + s.potential n := by
  induction n with
  | zero => simp [cuts]
  | succ i ih =>
    simp only [cuts, Nat.mul_add]
    have b := s.bound i
    cases h : previous i
    · have step := s.progress i h
      simp only [Bool.toNat_false, Nat.mul_zero]
      omega
    · simp only [Bool.toNat_true, Nat.mul_one]
      have small : (current i).toNat ≤ 1 := by cases current i <;> decide
      omega

theorem stage_bound (s : Stage previous current width) (n : Nat) :
    cuts current n + 1 ≤ (width+1)*(cuts previous n + 1) := by
  have := account s n
  have := s.bound n
  rw [Nat.mul_add,Nat.mul_one]
  omega

inductive Layers : List Nat → (Nat → Bool) → Prop
  | start : Layers [] (fun _ => false)
  | next {a b : Nat → Bool} {w : Nat} {ws : List Nat} :
    Layers ws a → Stage a b w → Layers (w::ws) b

def capacity : List Nat → Nat
  | [] => 1
  | w :: ws => (w+1)*capacity ws

theorem product_bound {ws : List Nat} (ls : Layers ws current) (n : Nat) :
    cuts current n + 1 ≤ capacity ws := by
  induction ls with
  | start =>
    have zero : cuts (fun _ => false) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [cuts,ih]
    simp [zero,capacity]
  | next _ s ih => exact Nat.le_trans (stage_bound s n) (Nat.mul_le_mul_left _ ih)

theorem balance (p q : Nat) (h : p+2 ≤ q) :
    (p+1)*(q+1) < (p+2)*q := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul]
  omega

theorem split (p : Nat) (h : 2 ≤ p) : p+1 < 2*p := by omega

#print axioms account
#print axioms stage_bound
#print axioms product_bound
#print axioms balance
#print axioms split
end Chain147
