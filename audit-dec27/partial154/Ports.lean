import Std

/- An odd ternary relation from three disjoint triples. The same
   Boolean variable appears on the two ends of every internal pair. -/
namespace Audit154.Ports

def bit (b : Bool) : Nat := if b then 1 else 0

def One (a b c : Bool) : Prop := bit a + bit b + bit c = 1

def Gate (a b c : Bool) : Prop :=
  ∃ x y z : Bool, One a x y ∧ One b x z ∧ One c y z

def carry (a b : Bool) : Bool := a == b

theorem gate_iff (a b c : Bool) : Gate a b c ↔ c = carry a b := by
  cases a <;> cases b <;> cases c <;> simp [Gate, One, bit, carry, Bool.exists_bool]

def zeros : List Bool → Nat
  | [] => 0
  | x :: xs => (1 - bit x) + zeros xs

/-- The first gate uses a,b and the same bit h as the next port.
    The index counts gates, so there are exactly three times as
    many triples and nine times as many vertices. -/
inductive Chain : List Bool → Nat → Prop where
  | last {a b c} : Gate a b c → Chain [a,b,c] 1
  | next {a b h xs n} : Gate a b h → Chain (h :: xs) n → Chain (a :: b :: xs) (n + 1)

theorem invariant {a b c : Bool} (g : Gate a b c) (xs : List Bool) :
    zeros (a :: b :: xs) % 2 = zeros (c :: xs) % 2 := by
  rw [gate_iff] at g
  subst c
  cases a <;> cases b <;> simp [zeros,bit,carry] <;> omega

theorem necessary {xs : List Bool} {n : Nat} (h : Chain xs n) :
    xs.length = n + 2 ∧ zeros xs % 2 = 0 := by
  induction h with
  | @last a b c g =>
    have eq := invariant g [c]
    cases c <;> simp [zeros,bit] at eq ⊢ <;> omega
  | @next a b h xs n g _ ih =>
    rw [invariant g]
    exact ⟨by simp at ih ⊢; omega, ih.2⟩

theorem sufficient (n : Nat) (positive : 0 < n) (xs : List Bool)
    (len : xs.length = n + 2) (even : zeros xs % 2 = 0) : Chain xs n := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    match xs with
    | [] | [_] | [_,_] => simp at len <;> omega
    | a :: b :: c :: rest =>
      have g : Gate a b (carry a b) := (gate_iff ..).mpr rfl
      rw [invariant g] at even
      cases n with
      | zero =>
        have nil : rest = [] := by simp at len; exact len
        subst rest
        apply Chain.last
        rw [gate_iff]
        cases c <;> cases h : carry a b <;> simp [h,zeros,bit] at even ⊢
      | succ n =>
        exact Chain.next g (ih (by omega) _ (by simp at len ⊢; omega) even)

theorem criterion {n : Nat} (positive : 0 < n) (xs : List Bool) :
    Chain xs n ↔ xs.length = n + 2 ∧ zeros xs % 2 = 0 :=
  ⟨necessary, fun h => sufficient n positive xs h.1 h.2⟩

#print axioms gate_iff
#print axioms invariant
#print axioms necessary
#print axioms sufficient
#print axioms criterion
end Audit154.Ports
