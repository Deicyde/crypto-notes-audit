import Std

/- All branch counts may depend on the transcript. Words are numbered
   by their binary value, so extending on the left by zero preserves
   all original indices. The modular test is "not divisible by p". -/
namespace Pad148

inductive Op | someQ | allQ | modQ deriving DecidableEq, Repr

def ones : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat + ones bs

def test (p : Nat) : Op → List Bool → Bool
  | .someQ, xs => xs.any id
  | .allQ, xs => xs.all id
  | .modQ, xs => decide (ones xs % p ≠ 0)

def neutral : Op → Bool
  | .allQ => true
  | _ => false

theorem neutral_branch (p : Nat) (q : Op) (xs : List Bool) :
    test p q (neutral q :: xs) = test p q xs := by
  cases q <;> simp [test,neutral,ones]

def tab (f : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n+1 => f n :: tab f n

theorem truncate (p : Nat) (q : Op) (f g : Nat → Bool) (m n : Nat) (le : m ≤ n)
    (h : ∀ i < n, g i = if i < m then f i else neutral q) :
    test p q (tab g n) = test p q (tab f m) := by
  induction n with
  | zero => simp [show m = 0 by omega,tab]
  | succ n ih =>
    by_cases eq : m = n+1
    · subst m
      have same (k : Nat) (bound : k ≤ n+1) : tab g k = tab f k := by
        induction k with
        | zero => rfl
        | succ k step =>
          have lt : k < n+1 := by omega
          rw [tab,tab,h k lt,ite_eq_left lt,step (by omega)]
      rw [same (n+1) (Nat.le_refl _)]
    · have small : m ≤ n := by omega
      rw [tab,h n (by omega),ite_eq_right (show ¬n < m by omega),neutral_branch]
      exact ih small fun i hi => h i (by omega)

/-- An invalid branch needs a specified answer from the entire remaining
    suffix. On a Mod level only the zero child can pass on a true bit. -/
def pass : Op → Bool → Nat → Bool
  | .modQ, b, i => b && (i == 0)
  | _, b, _ => b

theorem force_bit (p : Nat) (hp : 2 ≤ p) (q : Op) (b : Bool) (n : Nat) (pos : 0 < n) :
    test p q (tab (pass q b) n) = b := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero =>
      cases q <;> cases b <;> simp [test,tab,pass,ones,Nat.mod_eq_of_lt (show 1 < p by omega)]
    | succ n ih =>
      have prev := ih (by omega)
      rw [tab]
      cases q with
      | someQ => simp only [test,pass,List.any_cons,id_eq] at prev ⊢; simp [prev]
      | allQ => simp only [test,pass,List.all_cons,id_eq] at prev ⊢; simp [prev]
      | modQ =>
        have off : pass .modQ b (n+1) = neutral .modQ := by simp [pass,neutral]
        rw [off,neutral_branch,prev]

abbrev Path := List Nat
abbrev Width := Path → Nat
abbrev Verdict := Path → Bool

def original (p : Nat) (m : Width) (leaf : Verdict) : List Op → Path → Bool
  | [], x => leaf x
  | q::qs,x => test p q (tab (fun i => original p m leaf qs (i::x)) (m x))

def step (q : Op) (m i : Nat) : Option Bool → Option Bool
  | none => if i < m then none else some (neutral q)
  | some b => some (pass q b i)

def simulate (p : Nat) (m n : Width) (leaf : Verdict) : List Op → Path → Option Bool → Bool
  | [], x, state => state.getD (leaf x)
  | q::qs, x, state => test p q (tab (fun i =>
      simulate p m n leaf qs (i::x) (step q (m x) i state)) (n x))

variable {p : Nat} (hp : 2 ≤ p) (m n : Width) (leaf : Verdict)
  (pos : ∀ x, 0 < n x) (cover : ∀ x, m x ≤ n x)

include hp pos in
theorem forced_suffix (qs : List Op) (x : Path) (b : Bool) :
    simulate p m n leaf qs x (some b) = b := by
  induction qs generalizing x b with
  | nil => rfl
  | cons q qs ih =>
    simp only [simulate,step,ih]
    exact force_bit p hp q b _ (pos x)

include hp pos cover in
theorem same_answer (qs : List Op) (x : Path) :
    simulate p m n leaf qs x none = original p m leaf qs x := by
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih =>
    rw [simulate,original]
    refine truncate p q _ _ _ _ (cover x) fun i _ => ?_
    rw [step]
    split
    · exact ih _
    · exact forced_suffix hp m n leaf pos _ _ _

/-- With two children, a constant-true suffix fails to transmit true
    at a parity quantifier. Therefore the outer universal test fails. -/
theorem bad_pad :
    test 2 .allQ [true] = true ∧
    test 2 .allQ [true, test 2 .modQ [true,true]] = false ∧
    test 2 .allQ [true, test 2 .modQ [true,false]] = true := by decide

#print axioms neutral_branch
#print axioms truncate
#print axioms force_bit
#print axioms forced_suffix
#print axioms same_answer
#print axioms bad_pad
end Pad148
