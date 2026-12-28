import Std

/-! Note 152. The arithmetic and Boolean implications for the full-length design.
The lower bound on dimension uses the number of scalar checks, not their rank.
A window records its input values, with repeated positions allowed. -/
namespace Full152

theorem budgets (q a b : Nat) (hq : 4 ≤ q) (ha : 0 < a) (hb : b < q) :
    2 * (a+1) ≤ q*a ∧ q*a+b < q*(a+1) ∧ q*a/2+b ≤ q*a+b ∧
    q*a+b ≤ q*(q*a/2) := by
  have h := Nat.mul_le_mul_right a hq
  have h' : a+1 ≤ q*a/2 := by omega
  have := Nat.mul_le_mul_left q h'
  rw [Nat.mul_succ q a] at this ⊢
  omega

theorem strictDistance (q a b d : Nat) (hb : b < q) (hd : a < d) :
    q*a + b < q*d := by
  have := Nat.mul_le_mul_left q hd
  rw [Nat.mul_succ] at this
  omega

/-- The integer form of the strict mixing test with parameter 1/(2q). -/
theorem closed (q k x y : Nat) (hk : 0 < k) (hx : k ≤ q*x) (hy : k ≤ q*y) :
    k*k < 4 * (q*x) * (q*y) := by
  have z := Nat.mul_le_mul hx hy
  have p := Nat.mul_pos hk hk
  rw [Nat.mul_assoc 4]
  omega

def parity : List Bool → Bool
  | [] => false
  | x :: xs => x ^^ parity xs

theorem padding (l : List Bool) (n : Nat) :
    parity (l ++ List.replicate n false) = parity l := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, parity, ih]
  | cons x xs ih =>
    simp only [List.cons_append, parity, ih]

theorem force (n : Nat) (x : Bool) :
    parity (List.replicate (2*n+1) x) = x := by
  induction n with
  | zero => cases x <;> rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega, List.replicate_succ, List.replicate_succ,
        parity, parity, ih]
    cases x <;> rfl

/-- On a full-width equation, keep one nonempty proper row and use its complement. -/
theorem shorten (full part : Bool) :
    (part = false ∧ (full ^^ part) = false) ↔ (part = false ∧ full = false) := by
  cases full <;> cases part <;> decide

def windows (n : Nat) (rows : List (List Bool)) (extras : List Bool) : Prop :=
  (∀ x ∈ extras, parity (List.replicate (2*n+1) x) = false) ∧
  ∀ row ∈ rows, parity (row ++ List.replicate (2*n+1-row.length) (extras.headD false)) = false

theorem equivalent (n : Nat) (rows : List (List Bool)) (extras : List Bool) :
    windows n rows extras ↔
      (∀ x ∈ extras, x = false) ∧ ∀ row ∈ rows, parity row = false := by
  unfold windows
  simp only [force]
  apply and_congr_right
  intro hz
  have head : extras.headD false = false := by
    cases extras with
    | nil => rfl
    | cons x xs => exact hz x (List.mem_cons_self ..)
  simp only [head, padding]

theorem fits (n : Nat) (row : List Bool) (z : Bool) (h : row.length < 2*n+2) :
    (row ++ List.replicate (2*n+1-row.length) z ++ [z]).length = 2*n+2 := by
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem proper (q w : Nat) (low : 0 < w) (high : w < q) :
    0 < q-w ∧ q-w < q := by omega

/-- Substituting a sensitive inner input at any sensitive outer bit.
    Inputs of the other rows are fixed independently. -/
def Essential {I : Type} (f : (I → Bool) → Bool) (i : I) :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

theorem compose {I : Type} (f : (I → Bool) → Bool)
    (all : ∀ i, Essential f i) (row col : I) :
    Essential (fun x : I × I → Bool => f fun i => f fun j => x (i,j)) (row,col) := by
  classical
  obtain ⟨A,B,hAB,oppo⟩ := all row
  obtain ⟨X,Y,hXY,inner⟩ := all col
  let choose := fun b => if f X = b then X else Y
  have eval (b : Bool) : f (choose b) = b := by
    simp only [choose]
    split
    · assumption
    · rename_i h
      exact (by cases ex : f X <;> cases ey : f Y <;> cases b <;> simp_all)
  let lift := fun (a : I → Bool) (p : I × I) => choose (a p.1) p.2
  refine ⟨lift A,lift B,?_,?_⟩
  · rintro ⟨i,j⟩ h
    by_cases hrow : i = row
    · have hj : j ≠ col := by intro e; exact h (Prod.ext hrow e)
      change choose (A i) j = choose (B i) j
      unfold choose
      split <;> split <;> first | rfl | exact hXY j hj | exact (hXY j hj).symm
    · change choose (A i) j = choose (B i) j
      rw [hAB i hrow]
  · change f (fun i => f (choose (A i))) ≠ f (fun i => f (choose (B i)))
    simp only [eval]
    exact oppo

/-- A predicate accepting the all-one local input can never force an extra
coordinate to zero using only coordinate windows, no matter how they repeat. -/
theorem obstruction {I J K : Type} (valid : (I → Bool) → Prop)
    (accepts : (J → Bool) → Prop) (window : K → J → I)
    (one : accepts fun _ => true) (z : I) (forced : ∀ x, valid x → x z = false) :
    ¬ ∀ x, valid x ↔ ∀ j, accepts (fun t => x (window j t)) := by
  intro h
  have yes : valid (fun _ => true) := (h _).2 (fun _ => one)
  exact Bool.noConfusion (forced _ yes)

#print axioms budgets
#print axioms strictDistance
#print axioms closed
#print axioms padding
#print axioms force
#print axioms shorten
#print axioms equivalent
#print axioms fits
#print axioms proper
#print axioms compose
#print axioms obstruction
end Full152
