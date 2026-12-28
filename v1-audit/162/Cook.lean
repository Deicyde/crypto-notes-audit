import RamSpace.LogarithmicCost.Statement

/-! Transfer successful binary recognition runs, including the cost of printing.
A line is an ordinary instruction or the index of a register to print.
We allow more source programs than the nonnegative-address convention,
requiring only that writes before PRINT go to nonnegative addresses.
-/
namespace CookCheck
open RamSpace.LogarithmicCost Complexity

abbrev Line := Instruction ⊕ ℕ

def charge (z : ℤ) := max 1 (z.natAbs - 1).size

def bill (X : ℤ → ℤ) : Instruction → ℕ
  | .const .. | .read _ => 1
  | .add _ i j | .sub _ i j | .store i j => charge (X i) + charge (X j)
  | .load _ i => charge (X i) + charge (X (X i))
  | .jumpIfPositive i _ => charge (X i)

theorem digits (z : ℤ) : z.natAbs.size ≤ charge z + 1 := by
  have h := Nat.lt_size_self (z.natAbs - 1)
  have hh := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (le_max_right 1 (z.natAbs - 1).size)
  rw [Nat.size_le, Nat.pow_succ]
  unfold charge
  omega

theorem block_cost (X : ℤ → ℤ) (i : Instruction) : 2 + i.cost X ≤ 6 * bill X i := by
  have one (z : ℤ) : 1 ≤ charge z := le_max_left ..
  cases i with
  | const | read => exact (by decide : 2 + 1 ≤ 6 * 1)
  | jumpIfPositive i target => simp only [bill, Instruction.cost]; have := digits (X i); have := one (X i); omega
  | load d i =>
    simp only [bill, Instruction.cost]
    have := digits (X i); have := digits (X (X i)); have := one (X i); have := one (X (X i)); omega
  | add _ i j | sub _ i j | store i j =>
    simp only [bill, Instruction.cost]
    have := digits (X i); have := digits (X j); have := one (X i); have := one (X j); omega

def redirect : Instruction → Instruction
  | .jumpIfPositive i t => .jumpIfPositive i (3*t)
  | i => i

def pad : Instruction := .jumpIfPositive (-1) 0
def first : Line → Instruction
  | .inl _ => pad
  | .inr _ => .const (-1) 2
def second : Line → Instruction
  | .inl _ => pad
  | .inr r => .sub 0 (-1) r
def third (stop : ℕ) : Line → Instruction
  | .inl i => redirect i
  | .inr _ => .jumpIfPositive (-1) stop

def emit (stop : ℕ) : List Line → List Instruction
  | [] => []
  | l :: ls => first l :: second l :: third stop l :: emit stop ls

def compile (p : List Line) := emit (3*p.length) p

theorem emit_length (stop : ℕ) (p : List Line) : (emit stop p).length = 3*p.length := by
  induction p with
  | nil => rfl
  | cons l p ih => simp only [emit, List.length_cons, ih]; omega

theorem fetch {p : List Line} {pc : ℕ} {l : Line} (stop : ℕ) (h : p[pc]? = some l) :
    (emit stop p)[3*pc]? = some (first l) ∧
    (emit stop p)[3*pc+1]? = some (second l) ∧
    (emit stop p)[3*pc+2]? = some (third stop l) := by
  induction p generalizing pc with
  | nil => simp at h
  | cons a p ih =>
    cases pc with
    | zero => simp at h; subst a; exact ⟨rfl, rfl, rfl⟩
    | succ n =>
      rw [Nat.mul_succ]
      exact ih (pc := n) h

def liftState (c : Config) (s : ℕ) : Config := { c with pc := 3*c.pc, time := s }

theorem ordinary {p : List Line} {c : Config} {i : Instruction} (x : List Bool) (s : ℕ)
    (h : p[c.pc]? = some (.inl i)) (clean : c.X (-1) = 0) :
    (step (compile p) x)^[3] (liftState c s) =
      liftState (i.exec x c) (s + (2 + i.cost c.X)) := by
  obtain ⟨h0,h1,h2⟩ := fetch (3*p.length) h
  have z : ¬ (0 : ℤ) < 0 := by decide
  change step _ _ (step _ _ (step _ _ _)) = _
  simp only [step, compile, liftState, h0, h1, h2, first, second, third, pad, Instruction.exec,
    clean, z, ite_false, Instruction.cost, Int.natAbs_zero, Nat.size_zero, Nat.add_zero]
  cases i <;> simp only [redirect, Config.assign]
  all_goals try split
  all_goals congr 1 <;> omega

def finished (p : List Line) (d : Config) (b : Bool) (limit : ℕ) : Prop :=
  (compile p).length ≤ d.pc ∧ d.time ≤ limit ∧ (0 < d.X 0 ↔ b = true)

theorem output {p : List Line} {c : Config} {r : ℕ} {b : Bool} (x : List Bool) (s : ℕ)
    (h : p[c.pc]? = some (.inr r)) (v : c.X r = if b then 1 else 2) :
    finished p ((step (compile p) x)^[3] (liftState c s)) b (s+9) := by
  obtain ⟨h0,h1,h2⟩ := fetch (3*p.length) h
  have hr : (r : ℤ) ≠ -1 := by omega
  have z : (0 : ℤ) ≠ -1 := by decide
  have pos : (0 : ℤ) < 2 := by decide
  change finished p (step _ _ (step _ _ (step _ _ _))) b _
  simp only [finished, step, compile, emit_length, liftState, h0, h1, h2, first, second,
    third, Instruction.exec, Config.assign, Instruction.cost, Function.update_self,
    Function.update_of_ne hr, Function.update_of_ne (Ne.symm z), pos, ite_true, v]
  have two : Nat.size 2 = 2 := by decide
  cases b <;> simp [two]

def legalWrite (X : ℤ → ℤ) : Instruction → Prop
  | .const d _ | .add d .. | .sub d .. | .load d _ | .read d => 0 ≤ d
  | .store i _ => 0 ≤ X i
  | .jumpIfPositive .. => True

theorem preserve {c : Config} {i : Instruction} (x : List Bool)
    (ok : legalWrite c.X i) (clean : c.X (-1) = 0) : (i.exec x c).X (-1) = 0 := by
  cases i <;> simp only [legalWrite, Instruction.exec, Config.assign] at *
  all_goals first | exact clean | rw [Function.update_of_ne (by omega), clean]

/-- Ordinary execution up to the answer symbol. The source cost is kept
separate from the memory, input position and program counter. -/
inductive Reports (p : List Line) (x : List Bool) (b : Bool) : Config → ℕ → Prop
  | print {c : Config} {r : ℕ} (h : p[c.pc]? = some (.inr r))
      (v : c.X r = if b then 1 else 2) : Reports p x b c 1
  | next {c : Config} {i : Instruction} {n : ℕ} (h : p[c.pc]? = some (.inl i))
      (ok : legalWrite c.X i) (later : Reports p x b (i.exec x c) n) :
      Reports p x b c (bill c.X i + n)

theorem simulate {p : List Line} {x : List Bool} {b : Bool} {c : Config} {n : ℕ}
    (h : Reports p x b c n) (s : ℕ) (clean : c.X (-1) = 0) :
    ∃ k : ℕ, finished p ((step (compile p) x)^[k] (liftState c s)) b (s+9*n) := by
  induction h generalizing s with
  | print fetchLine v => exact ⟨3, output x s fetchLine v⟩
  | @next c i n fetchLine ok _ ih =>
    obtain ⟨k, hk⟩ := ih (s + (2 + i.cost c.X)) (preserve x ok clean)
    refine ⟨k+3, ?_⟩
    rw [Function.iterate_add_apply, ordinary x s fetchLine clean]
    exact ⟨hk.1, Nat.le_trans hk.2.1 (by have := block_cost c.X i; omega), hk.2.2⟩

open Classical in
theorem transfer (p : List Line) (K : Lang) (t : ℕ → ℕ)
    (h : ∀ x, ∃ n ≤ t x.length, Reports p x (decide (x ∈ K)) start n) :
    Decides (compile p) K (fun n => 9 * t n) := by
  intro x
  obtain ⟨n, bound, trace⟩ := h x
  obtain ⟨k, done⟩ := simulate trace 0 rfl
  refine ⟨k, done.1, Nat.le_trans done.2.1 (by change 0 + 9 * n ≤ 9 * t x.length; omega), ?_⟩
  exact done.2.2.trans (decide_eq_true_iff)

#print axioms digits
#print axioms block_cost
#print axioms ordinary
#print axioms output
#print axioms preserve
#print axioms simulate
#print axioms transfer
end CookCheck
