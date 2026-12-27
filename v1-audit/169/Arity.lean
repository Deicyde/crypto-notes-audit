-- Appended after the pinned definitions by replay.py.
abbrev Form := Formula Nat

def sub (A : Form) : List Form := A :: match A with
  | .var _ | .const _ => []
  | .not B => sub B
  | .and B C | .or B C | .imp B C => sub B ++ sub C

theorem self_mem (A : Form) : A ∈ sub A := by
  cases A <;> simp [sub]

theorem sub_closed {A B : Form} (h : B ∈ sub A) : sub B ⊆ sub A := by
  induction A with
  | var | const => simp [sub] at h; subst B; exact List.Subset.refl _
  | not A ih =>
    rw [sub] at h ⊢
    rcases List.mem_cons.mp h with rfl | h
    · rw [sub]; exact List.Subset.refl _
    · exact fun _ hx => .tail _ (ih h hx)
  | and A C l r | or A C l r | imp A C l r =>
    rw [sub] at h ⊢
    rcases List.mem_cons.mp h with rfl | h
    · rw [sub]; exact List.Subset.refl _
    · rcases List.mem_append.mp h with h | h
      · exact fun _ hx => .tail _ (List.mem_append.mpr (.inl (l h hx)))
      · exact fun _ hx => .tail _ (List.mem_append.mpr (.inr (r h hx)))

variable (i : Form → Nat)
def name (A : Form) : Form := .var (i A)
def gate : Form → Form
  | .var v => name i (.var v)
  | .const b => .const b
  | .not B => .not (name i B)
  | .and B C => .and (name i B) (name i C)
  | .or B C => .or (name i B) (name i C)
  | .imp B C => .imp (name i B) (name i C)

def tests (B : Form) : List Form :=
  [.imp (name i B) (gate i B), .imp (gate i B) (name i B)]
def premises (A : Form) := (sub A).flatMap (tests i)

theorem small {A P : Form} (h : P ∈ premises i A) : P.size ≤ 5 := by
  obtain ⟨B, _, ins⟩ := List.mem_flatMap.mp h
  simp [tests] at ins
  rcases ins with rfl | rfl <;> cases B <;> simp [name, gate, Formula.size]

theorem consistent (A : Form) (x : Nat → Bool)
    (h : ∀ B ∈ sub A, (name i B).eval x = (gate i B).eval x) :
    (name i A).eval x = A.eval (fun v => x (i (.var v))) := by
  induction A with
  | var v => rfl
  | const b => exact h _ (self_mem _)
  | not A ih =>
    rw [h _ (self_mem _)]
    exact congrArg Bool.not (ih (fun B m => h B (by rw [sub]; exact .tail _ m)))
  | and A C l r | or A C l r | imp A C l r =>
    rw [h _ (self_mem _)]
    have a := l (fun B m => h B (by rw [sub]; exact .tail _ (List.mem_append.mpr (.inl m))))
    have c := r (fun B m => h B (by rw [sub]; exact .tail _ (List.mem_append.mpr (.inr m))))
    simp only [gate, Formula.eval, a, c]

def finish {A : Form} (ok : A.Tautology) : Rule where
  premises := premises i A
  conclusion := name i A
  sound := by
    intro x sat
    refine (consistent i A x ?_).trans (ok _)
    intro B hB
    have f := sat (.imp (name i B) (gate i B)) (List.mem_flatMap.mpr ⟨B, hB, .head _⟩)
    have g := sat (.imp (gate i B) (name i B)) (List.mem_flatMap.mpr ⟨B, hB, .tail _ (.head _)⟩)
    simp only [Formula.eval] at f g
    cases h : (name i B).eval x <;> cases k : (gate i B).eval x <;> simp_all

def ident : Rule := ⟨[], .imp (.var 0) (.var 0), by
  intro x _; simp [Formula.eval]⟩

def idx (A : Form) := fun B => (sub A).idxOf B
def decode (A : Form) := fun j => (sub A).getD j (.var 0)
theorem readback {A B : Form} (h : B ∈ sub A) :
    (name (idx A) B).subst (decode A) = B := by
  have lt := List.idxOf_lt_length_iff.mpr h
  change (sub A).getD ((sub A).idxOf B) _ = B
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, List.getElem_idxOf lt]
  rfl

theorem expand {A B : Form} (h : B ∈ sub A) :
    (gate (idx A) B).subst (decode A) = B := by
  have subB := sub_closed h
  cases B with
  | var => exact readback h
  | const => rfl
  | not C =>
    have mem : C ∈ sub A := subB (by rw [sub]; exact .tail _ (self_mem _))
    simp only [gate, Formula.subst, readback mem]
  | and C D | or C D | imp C D =>
    have cm : C ∈ sub A := subB (by rw [sub]; exact .tail _ (List.mem_append.mpr (.inl (self_mem _))))
    have dm : D ∈ sub A := subB (by rw [sub]; exact .tail _ (List.mem_append.mpr (.inr (self_mem _))))
    simp only [gate, Formula.subst, readback cm, readback dm]

def lines (l : List Form) := l.map fun B => Formula.imp B B

theorem earlier {A : Form} (ok : A.Tautology) :
    ((finish (idx A) ok).premises.map (.subst (decode A))) ⊆ lines (sub A) := by
  intro P h
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h
  obtain ⟨B, hB, test⟩ := List.mem_flatMap.mp hQ
  refine List.mem_map.mpr ⟨B, hB, ?_⟩
  simp [tests] at test
  rcases test with rfl | rfl <;> simp only [Formula.subst, readback hB, expand hB]

theorem previous_lines {F : System} (mem : ident ∈ F) (l : List Form) :
    Derivation (F.Infers fun _ => False) (lines l) := by
  induction l with
  | nil => exact .nil
  | cons B l ih =>
    refine .cons ih (.rule (r := ident) (fun _ => B) mem) ?_
    exact List.nil_subset _

theorem short {A : Form} (ok : A.Tautology) (F : System) :
    System.Proof (finish (idx A) ok :: ident :: F) A (A :: lines (sub A)) := by
  let G : System := finish (idx A) ok :: ident :: F
  have step : System.Infers G (fun _ => False) _ _ :=
    .rule (r := finish (idx A) ok) (decode A) (.head _)
  change System.Infers G (fun _ => False) _ ((name (idx A) A).subst (decode A)) at step
  rw [readback (self_mem A)] at step
  exact ⟨.cons (previous_lines (.tail _ (.head _)) _) step (earlier ok), .head _⟩

theorem occurrence_count (A : Form) : (sub A).length = A.size := by
  induction A <;> simp [sub, Formula.size, *]

theorem arity_count (A : Form) : (premises i A).length = 2 * A.size := by
  rw [← occurrence_count A]
  unfold premises
  generalize sub A = l
  induction l <;> simp [tests, *] <;> omega

theorem cost (A : Form) : proofSize (sub A) ≤ A.size * (nesting A + 1) := by
  induction A with
  | var | const => simp [proofSize, sub, Formula.size, nesting]
  | not B ih =>
    unfold proofSize at *
    simp only [sub, Formula.size, nesting, List.map_cons, List.sum_cons]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega
  | and B C l r | or B C l r | imp B C l r =>
    have ll := Nat.le_trans l (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_max_left (nesting B) (nesting C)) 1))
    have rr := Nat.le_trans r (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_max_right (nesting B) (nesting C)) 1))
    unfold proofSize at *
    simp only [sub, Formula.size, nesting, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.add_mul]
    omega

theorem lines_cost (l : List Form) : proofSize (lines l) = 2 * proofSize l + l.length := by
  induction l with
  | nil => rfl
  | cons A l ih =>
    unfold proofSize lines at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Formula.size]
    omega

theorem bound (A : Form) : proofSize (A :: lines (sub A)) ≤ (2 * nesting A + 4) * A.size := by
  change A.size + proofSize (lines (sub A)) ≤ _
  rw [lines_cost, occurrence_count, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (nesting A)]
  have h := cost A
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem moving_rule {A : Form} (ok : A.Tautology) (F : System) :
    ∃ (r : Rule) (L : List Form), r.conclusion.size = 1 ∧ r.premises.length = 2 * A.size ∧
      (∀ P ∈ r.premises, P.size ≤ 5) ∧
      System.Proof (r :: ident :: F) A L ∧ proofSize L ≤ (2 * nesting A + 4) * A.size :=
  ⟨finish (idx A) ok, _, rfl, arity_count _ _, fun _ h => small _ h, short ok F, bound A⟩


/-- Per-rule arithmetic for the atom budget in balance_refutation. -/
theorem fits (r s : Nat) (R : Rule)
    (budget : (1 + 2 * 5 ^ s) * proofSize (R.conclusion :: R.premises) * (20 * s + 10) ≤ r) :
    (R.premises.length + 1 + 2 * equationsNeeded s R) * (20 * s + 10) * r ≤ r * r := by
  have len (l : List Form) : l.length ≤ proofSize l := by
    have pos (A : Form) : 1 ≤ A.size := by cases A <;> simp [Formula.size]
    induction l with
    | nil => exact Nat.zero_le _
    | cons A l ih =>
      change l.length + 1 ≤ A.size + proofSize l
      rw [Nat.add_comm]
      exact Nat.add_le_add (pos A) ih
  have eq (l : List Form) :
      (l.map (fun A => 5 ^ s * A.size)).sum = 5 ^ s * proofSize l := by
    induction l with
    | nil => simp [proofSize]
    | cons A l ih =>
      change 5 ^ s * A.size + (l.map (fun B => 5 ^ s * B.size)).sum = 5 ^ s * (A.size + proofSize l)
      rw [ih, Nat.mul_add]
  apply Nat.mul_le_mul_right
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) budget
  unfold equationsNeeded
  rw [eq, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  exact Nat.add_le_add_right (len (R.conclusion :: R.premises)) _

#print axioms moving_rule
#print axioms fits
end Arity
