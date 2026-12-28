import Transfer

namespace Runs162
open RamSpace.LogarithmicCost

variable {S : Region} {f : Layout} {p : Program} {x : List Bool} {c d : Config}

/-- Inspect only the real run. Keep the old value unless it writes an alias of zero. -/
def record (f : Layout) (p : Program) (x : List Bool) (c : Config) (old : ℤ) : ℤ :=
  match p[c.pc]?.bind (dst c.X) with
  | some a => if f 0 = f a then (step p x c).X a else old
  | none => old

def last (f : Layout) (p : Program) (x : List Bool) : ℕ → ℤ
  | 0 => 0
  | k+1 => record f p x ((step p x)^[k] start) (last f p x k)

theorem untouched (i : Instruction) (c : Config) {x : List Bool} {z : ℤ}
    (hh : dst c.X i ≠ some z) : (tick x i c).X z = c.X z := by
  cases i <;> simp only [tick, Instruction.exec, Config.assign, dst, ne_eq,
    Option.some.injEq] at *
  all_goals first | rfl | exact Function.update_of_ne (Ne.symm hh) _ _

theorem atZero (f : Layout) (i : Instruction) (c : Config) (x : List Bool) :
    (broadcast f (dst c.X i) (tick x i c)).X 0 =
      match dst c.X i with
      | some a => if f 0 = f a then (tick x i c).X a else c.X 0
      | none => c.X 0 := by
  cases e : dst c.X i with
  | none => exact untouched i c (by simp [e])
  | some a =>
    simp only [broadcast]
    split
    · rfl
    · rename_i h
      exact untouched i c (by rw [e]; intro hit; cases hit; exact h rfl)

theorem observe (f : Layout) (h : Agree S c d) (ok : covers S p c) :
    (circle f p x d).X 0 = record f p x c (d.X 0) := by
  unfold circle record step
  rw [← h.pc]
  cases e : p[c.pc]? with
  | none => rfl
  | some i =>
    have use := ok i e
    have eq : dst c.X i = dst d.X i := by
      cases i <;> try rfl
      exact congrArg some (h.mem _ use.2.1)
    obtain ⟨same,inside⟩ := locality (x:=x) h i use
    change (broadcast f (dst d.X i) (tick x i d)).X 0 =
      match dst c.X i with
      | some a => if f 0 = f a then (tick x i c).X a else d.X 0
      | none => d.X 0
    rw [atZero, eq]
    cases dest : dst d.X i with
    | none => rfl
    | some a => simp only [same.mem a (inside a dest)]

theorem history (sep : separated S f) {k : ℕ} (ok : within S p x k) :
    ((circle f p x)^[k] start).X 0 = last f p x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have before : within S p x k := fun j hj => ok j (by omega)
    rw [Function.iterate_succ_apply', last, observe f (transfer sep before) (ok k (by omega)), ih before]

theorem unobserved (outside : ¬ S 0) {k : ℕ} (ok : within S p x k) :
    ((step p x)^[k] start).X 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have before : within S p x k := fun j hj => ok j (by omega)
    have use := ok k (by omega)
    rw [Function.iterate_succ_apply']
    refine Eq.trans ?_ (ih before)
    generalize (step p x)^[k] start = c at *
    unfold step
    cases e : p[c.pc]? with
    | none => rfl
    | some i =>
      have same : Agree S c c := ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
      exact untouched (x:=x) i c (fun w => outside ((locality (x:=x) same i (use i e)).2 0 w))

theorem mismatch (sep : separated S f) {k : ℕ} (ok : within S p x k) :
    (¬ (0 < ((step p x)^[k] start).X 0 ↔ 0 < ((circle f p x)^[k] start).X 0)) ↔
      ¬ S 0 ∧ 0 < last f p x k := by
  by_cases s : S 0
  · simp [(transfer sep ok).mem 0 s, s]
  · simp [unobserved s ok, history sep ok, s]

#print axioms untouched
#print axioms atZero
#print axioms observe
#print axioms history
#print axioms unobserved
#print axioms mismatch
end Runs162
