import Std
import Shared.Complexity.Definitions.TuringMachine
namespace SlotsMachine
open Complexity

-- State 0 scans to the end. On the return trip state j+1 skips j delimiters.
-- It prints each bit b of the selected slot, then halts at a delimiter or a blank.
abbrev machine (b : Bool) (i : Nat) : TuringMachine where
  states := i+2
  tapes := 0
  start := 0
  action q cell _ :=
    if q.val = 0 then
      if cell = none then ⟨some ⟨i+1,by change i+1 < i+2; omega⟩,.left,Fin.elim0,Fin.elim0,none⟩
      else ⟨some 0,.right,Fin.elim0,Fin.elim0,none⟩
    else if cell = none then ⟨none,.stay,Fin.elim0,Fin.elim0,none⟩
    else if cell = some b then ⟨some q,.left,Fin.elim0,Fin.elim0,if q.val=1 then some b else none⟩
    else if q.val=1 then ⟨none,.stay,Fin.elim0,Fin.elim0,none⟩
    else ⟨some ⟨q.val-1,by omega⟩,.left,Fin.elim0,Fin.elim0,none⟩

def chunk (b : Bool) : Nat → List Bool → List Bool
  | _, [] => []
  | j, a :: l => if a = b then
      (if j = 0 then [b] else []) ++ chunk b j l
    else if j = 0 then [] else chunk b (j-1) l

variable (b : Bool) (i : Nat)

theorem forward (x : List Bool) (t : Nat) (h : t ≤ x.length) :
    ((machine b i).run x t).state = some 0 ∧
    ((machine b i).run x t).inputHead = t+1 ∧ ((machine b i).run x t).output = [] := by
  induction t with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨s,p,o⟩ := ih (by omega)
    have hi : t < x.length := h
    have r : TuringMachine.inputCell x ((machine b i).run x t).inputHead = some x[t] := by
      rw [p, TuringMachine.inputCell, List.getElem?_eq_getElem hi]
    rw [TuringMachine.run, TuringMachine.step, s]
    simp only [r]
    simp [p,o,Move.offset] <;> omega

theorem turn (x : List Bool) :
    ((machine b i).run x (x.length+1)).state = some ⟨i+1,by change i+1 < i+2; omega⟩ ∧
    ((machine b i).run x (x.length+1)).inputHead = x.length ∧
    ((machine b i).run x (x.length+1)).output = [] := by
  obtain ⟨s,p,o⟩ := forward b i x x.length (Nat.le_refl _)
  have r : TuringMachine.inputCell x ((machine b i).run x x.length).inputHead = none := by
    rw [p, TuringMachine.inputCell, List.getElem?_eq_none (Nat.le_refl _)]
  rw [TuringMachine.run, TuringMachine.step, s]
  simp only [r]
  simp [p,o,Move.offset] <;> omega

theorem persists {M : TuringMachine} {x y : List Bool} {t u : Nat}
    (h : M.Outputs x y t) (late : t ≤ u) : M.Outputs x y u := by
  induction late with
  | refl => exact h
  | @step u _ ih =>
    have same : M.run x (u+1) = M.run x u := by
      rw [TuringMachine.run, TuringMachine.step, ih.1]
    exact ⟨by rw [same]; exact ih.1, by rw [same]; exact ih.2⟩

theorem backwards (x z tail y : List Bool) (t j : Nat) (le : j ≤ i)
    (input : x = z.reverse ++ tail)
    (s : ((machine b i).run x t).state = some ⟨j+1,by change j+1 < i+2; omega⟩)
    (p : ((machine b i).run x t).inputHead = z.length)
    (o : ((machine b i).run x t).output = y) :
    (machine b i).Outputs x (y ++ chunk b j z) (t + z.length + 1) := by
  induction z generalizing tail y t j with
  | nil =>
    simp only [chunk, List.append_nil, List.length_nil, Nat.add_zero]
    unfold TuringMachine.Outputs
    rw [TuringMachine.run,TuringMachine.step,s]
    simp [o,p,TuringMachine.inputCell]
  | cons c z ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at input
    have r : TuringMachine.inputCell x ((machine b i).run x t).inputHead = some c := by
      rw [p,List.length_cons,TuringMachine.inputCell,input,List.getElem?_append_right (by simp)]
      simp
    have len : x.length = z.length + (tail.length+1) := by simp [input]
    rw [List.length_cons, show t + (z.length + 1) = t + 1 + z.length by omega]
    by_cases h : c = b
    · subst c
      rw [chunk,ite_eq_left rfl,← List.append_assoc]
      refine ih (b :: tail) _ (t+1) j le input ?_ ?_ ?_ <;>
        rw [TuringMachine.run,TuringMachine.step,s] <;> simp only [r] <;>
        cases j <;> simp [p,o,Move.offset] <;> omega
    · rw [chunk,ite_eq_right h]
      cases j with
      | zero =>
        simp only [ite_true,List.append_nil]
        refine persists (t := t+1) ?_ (by omega)
        unfold TuringMachine.Outputs
        rw [TuringMachine.run,TuringMachine.step,s]
        simp only [r]
        simp [h,o]
      | succ j =>
        rw [ite_eq_right (Nat.succ_ne_zero j),Nat.succ_sub_one]
        refine ih (c :: tail) _ (t+1) j (by omega) input ?_ ?_ ?_ <;>
          rw [TuringMachine.run,TuringMachine.step,s] <;> simp only [r] <;>
          simp [h,p,o,Move.offset] <;> omega

theorem linear (x : List Bool) :
    (machine b i).Outputs x (chunk b i x.reverse) (2 * x.length + 2) := by
  have ⟨s,p,o⟩ := turn b i x
  have out := backwards b i x x.reverse [] [] (x.length+1) i (Nat.le_refl _) (by simp) s (by simpa using p) o
  rw [List.length_reverse, show x.length + 1 + x.length + 1 = 2 * x.length + 2 by omega] at out
  exact out

theorem first (z : List Bool) : chunk b 0 z = z.takeWhile (· == b) := by
  induction z with
  | nil => rfl
  | cons c z ih =>
    by_cases h : c = b
    · simp [h,chunk,ih]
    · simp [h,chunk]

-- Earlier fields are skipped. Their lengths do not affect this time bound.
theorem skip (k : Nat) (tail : List Bool) :
    chunk b (i+1) (List.replicate k b ++ (!b) :: tail) = chunk b i tail := by
  induction k with
  | zero => simp [chunk]
  | succ k ih => simpa only [List.replicate_succ,List.cons_append,chunk,ite_true,
      ite_eq_right (Nat.succ_ne_zero _),List.nil_append] using ih

theorem selected (k : Nat) (tail : List Bool) :
    chunk b 0 (List.replicate k b ++ (!b) :: tail) = List.replicate k b := by
  induction k with
  | zero => simp [chunk]
  | succ k ih => rw [List.replicate_succ,List.cons_append,chunk,ite_eq_left rfl,ite_eq_left rfl,ih]; rfl

#print axioms linear
#print axioms first
#print axioms skip
#print axioms selected
end SlotsMachine
