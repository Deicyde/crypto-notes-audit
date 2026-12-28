import Std

/-! Simulating a randomized strategy one deterministic tree at a time.
The input to a continuation is a list, so malformed lengths are possible
off the promised runs. A separate counter handles empty query batches. -/

namespace Law168

inductive Tree (V B Z : Type) where
  | done (z : Z)
  | ask (xs : List V) (next : List B → Tree V B Z)

variable {V A B Z : Type}

structure Trace (V Z : Type) where
  batches : List (List V)
  result : Z

def Trace.fits (t : Trace V Z) (q r : Nat) : Prop :=
  t.batches.flatten.length ≤ q ∧ t.batches.length ≤ r

def push (xs : List V) (t : Trace V Z) : Trace V Z :=
  ⟨xs::t.batches, t.result⟩

def run (ans : List V → List B) : Tree V B Z → Trace V Z
  | .done z => ⟨[],z⟩
  | .ask xs next => push xs (run ans (next (ans xs)))

def compile (fallback : Z) (d : V → A → B) : Tree V B Z → Nat → Nat → Tree V A Z
  | .done z, _, _ => .done z
  | .ask xs next, q, r =>
    if xs.length ≤ q ∧ 0 < r then
      .ask xs (fun ys =>
        if ys.length = xs.length then
          compile fallback d (next (List.zipWith d xs ys)) (q-xs.length) (r-1)
        else .done fallback)
    else .done fallback

theorem afterPush (xs : List V) (t : Trace V Z) (q r : Nat) :
    (push xs t).fits q r ↔
      xs.length ≤ q ∧ 0 < r ∧ t.fits (q-xs.length) (r-1) := by
  simp only [Trace.fits,push,List.flatten_cons,List.length_append,List.length_cons]
  omega

/-- No semantic condition on a batch oracle, even on answer lengths. -/
theorem capped (fallback : Z) (d : V → A → B) (ans : List V → List A)
    (p : Tree V B Z) (q r : Nat) :
    (run ans (compile fallback d p q r)).fits q r := by
  induction p generalizing q r with
  | done => simp [compile,run,Trace.fits]
  | ask xs next ih =>
    rw [compile]
    split
    next h =>
      rw [run,afterPush]
      refine ⟨h.1,h.2,?_⟩
      split
      · exact ih _ _ _
      · simp [run,Trace.fits]
    next => simp [run,Trace.fits]

theorem decodeBatch (a : V → A) (b : V → B) (d : V → A → B)
    (good : ∀ v, d v (a v) = b v) (xs : List V) :
    List.zipWith d xs (xs.map a) = xs.map b := by
  induction xs with
  | nil => rfl
  | cons v xs ih => simp [good,ih]

/-- Preserve the entire list of queried batches and the output,
whenever the original run meets both caps on this one instance. -/
theorem preserve (fallback : Z) (a : V → A) (b : V → B) (d : V → A → B)
    (good : ∀ v, d v (a v) = b v) (p : Tree V B Z) (q r : Nat)
    (ok : (run (List.map b) p).fits q r) :
    run (List.map a) (compile fallback d p q r) = run (List.map b) p := by
  induction p generalizing q r with
  | done => rfl
  | ask xs next ih =>
    rw [run, afterPush] at ok
    have fits : xs.length ≤ q ∧ 0 < r := ⟨ok.1,ok.2.1⟩
    rw [compile,ite_eq_left fits,run,ite_eq_left (List.length_map (f := a)),
      decodeBatch a b d good,run,ih _ _ _ ok.2.2]

#print axioms afterPush
#print axioms capped
#print axioms decodeBatch
#print axioms preserve

end Law168
