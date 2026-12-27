-- The replay driver supplies Std, Bool for the two bit labels and the source
-- declarations of Layer, run, Program and Program.eval (no field arithmetic).

namespace Clip

variable {w : Nat}

inductive Action (ι V : Type) where
  | ask (q : ι) (edge : Bit → V)
  | done (b : Bit)
  | fail

inductive Instruction (ι V : Type) where
  | internal (next : V)
  | visible (a : Action ι V)

variable (p : V → Instruction ι V)

/-- The first read, halt or failure, after finitely many internal steps. -/
inductive First : V → Action ι V → Prop where
  | hit {v a} : p v = .visible a → First v a
  | hop {v u a} : p v = .internal u → First u a → First v a

theorem unique {v : V} {a b : Action ι V} (h : First p v a) (g : First p v b) :
    a = b := by
  induction h with
  | hit e => cases g with
    | hit f => rw [e] at f; exact (Instruction.visible.inj f)
    | hop f _ => rw [e] at f; contradiction
  | hop e _ ih => cases g with
    | hit f => rw [e] at f; contradiction
    | hop f rest => rw [e] at f; cases f; exact ih rest

open Classical in
noncomputable def front (v : V) : Action ι V :=
  if h : ∃ a, First p v a then Classical.choose h else .fail

theorem front_of {v : V} {a : Action ι V} (h : First p v a) : front p v = a := by
  have hex : ∃ t, First p v t := ⟨a, h⟩
  rw [front, dite_eq_left hex]
  exact unique p (Classical.choose_spec hex) h

theorem of_front {v : V} {a : Action ι V} (h : front p v = a) (ha : a ≠ .fail) :
    First p v a := by
  unfold front at h
  split at h
  · next hex => exact h ▸ Classical.choose_spec hex
  · exact False.elim (ha h.symm)

/-- An answer requires actual termination, with at most the given number of reads. -/
inductive Answers (x : ι → Bit) : Nat → V → Bit → Prop where
  | stop {n v b} : First p v (.done b) → Answers x n v b
  | read {n v b q edge} : First p v (.ask q edge) →
      Answers x n (edge (x q)) b → Answers x (n+1) v b

variable [Inhabited ι]

noncomputable def layer : Layer ι V where
  query v := match front p v with
    | .ask q _ => q
    | _ => default
  next v b := match front p v with
    | .ask _ edge => edge b
    | _ => v

noncomputable def finish (v : V) : Option Bit :=
  match front p v with
  | .done b => some b
  | _ => none

noncomputable def result (x : ι → Bit) (n : Nat) (v : V) : Option Bit :=
  finish p (run (.replicate n (layer p)) x v)

theorem stopped (x : ι → Bit) (n : Nat) (v : V) (a : Action ι V)
    (h : front p v = a) (terminal : ∀ q e, a ≠ .ask q e) :
    result p x n v = finish p v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases a with
    | ask q e => exact False.elim (terminal q e rfl)
    | done b => simpa [result, List.replicate_succ, run, layer, h] using ih
    | fail => simpa [result, List.replicate_succ, run, layer, h] using ih

theorem asked (x : ι → Bit) (n : Nat) (v : V) (q : ι) (edge : Bit → V)
    (h : front p v = .ask q edge) :
    result p x (n+1) v = result p x n (edge (x q)) := by
  simp [result, List.replicate_succ, run, layer, h]

theorem exact_result (x : ι → Bit) (n : Nat) (v : V) (b : Bit) :
    result p x n v = some b ↔ Answers p x n v b := by
  constructor
  · induction n generalizing v with
    | zero =>
      change finish p v = some b → _
      unfold finish
      cases h : front p v with
      | fail | ask => intro bad; contradiction
      | done z => intro hz; cases hz; exact .stop (of_front p h (by simp))
    | succ n ih =>
      cases h : front p v with
      | fail =>
        rw [stopped p x _ v .fail h (by simp)]
        simp [finish, h]
      | done z =>
        rw [stopped p x _ v (.done z) h (by simp)]
        simp only [finish, h, Option.some.injEq]
        intro eq; subst z; exact .stop (of_front p h (by simp))
      | ask q edge =>
        rw [asked p x n v q edge h]
        exact fun hz => .read (of_front p h (by simp)) (ih _ hz)
  · intro good
    induction good with
    | stop f =>
      have h := front_of p f
      rw [stopped p x _ _ _ h (by simp)]
      simp [finish, h]
    | read f _ ih =>
      rw [asked p x _ _ _ _ (front_of p f)]
      exact ih

variable (machine : Fin w → Instruction ι (Fin w))

noncomputable def compile (start : Fin w) (n : Nat) (fallback : Bit) : Program ι :=
  ⟨w, start, List.replicate n (layer machine), fun v => (finish machine v).getD fallback⟩

theorem costs (start : Fin w) (n : Nat) (d : Bit) :
    (compile machine start n d).width = w ∧
    (compile machine start n d).layers.length = n := by simp [compile]

theorem exact_pair (start : Fin w) (n : Nat) (x : ι → Bit) (b : Bit) :
    (∀ d, (compile machine start n d).eval x = b) ↔ Answers machine x n start b := by
  rw [← exact_result]
  change (∀ d, (result machine x n start).getD d = b) ↔ _
  cases result machine x n start with
  | none => cases b <;> simp
  | some a => simp

/- A separate table for each round allows independent random choices.
   The three terminal outcomes are absorbing, even if the next table differs. -/
abbrev Table (ι : Type) (w : Nat) := Fin w → Action ι (Fin w)

def label : Option Bit → Action ι (Fin w)
  | none => .fail
  | some b => .done b

variable (box : Option Bit → Fin w)
def Sticky (t : Table ι w) : Prop := ∀ z, t (box z) = label z

def roundLayer (t : Table ι w) : Layer ι (Fin w) where
  query v := match t v with
    | .ask q _ => q
    | _ => default
  next v b := match t v with
    | .ask _ e => e b
    | .done z => box (some z)
    | .fail => box none

def tableRun (x : ι → Bit) (last : Table ι w) : List (Table ι w) → Fin w → Option Bit
  | [], v => match last v with
    | .done z => some z
    | _ => none
  | t :: rest, v => match t v with
    | .done z => some z
    | .fail => none
    | .ask q e => tableRun x last rest (e (x q))

def tables (s : Fin w) (last : Table ι w) (ts : List (Table ι w)) (d : Bit) : Program ι :=
  ⟨w, s, ts.map (roundLayer box), fun v => (tableRun (fun _ => false) last [] v).getD d⟩

theorem tableCosts (s : Fin w) (last : Table ι w) (ts : List (Table ι w)) (d : Bit) :
    (tables box s last ts d).width = w ∧
    (tables box s last ts d).layers.length = ts.length := by simp [tables]

omit [Inhabited ι] in
theorem absorbing (x : ι → Bit) (last : Table ι w) (ts : List (Table ι w))
    (h : ∀ t ∈ last :: ts, Sticky box t) (z : Option Bit) :
    tableRun x last ts (box z) = z := by
  cases ts with
  | nil => cases z <;> simp [tableRun, h last (by simp) _, label]
  | cons t ts => cases z <;> simp [tableRun, h t (by simp) _, label]

theorem tableEval (x : ι → Bit) (s : Fin w) (last : Table ι w) (ts : List (Table ι w))
    (h : ∀ t ∈ last :: ts, Sticky box t) (d : Bit) :
    (tables box s last ts d).eval x = (tableRun x last ts s).getD d := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    have ht : ∀ u ∈ last :: ts, Sticky box u := by
      intro u hu
      exact h u (by simp only [List.mem_cons] at hu ⊢; exact hu.imp_right Or.inr)
    let v := (roundLayer box t).next s (x ((roundLayer box t).query s))
    change (tables box v last ts d).eval x = _
    rw [ih _ ht]
    cases e : t s <;> simp [v, roundLayer, e, tableRun, absorbing box x last ts ht]

/- Counting identities. A list is allowed to have repeats. -/
def score (truth : Bit) (answer : Option Bit) : Int :=
  match answer with
  | none => 0
  | some a => if a = truth then 1 else -1

def win (truth answer : Bit) : Int := if answer = truth then 1 else 0

def paired (truthY : Bit) (left right : Option Bit) : Option Bit :=
  match left, right with
  | some a, some b => some (if b = truthY then a else !a)
  | _, _ => none

theorem fallback_identity (t : Bit) (a : Option Bit) :
    win t (a.getD false) + win t (a.getD true) - 1 = score t a := by
  cases t <;> cases a with
  | none => decide
  | some b => cases b <;> decide

theorem product_identity (tx ty : Bit) (a b : Option Bit) :
    score tx (paired ty a b) = score tx a * score ty b := by
  cases a with
  | none => simp [paired, score]
  | some a =>
    cases b with
    | none => simp [paired, score]
    | some b => cases a <;> cases b <;> cases tx <;> cases ty <;> decide

variable {X : Type}

def total (xs : List X) (f : X → Int) : Int := (xs.map f).sum

theorem factorRight (xs : List X) (f : X → Int) (c : Int) :
    total xs (fun x => f x * c) = total xs f * c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, List.map_cons, List.sum_cons, Int.add_mul] at *; rw [ih]

theorem factorLeft (xs : List X) (f : X → Int) (c : Int) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at *; rw [ih]

theorem square (xs : List X) (truth : X → Bit) (out : X → Option Bit) :
    total xs (fun y => total xs (fun x =>
      let a := paired (truth y) (out x) (out y)
      win (truth x) (a.getD false) + win (truth x) (a.getD true) - 1)) =
    total xs (fun x => score (truth x) (out x)) *
    total xs (fun x => score (truth x) (out x)) := by
  simp only [fallback_identity, product_identity]
  let f : X → Int := fun x => score (truth x) (out x)
  have hw (y : X) : total xs (fun x => f x * f y) = total xs f * f y :=
    factorRight xs f (f y)
  exact (congrArg (total xs) (funext hw)).trans (factorLeft xs f (total xs f))

/- View each input-fixed run at the points where it requests the next word.
   A terminal state stutters while the other run keeps drawing. A finite
   prefix ending at a pending request gives the incomplete outcome. -/
inductive Need (A V : Type) where
  | more (k : A → V)
  | stop (z : Option Bit)

variable {A U : Type}

def feed (p : V → Need A V) (v : V) (a : A) : V :=
  match p v with
  | .more k => k a
  | .stop _ => v

def readout (p : V → Need A V) (v : V) : Option Bit :=
  match p v with
  | .more _ => none
  | .stop z => z

def onTape (p : V → Need A V) (tape : List A) (v : V) : Option Bit :=
  readout p (tape.foldl (feed p) v)

def joint (ty : Bit) (p : V → Need A V) (q : U → Need A U) (s : V × U) : Need A (V × U) :=
  match p s.1, q s.2 with
  | .stop a, .stop b => .stop (paired ty a b)
  | _, _ => .more fun a => (feed p s.1 a, feed q s.2 a)

theorem joint_feed (ty : Bit) (p : V → Need A V) (q : U → Need A U) (v : V) (u : U) (a : A) :
    feed (joint ty p q) (v,u) a = (feed p v a, feed q u a) := by
  cases e : p v <;> cases f : q u <;> simp [feed, joint, e, f]

theorem joint_tape (ty : Bit) (p : V → Need A V) (q : U → Need A U) (tape : List A)
    (v : V) (u : U) :
    onTape (joint ty p q) tape (v,u) = paired ty (onTape p tape v) (onTape q tape u) := by
  induction tape generalizing v u with
  | nil =>
    cases e : p v <;> cases f : q u <;> simp [onTape, readout, joint, e, f, paired]
    all_goals split <;> rfl
  | cons a tape ih =>
    simp only [onTape, List.foldl_cons, joint_feed]
    exact ih _ _

theorem joint_square (xs : List X) (truth : X → Bit) (m : X → V → Need A V)
    (tape : List A) (v : V) :
    total xs (fun y => total xs (fun x =>
      let a := onTape (joint (truth y) (m x) (m y)) tape (v,v)
      win (truth x) (a.getD false) + win (truth x) (a.getD true) - 1)) =
    let b := total xs (fun x => score (truth x) (onTape (m x) tape v))
    b * b := by
  simp only [joint_tape]
  exact square xs truth (fun x => onTape (m x) tape v)

/- Substitute constants for unused suffix positions, even for adaptive queries. -/
variable {κ : Type}

def fixLayer (loc : κ → Sum ι Bit) (l : Layer κ V) : Layer ι V where
  query v := match loc (l.query v) with
    | .inl i => i
    | .inr _ => default
  next v b := l.next v (match loc (l.query v) with
    | .inl _ => b
    | .inr z => z)

def specialize (loc : κ → Sum ι Bit) (P : Program κ) : Program ι :=
  ⟨P.width, P.start, P.layers.map (fixLayer loc), P.output⟩

theorem fixed_run (loc : κ → Sum ι Bit) (ls : List (Layer κ V)) (x : ι → Bit) (v : V) :
    run (ls.map (fixLayer loc)) x v = run ls (fun i => Sum.elim x id (loc i)) v := by
  induction ls generalizing v with
  | nil => rfl
  | cons l ls ih =>
    cases e : loc (l.query v) <;> simp [run, fixLayer, e, ih]

theorem fixed_eval (loc : κ → Sum ι Bit) (P : Program κ) (x : ι → Bit) :
    (specialize loc P).width = P.width ∧
    (specialize loc P).layers.length = P.layers.length ∧
    (specialize loc P).eval x = P.eval (fun i => Sum.elim x id (loc i)) := by
  simp [specialize, Program.eval, fixed_run]

#print axioms unique
#print axioms exact_result
#print axioms costs
#print axioms exact_pair
#print axioms tableCosts
#print axioms tableEval
#print axioms fallback_identity
#print axioms product_identity
#print axioms square
#print axioms joint_tape
#print axioms joint_square
#print axioms fixed_eval

end Clip
end BranchingTimeSpace
