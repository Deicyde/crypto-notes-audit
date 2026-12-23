import SizeDepth.Statements
import Mathlib.Data.Nat.Pairing

/-!
# Effective advice hidden in the input packing of note 160

The schedules below are total programs. They do not use unbounded acceptance,
undecidable predicates or choice to recover a machine from its number. Every
alternating machine occurs at arbitrarily large test lengths. The alternating
acceptance tree is evaluated to a finite depth, including on machines that
never halt. Only machines obeying the alleged time bound need the evaluation
to be exact.
-/

namespace SizeDepth.Effective
open Complexity

/-- A total numerical decoder that reaches every value of its target type.
Only the program 'read' survives proof erasure. -/
structure Decoder (α : Type) where
  read : Nat → α
  onto : Function.Surjective read

namespace Decoder
variable {α β : Type}

def map (d : Decoder α) (f : α → β) (surj : Function.Surjective f) : Decoder β :=
  ⟨fun n => f (d.read n), fun b => by
    obtain ⟨a,rfl⟩ := surj b
    obtain ⟨n,h⟩ := d.onto a
    exact ⟨n,congrArg f h⟩⟩

def prod (d : Decoder α) (e : Decoder β) : Decoder (α × β) where
  read n := (d.read (Nat.unpair n).1, e.read (Nat.unpair n).2)
  onto := by
    rintro ⟨a,b⟩
    obtain ⟨u,rfl⟩ := d.onto a
    obtain ⟨v,rfl⟩ := e.onto b
    exact ⟨Nat.pair u v, by simp only [Nat.unpair_pair]⟩

def bits (d : Decoder α) : Decoder (Bool → α) :=
  (d.prod d).map (fun p i => if i then p.2 else p.1)
    fun f => ⟨(f false,f true), by funext b; cases b <;> rfl⟩

def ternary (d : Decoder α) : Decoder (Option Bool → α) :=
  (d.prod d.bits).map (fun p i => match i with | none => p.1 | some b => p.2 b)
    fun f => ⟨(f none, fun b => f (some b)), by funext a; cases a <;> rfl⟩

def vector (d : Decoder α) : (s : Nat) → Decoder (Fin s → α)
  | 0 => ⟨fun _ => Fin.elim0, fun f => ⟨0,by funext i; exact Fin.elim0 i⟩⟩
  | s+1 =>
    (d.prod (vector d s)).map (fun p => Fin.cases (motive := fun _ => α) p.1 p.2)
      fun f => ⟨(f 0, fun i => f i.succ), by funext i; cases i using Fin.cases <;> rfl⟩

def table (d : Decoder α) : (t : Nat) → Decoder ((Fin t → Option Bool) → α)
  | 0 =>
    d.map (fun a _ => a) fun f => ⟨f Fin.elim0, by
      funext v
      exact congrArg f (by funext j; exact Fin.elim0 j)⟩
  | t+1 =>
    (table d t).ternary.map (fun g v => g (v 0) (fun i => v i.succ))
      fun f => ⟨(fun a v => f (Fin.cases (motive := fun _ => Option Bool) a v)), by
        funext w
        exact congrArg f (by funext i; cases i using Fin.cases <;> rfl)⟩

def cell : Decoder (Option Bool) where
  read n := match n with | 0 => none | 1 => some false | _ => some true
  onto := by
    rintro (_ | (_ | _))
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

def move : Decoder Move where
  read n := match n with | 0 => .left | 1 => .stay | _ => .right
  onto := by
    rintro (_ | _ | _)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

def kind : Decoder StateKind where
  read n := match n with
    | 0 => .existential | 1 => .universal | 2 => .accepting | _ => .rejecting
  onto := by
    rintro (_ | _ | _ | _)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

def index (s : Nat) : Decoder (Fin (s+1)) where
  read n := if h : n < s+1 then ⟨n,h⟩ else 0
  onto i := ⟨i.val, by simp only [i.isLt,dite_true]⟩

def action (s t : Nat) : Decoder (AlternatingMachine.Action (s+1) t) :=
  ((index s).prod (move.prod ((cell.vector t).prod (move.vector t)))).map
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩) fun a =>
      ⟨(a.next, a.inputMove, a.write, a.move), rfl⟩

def assemble (s t n : Nat) : AlternatingMachine :=
  let z := ((index s).prod ((kind.vector (s+1)).prod
    (((action s t).bits.table t).ternary.vector (s+1)))).read n
  ⟨s+1,t,z.1,z.2.1,z.2.2⟩

/-- The two dimensions are decoded before the finite transition table. -/
def machine : Decoder AlternatingMachine where
  read n := assemble (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1
    (Nat.unpair (Nat.unpair n).2).2
  onto := by
    rintro ⟨s,t,q,k,f⟩
    cases s with
    | zero => exact Fin.elim0 q
    | succ s =>
      obtain ⟨j,eq⟩ := ((index s).prod ((kind.vector (s+1)).prod
        (((action s t).bits.table t).ternary.vector (s+1)))).onto (q,k,f)
      refine ⟨Nat.pair s (Nat.pair t j), ?_⟩
      simp only [Nat.unpair_pair]
      unfold assemble
      rw [eq]

end Decoder

#print axioms Decoder.machine

/-- Total finite simulation, with a false default on a nonterminal timeout. -/
def evaluate (Z : AlternatingMachine) (x : List Bool) : Nat → Z.Config → Bool
  | 0,c => match Z.kind c.state with
    | .accepting => true
    | _ => false
  | t+1,c => match Z.kind c.state with
    | .accepting => true
    | .rejecting => false
    | .existential =>
      evaluate Z x t (Z.step x c false) || evaluate Z x t (Z.step x c true)
    | .universal =>
      evaluate Z x t (Z.step x c false) && evaluate Z x t (Z.step x c true)

section
variable {Z : AlternatingMachine} {x : List Bool} {c : Z.Config}

theorem cases_accepts (Z : AlternatingMachine) (x : List Bool) (c : Z.Config) :
    Z.Accepts x c ↔ match Z.kind c.state with
      | .accepting => True
      | .rejecting => False
      | .existential => ∃ b, Z.Accepts x (Z.step x c b)
      | .universal => ∀ b, Z.Accepts x (Z.step x c b) := by
  constructor
  · intro h
    cases h with
    | accepting endState => rw [endState]; trivial
    | existential b splitState next => rw [splitState]; exact ⟨b,next⟩
    | universal splitState next => rw [splitState]; exact next
  · cases e : Z.kind c.state with
    | accepting => exact fun _ => .accepting e
    | rejecting => exact False.elim
    | existential =>
      rintro ⟨b,h⟩
      exact .existential b e h
    | universal => exact .universal e

theorem evaluate_correct {t k : Nat} (h : Z.HaltsWithin x c t) (enough : t ≤ k) :
    evaluate Z x k c = true ↔ Z.Accepts x c := by
  induction h generalizing k with
  | halted e =>
    rw [cases_accepts]
    rcases e with e | e <;> cases k <;> simp [evaluate,e]
  | @step c t _ ih =>
    cases k with
    | zero => omega
    | succ k =>
      have ih' (b : Bool) := ih b (Nat.le_of_succ_le_succ enough)
      rw [cases_accepts, evaluate]
      cases e : Z.kind c.state <;> simp [ih', Bool.exists_bool, Bool.forall_bool]

end

/-- Each code i receives one full progression of lengths. At its odd multiples
of 2^i, the number of trailing zeros recovers i. -/
def position (i j : Nat) := (2*j+1)*2^i

def trailing : Nat → Nat → Nat
  | 0, _ => 0
  | remaining+1, n =>
    if n%2 = 0 then trailing remaining (n/2)+1 else 0

theorem trailing_position (i j r : Nat) (hi : i ≤ r) :
    trailing r (position i j) = i := by
  induction i generalizing r with
  | zero =>
    have odd : position 0 j % 2 ≠ 0 := by rw [position,Nat.pow_zero,Nat.mul_one]; omega
    cases r <;> simp [trailing,odd]
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [show position (i+1) j = position i j * 2 by
            unfold position; rw [Nat.pow_succ, Nat.mul_assoc],
          trailing, if_pos (by omega), show position i j * 2 / 2 = position i j by omega, ih r (by omega)]

theorem position_large (i j : Nat) : i < position i j ∧ j ≤ position i j := by
  have p := Nat.two_pow_pos i
  exact ⟨Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_left _ (by omega)),
    Nat.le_trans (by omega : j ≤ 2*j+1) (Nat.le_mul_of_pos_right _ p)⟩

theorem step_size (i j : Nat) : position i (j+1) = position i j + 2^(i+1) := by
  unfold position
  ring

/-- Enumerate exactly once every completion of a given prefix. -/
def words : Nat → List Bool → List (List Bool)
  | 0,p => [p]
  | d+1,p => words d (p++[false]) ++ words d (p++[true])

theorem mem_words (d : Nat) (p x : List Bool) :
    x ∈ words d p ↔ ∃ t : List Bool, t.length = d ∧ x = p ++ t := by
  induction d generalizing p with
  | zero => simp [words]
  | succ d ih =>
    rw [words, List.mem_append, ih, ih]
    constructor
    · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
      · exact ⟨false :: t, by simp [ht], by simp⟩
      · exact ⟨true :: t, by simp [ht], by simp⟩
    · rintro ⟨t,ht,rfl⟩
      cases t with
      | nil => contradiction
      | cons b t =>
        have len : t.length = d := by simpa using ht
        cases b
        · exact Or.inl ⟨t, len, by simp⟩
        · exact Or.inr ⟨t, len, by simp⟩

theorem all_words (n : Nat) (x : List Bool) : x ∈ words n [] ↔ x.length = n := by
  simp [mem_words]

theorem words_nodup (d : Nat) (p : List Bool) : (words d p).Nodup := by
  induction d generalizing p with
  | zero => simp [words]
  | succ d ih =>
    rw [words, List.nodup_append]
    refine ⟨ih _,ih _,?_⟩
    intro x hx y hy eq
    obtain ⟨s,_,rfl⟩ := (mem_words _ _ _).mp hx
    obtain ⟨t,_,rfl⟩ := (mem_words _ _ _).mp hy
    simp at eq

theorem words_length (d : Nat) (p : List Bool) : (words d p).length = 2^d := by
  induction d generalizing p with
  | zero => simp [words]
  | succ d ih => rw [words,List.length_append,ih,ih,Nat.pow_succ,Nat.mul_two]

/-- A finite clock, chosen to dominate a constant times (n+1)^n plus
the same constant. It is intentionally very expensive. -/
def clock (n : Nat) := (n+1)^(n+1)

def forecast (Z : AlternatingMachine) (n : Nat) (x : List Bool) : Bool :=
  evaluate Z x (clock n) Z.initial

/-- When strictly fewer than half the words get a true answer, choose
true. Otherwise choose false. Either way at least half the forecasts err. -/
def oppose (Z : AlternatingMachine) (n : Nat) : Bool :=
  decide (2 * ((words n []).filter (forecast Z n)).length < 2^n)

def answer (n : Nat) : Bool := oppose (Decoder.machine.read (trailing n n)) n

def layout (n : Nat) : Nat := if answer n then 1 else 2

def language : Lang := {x | answer x.length = true}

theorem layout_cases (n : Nat) : layout n = 1 ∨ layout n = 2 := by
  unfold layout
  split <;> simp

theorem by_length (x : List Bool) : x ∈ language ↔ answer x.length = true := Iff.rfl

theorem half_for_any_forecast (Z : AlternatingMachine) (n : Nat) :
    ∃ bad : List (List Bool), bad.Nodup ∧ 2^n ≤ 2 * bad.length ∧
      ∀ x ∈ bad, x.length = n ∧ forecast Z n x ≠ oppose Z n := by
  let accept := (words n []).filter (forecast Z n)
  let reject := (words n []).filter (fun x => !forecast Z n x)
  have total : 2^n = accept.length + reject.length :=
    (words_length n []).symm.trans (List.length_eq_length_filter_add _)
  by_cases few : 2 * accept.length < 2^n
  · have o : oppose Z n = true := decide_eq_true few
    refine ⟨reject,List.Pairwise.filter _ (words_nodup n []), by omega, ?_⟩
    intro x hx
    obtain ⟨mem,wrong⟩ := List.mem_filter.mp hx
    exact ⟨(all_words n x).mp mem, by rw [o]; intro e; rw [e] at wrong; contradiction⟩
  · have o : oppose Z n = false := decide_eq_false few
    refine ⟨accept,List.Pairwise.filter _ (words_nodup n []), by omega, ?_⟩
    intro x hx
    obtain ⟨mem,wrong⟩ := List.mem_filter.mp hx
    exact ⟨(all_words n x).mp mem, by rw [o,wrong]; decide⟩

/-- At each assigned length there are at least 2^n/2 distinct inputs on
which the machine either exceeds the finite clock or misclassifies. -/
theorem recurring_errors (Z : AlternatingMachine) :
    ∃ i, ∀ j, let n := position i j
      ∃ bad : List (List Bool), bad.Nodup ∧ 2^n ≤ 2 * bad.length ∧
        ∀ x ∈ bad, x.length = n ∧ ∀ t ≤ clock n, Z.HaltsWithin x Z.initial t →
          ¬ (Z.Accepts x Z.initial ↔ x ∈ language) := by
  obtain ⟨i,eq⟩ := Decoder.machine.onto Z
  refine ⟨i, fun j => ?_⟩
  let n := position i j
  have decode : answer n = oppose Z n := by
    unfold answer
    rw [trailing_position i j n (position_large i j).1.le, eq]
  obtain ⟨bad,nd,many,wrong⟩ := half_for_any_forecast Z n
  refine ⟨bad,nd,many,fun x hx => ?_⟩
  obtain ⟨len,ne⟩ := wrong x hx
  refine ⟨len,fun t bound halts correct => ne ?_⟩
  rw [by_length,len,decode] at correct
  exact Bool.eq_iff_iff.mpr ((evaluate_correct halts bound).trans correct)

/-- A clock bound uniform in every proposed multiplicative constant. -/
theorem room (c T n : Nat) (hc : 2*c ≤ n) (ht : T ≤ (n+1)^n) :
    c*T+c ≤ clock n := by
  have pos : 0 < (n+1)^n := Nat.pow_pos (Nat.succ_pos n)
  have h := Nat.mul_le_mul_left c ht
  have l := Nat.le_mul_of_pos_right c pos
  have h' := Nat.mul_le_mul_right ((n+1)^n) hc
  unfold clock
  rw [Nat.pow_succ, Nat.mul_comm _ (n+1)]
  rw [Nat.mul_assoc] at h'
  rw [Nat.succ_mul]
  omega

open Filter

theorem outside_large {T : Nat → Nat} (h : ∀ᶠ n in atTop, T n ≤ (n+1)^n) :
    language ∉ ATIME T := by
  rintro ⟨Z,c,good⟩
  obtain ⟨N,ht⟩ := eventually_atTop.mp h
  obtain ⟨i,err⟩ := recurring_errors Z
  let j := max N (2*c)
  let n := position i j
  have big : j ≤ n := (position_large i j).2
  have enough : c * T n + c ≤ clock n := room c (T n) n (by omega) (ht n (by omega))
  obtain ⟨bad,_,many,all⟩ := err j
  have nonempty : bad ≠ [] := by
    have := Nat.two_pow_pos (position i j)
    intro empty
    rw [empty,List.length_nil] at many
    omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil bad nonempty
  have reject := all x hx
  have right := good x
  rw [reject.1] at right
  exact reject.2 _ enough right.1 right.2

theorem outside {T : Nat → Nat} (h : ∃ d : Nat, ∀ᶠ n in atTop, T n ≤ (n+1)^d) :
    language ∉ ATIME T := by
  obtain ⟨d,dominates⟩ := h
  exact outside_large ((dominates.and (eventually_ge_atTop d)).mono
    fun n hn => hn.1.trans (Nat.pow_le_pow_right (Nat.succ_pos n) hn.2))

theorem outside_polynomial (d : Nat) : language ∉ ATIME (poly d) := by
  refine outside ⟨d+1,(eventually_ge_atTop d).mono ?_⟩
  intro n hn
  unfold poly
  rw [Nat.pow_succ]
  have a : n^d ≤ (n+1)^d := Nat.pow_le_pow_left n.le_succ d
  have p : 0 < (n+1)^d := Nat.pow_pos (Nat.succ_pos n)
  have b := Nat.le_mul_of_pos_left n p
  rw [Nat.mul_succ]
  omega

/-- The exact expression of Theorem 10.3(a) when t=2 and w=2 log₂(n)+2.
The upstream definition uses a real ceiling. -/
theorem outside_speedup (a : Nat) : language ∉ ATIME
    (fun n => n + ⌈(2 : ℝ) ^ (3 / 4 : ℝ) *
      ((↑(2*n.log2+2) : ℝ) + Real.logb 2 (2 : ℝ)) ^ a⌉₊) := by
  refine outside ⟨2*a+2,(eventually_ge_atTop (2 : Nat)).mono ?_⟩
  intro n hn
  have small : (2:ℝ)^(3/4:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (3/4:ℝ) ≤ 1)
  have raw : ⌈(2 : ℝ) ^ (3 / 4 : ℝ) *
      ((↑(2*n.log2+2) : ℝ) + Real.logb 2 (2 : ℝ)) ^ a⌉₊ ≤ 2*(2*n.log2+3)^a := by
    apply Nat.ceil_le.mpr
    rw [Real.logb_self_eq_one (by norm_num)]
    push_cast
    have add : (2:ℝ) * n.log2 + 2 + 1 = 2 * n.log2 + 3 := by ring
    rw [add]
    exact mul_le_mul_of_nonneg_right small (by positivity)
  have base : 2*n.log2+3 ≤ (n+1)^2 := by
    nlinarith [Nat.log2_le_self n]
  have upper := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left base a)
  rw [← Nat.pow_mul] at upper
  have le : n+2 ≤ (n+1)^2 := by nlinarith
  have p : 0 < (n+1)^(2*a) := Nat.pow_pos (Nat.succ_pos n)
  have enough := Nat.mul_le_mul_right ((n+1)^(2*a)) le
  rw [Nat.add_mul] at enough
  have cover := Nat.le_mul_of_pos_right n p
  rw [Nat.pow_add, Nat.mul_comm ((n+1)^(2*a))]
  omega

#print axioms evaluate_correct
#print axioms answer
#print axioms layout
#print axioms recurring_errors
#print axioms outside_large
#print axioms outside
#print axioms outside_polynomial
#print axioms outside_speedup

/-- At every sufficiently large length on this progression, at least half
the input words are actually misclassified by a time-bounded machine. -/
theorem errors_on_progression (Z : AlternatingMachine) (T : Nat → Nat) (c : Nat)
    (h : ∀ᶠ n in atTop, T n ≤ (n+1)^n)
    (halts : ∀ x : List Bool, Z.HaltsWithin x Z.initial (c * T x.length + c)) :
    ∃ i J : Nat, ∀ j ≥ J, let n := position i j
      ∃ bad : List (List Bool), bad.Nodup ∧ 2^n ≤ 2 * bad.length ∧
        ∀ x ∈ bad, x.length = n ∧ ¬ (Z.Accepts x Z.initial ↔ x ∈ language) := by
  obtain ⟨N,ht⟩ := eventually_atTop.mp h
  obtain ⟨i,err⟩ := recurring_errors Z
  refine ⟨i, max N (2*c),fun j large => ?_⟩
  have big := (position_large i j).2
  have enough := room c (T (position i j)) (position i j) (by omega) (ht _ (by omega))
  obtain ⟨bad,nd,many,all⟩ := err j
  refine ⟨bad,nd,many,fun x hx => ?_⟩
  have halt := halts x
  obtain ⟨len,wrong⟩ := all x hx
  rw [len] at halt
  exact ⟨len,wrong _ enough halt⟩

/-- Tightness. Predict the first input bit, defaulting to false on the
empty word. There is no randomness and the two successor choices coincide. -/
def firstMachine : AlternatingMachine where
  states := 3
  tapes := 0
  start := 0
  kind q := if q.val = 0 then .existential else if q.val = 1 then .accepting else .rejecting
  action _ cell _ _ :=
    ⟨if cell = some true then 1 else 2, .stay, Fin.elim0, Fin.elim0⟩

theorem first_halts (x : List Bool) :
    firstMachine.HaltsWithin x firstMachine.initial 1 := by
  apply AlternatingMachine.HaltsWithin.step
  intro b
  cases x with
  | nil => exact .halted (.inr rfl)
  | cons a xs =>
    cases a
    · exact .halted (.inr rfl)
    · exact .halted (.inl rfl)

def misses (A : Nat → Bool) (x : List Bool) : Bool :=
  decide (x.head? = some true) != A x.length

theorem first_correct (A : Nat → Bool) (x : List Bool) :
    misses A x = true ↔ ¬ (firstMachine.Accepts x firstMachine.initial ↔ A x.length = true) := by
  rw [← evaluate_correct (first_halts x) (le_refl 1)]
  unfold misses
  cases x with
  | nil => cases A [].length <;> decide
  | cons b l =>
    cases A (b :: l).length <;> cases b <;> simp [evaluate, firstMachine, AlternatingMachine.initial,
      AlternatingMachine.step, TuringMachine.inputCell]

theorem fixed_head (A : Nat → Bool) (n : Nat) (b : Bool) :
    (words n [b]).filter (misses A) = if b = A (n+1) then [] else words n [b] := by
  have same (x : List Bool) (mem : x ∈ words n [b]) : misses A x = true ↔ b ≠ A (n+1) := by
    obtain ⟨t,len,rfl⟩ := (mem_words _ _ _).mp mem
    cases b <;> simp [misses,len]
  split
  · exact List.filter_eq_nil_iff.mpr (fun x hx yes => ((same x hx).mp yes) (by assumption))
  · exact List.filter_eq_self.mpr (fun x hx => (same x hx).mpr (by assumption))

/-- Exactly half the words at every positive length are wrongly classified,
for every choice of the length-only language. -/
theorem best_possible (A : Nat → Bool) (n : Nat) :
    ((words (n+1) []).filter (misses A)).length = 2^n := by
  rw [words,List.filter_append,List.length_append]
  change ((words n [false]).filter (misses A)).length +
    ((words n [true]).filter (misses A)).length = _
  rw [fixed_head,fixed_head]
  cases A (n+1) <;> simp [words_length]

#print axioms errors_on_progression
#print axioms first_halts
#print axioms first_correct
#print axioms best_possible

#eval layout 0
#eval layout 1

end SizeDepth.Effective
