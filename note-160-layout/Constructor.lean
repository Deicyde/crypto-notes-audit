import Effective

/-!
The same explicit layout defeats *constructors*, with the actual unary input
and binary output encodings of note 160. This direction does not assume
RAMSpeedup. A constructor is simulated one step at a time by an alternating
machine whose two moves agree. Its input tape holds arbitrary x, but its finite
control reads a virtual tape containing (10)^|x| 0.
-/

namespace SizeDepth.Effective
open Complexity

namespace Virtual

inductive Phase
  | pairFirst
  | pairSecond
  | rightEnd
  deriving DecidableEq

instance : Fintype Phase where
  elems := { .pairFirst, .pairSecond, .rightEnd }
  complete m := by cases m <;> simp

open Phase

def positionOnInput (j : Nat) := (j+1)/2

def phase (n j : Nat) : Phase :=
  if j%2 = 1 then pairFirst else if j = 2*n+2 then rightEnd else pairSecond

def read (m : Phase) (occupied : Bool) : Option Bool :=
  match m with
  | pairFirst => some occupied
  | pairSecond => if occupied then some false else none
  | rightEnd => none

def motion (m : Phase) (occupied : Bool) (d : Move) : Phase × Move :=
  match m, d with
  | p, .stay => (p, .stay)
  | pairFirst, .left => (pairSecond, .left)
  | pairFirst, .right => (if occupied then pairSecond else rightEnd, .stay)
  | pairSecond, .left => (if occupied then pairFirst else pairSecond, .stay)
  | pairSecond, .right => (pairFirst, .right)
  | rightEnd, .left => (pairFirst, .stay)
  | rightEnd, .right => (rightEnd, .stay)

def clamp (n j : Nat) (d : Move) : Nat := min ((j:ℤ) + d.offset).toNat (n+1)

theorem unary_pair (n : Nat) : encode (n+1) = true :: false :: encode n := by
  change (Tree.ofList (List.replicate (n+1) .nil)).word = _
  rw [List.replicate_succ]
  rfl

theorem unary_len (n : Nat) : (encode n).length = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unary_pair,List.length_cons,List.length_cons,ih]; omega

theorem unary_cell (n p : Nat) :
    TuringMachine.inputCell (encode n) p =
      if p = 0 ∨ 2*n+1 < p then none else some (decide (p%2 = 1 ∧ p ≤ 2*n)) := by
  induction n generalizing p with
  | zero =>
    change TuringMachine.inputCell [false] p = _
    match p with
    | 0 | 1 => rfl
    | i+2 => rw [if_pos (by omega)]; rfl
  | succ n ih =>
    rw [unary_pair]
    match p with
    | 0 => rfl
    | 1 => rw [if_neg (by omega), decide_eq_true (by omega)]; rfl
    | 2 => rw [if_neg (by omega), decide_eq_false (by omega)]; rfl
    | i+3 =>
      change TuringMachine.inputCell (encode n) (i+1) = _
      rw [ih]
      have e₁ : (i+1 = 0 ∨ 2*n+1 < i+1) = (i+3 = 0 ∨ 2*(n+1)+1 < i+3) :=
        propext (by omega)
      have e₂ : ((i+1)%2 = 1 ∧ i+1 ≤ 2*n) = ((i+3)%2 = 1 ∧ i+3 ≤ 2*(n+1)) :=
        propext (by omega)
      simp only [e₁,e₂]

theorem occupied (x : List Bool) (p : Nat) :
    (TuringMachine.inputCell x p).isSome = decide (0 < p ∧ p ≤ x.length) := by
  cases p with
  | zero => rfl
  | succ p =>
    by_cases h : p < x.length
    · rw [TuringMachine.inputCell,List.getElem?_eq_getElem h,decide_eq_true (by omega)]; rfl
    · rw [TuringMachine.inputCell,List.getElem?_eq_none (by omega),decide_eq_false (by omega)]; rfl

theorem correct_read (x : List Bool) (p : Nat) (hp : p ≤ 2*x.length+2) :
    read (phase x.length p) (TuringMachine.inputCell x (positionOnInput p)).isSome =
      TuringMachine.inputCell (encode x.length) p := by
  rw [occupied, unary_cell]
  unfold phase positionOnInput
  by_cases odd : p%2=1
  · rw [if_pos odd,read,if_neg (by omega)]
    have eq : (0 < (p+1)/2 ∧ (p+1)/2 ≤ x.length) = (p%2=1 ∧ p≤2*x.length) :=
      propext (by omega)
    simp only [eq]
  · rw [if_neg odd]
    by_cases last : p=2*x.length+2
    · rw [if_pos last,read,if_pos (by omega)]
    · rw [if_neg last,read,decide_eq_false (by omega : ¬ (p%2=1 ∧ p≤2*x.length))]
      by_cases blank : p=0
      · rw [decide_eq_false (by omega),if_pos (by omega : p = 0 ∨ 2*x.length+1 < p)]; rfl
      · rw [decide_eq_true (by omega),if_neg (by omega : ¬(p=0 ∨ 2*x.length+1 < p))]; rfl

theorem pair_first (n j : Nat) : pairFirst = phase n j ↔ j%2 = 1 := by
  unfold phase
  by_cases h : j%2 = 1
  · simp [h]
  · by_cases k : j = 2*n+2 <;> simp [h,k]

theorem pair_second (n j : Nat) :
    pairSecond = phase n j ↔ j%2 ≠ 1 ∧ j ≠ 2*n+2 := by
  unfold phase
  by_cases h : j%2 = 1
  · simp [h]
  · by_cases k : j = 2*n+2 <;> simp [h,k]

theorem right_end (n j : Nat) : rightEnd = phase n j ↔ j = 2*n+2 := by
  unfold phase
  by_cases h : j%2 = 1
  · simp [h]; omega
  · by_cases k : j = 2*n+2 <;> simp [h,k]

set_option maxHeartbeats 1000000 in
theorem correct_motion (x : List Bool) (p : Nat) (hp : p ≤ 2*x.length+2) (d : Move) :
    let r := motion (phase x.length p) (TuringMachine.inputCell x (positionOnInput p)).isSome d
    let j := clamp (encode x.length).length p d
    r.1 = phase x.length j ∧ clamp x.length (positionOnInput p) r.2 = positionOnInput j := by
  dsimp only
  rw [occupied, unary_len]
  unfold positionOnInput
  rcases Bool.eq_false_or_eq_true (decide (0 < (p+1)/2 ∧ (p+1)/2 ≤ x.length)) with live|live <;>
    rw [live] <;> simp only [decide_eq_true_eq,decide_eq_false_iff_not] at live <;>
    generalize hg : phase x.length p = z
  all_goals
    have current := hg.symm
    cases z <;> simp only [pair_first,pair_second,right_end] at current <;>
      cases d <;> simp only [motion,clamp,Move.offset,Bool.false_eq_true,↓reduceIte,
        pair_first,pair_second,right_end] <;> omega

/-- An output counter modulo 4 distinguishes the 5-bit encoding of binary
one from the 7-bit encoding of binary two. -/
def count (w : List Bool) : Fin 4 := Fin.ofNat 4 w.length

def bump (r : Fin 4) (o : Option Bool) : Fin 4 := Fin.ofNat 4 (r.val + o.toList.length)

theorem bump_count (w : List Bool) (o : Option Bool) :
    bump (count w) o = count (w ++ o.toList) := by
  apply Fin.ext
  change (w.length % 4 + o.toList.length) % 4 = (w ++ o.toList).length % 4
  rw [List.length_append]
  omega

theorem count_layout (n : Nat) :
    (count (encode (Binary.mk (layout n)))).val = 1 ↔ answer n = true := by
  unfold layout
  cases answer n <;> decide

variable (M : TuringMachine)
abbrev Control := Option (Fin M.states) × Phase × Fin 4

-- The numbering of a finite control is a parameter. It has no role in
-- computing the layout, which is already defined in the imported module.
variable {s : Nat} (e : Control M ≃ Fin s)

def machine : AlternatingMachine where
  states := s
  tapes := M.tapes
  start := e (some M.start, pairFirst, 0)
  kind z :=
    let (q,_,r) := e.symm z
    match q with
    | none => if r.val = 1 then .accepting else .rejecting
    | some _ => .existential
  action z a tape _ :=
    let (q,m,r) := e.symm z
    let act := M.action (q.getD M.start) (read m a.isSome) tape
    let h := motion m a.isSome act.inputMove
    ⟨e (act.next, h.1, bump r act.print), h.2, act.write, act.move⟩

def liftConfig (x : List Bool) (c : M.Config) : (machine M e).Config :=
  ⟨e (c.state, phase x.length c.inputHead, count c.output), positionOnInput c.inputHead, c.tape, c.head⟩

theorem lift_init (x : List Bool) :
    liftConfig M e x (M.run (encode x.length) 0) = (machine M e).initial := by
  simp [liftConfig, machine, AlternatingMachine.initial,TuringMachine.run,phase,positionOnInput,count]
  all_goals rfl

theorem lift_step (x : List Bool) (c : M.Config) (q : Fin M.states) (hq : c.state = some q)
    (bound : c.inputHead ≤ 2*x.length+2) (b : Bool) :
    (machine M e).step x (liftConfig M e x c) b =
      liftConfig M e x (M.step (encode x.length) c) := by
  let a := M.action q (TuringMachine.inputCell (encode x.length) c.inputHead) fun k => c.tape k (c.head k)
  have move := correct_motion x c.inputHead bound a.inputMove
  dsimp only [clamp] at move
  simp only [AlternatingMachine.step, liftConfig, machine, Equiv.symm_apply_apply,
    TuringMachine.step, hq, Option.getD_some, correct_read x _ bound, bump_count]
  exact congrArg₂ (fun m p => AlternatingMachine.Config.mk (Z := machine M e)
    (e (a.next, m, count (c.output ++ a.print.toList))) p
    (fun k i => if i = c.head k then a.write k else c.tape k i)
    (fun k => c.head k + (a.move k).offset)) move.1 move.2

theorem inputHead_bound (n t : Nat) : (M.run (encode n) t).inputHead ≤ 2*n+2 := by
  induction t with
  | zero => simp [TuringMachine.run]
  | succ t ih =>
    rw [TuringMachine.run,TuringMachine.step]
    split
    · exact ih
    · simp only [unary_len]
      exact Nat.min_le_right _ _

theorem final_stable (w : List Bool) (t r : Nat) (h : (M.run w t).state = none) :
    M.run w (t+r) = M.run w t := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.add_succ,TuringMachine.run,ih,TuringMachine.step,h]

theorem simulate_from (x y : List Bool) (r t : Nat) (h : M.Outputs (encode x.length) y (t+r)) :
    (machine M e).HaltsWithin x (liftConfig M e x (M.run (encode x.length) t)) r ∧
    ((machine M e).Accepts x (liftConfig M e x (M.run (encode x.length) t)) ↔ (count y).val = 1) := by
  induction r generalizing t with
  | zero =>
    obtain ⟨stop,out⟩ := h
    rw [cases_accepts]
    simp only [Nat.add_zero] at stop out
    have tag : (machine M e).kind (liftConfig M e x (M.run (encode x.length) t)).state =
        (if (count y).val = 1 then .accepting else .rejecting) := by
      simp only [machine,liftConfig,Equiv.symm_apply_apply,stop,out]
    by_cases one : (count y).val = 1
    · rw [if_pos one] at tag
      rw [tag]
      exact ⟨.halted (.inl tag),by simp [one]⟩
    · rw [if_neg one] at tag
      rw [tag]
      exact ⟨.halted (.inr tag),by simp [one]⟩
  | succ r ih =>
    have later := ih (t+1) (by rw [show t+1+r = t + (r+1) by omega]; exact h)
    cases hq : (M.run (encode x.length) t).state with
    | none =>
      rw [final_stable M _ t 1 hq] at later
      have tag : (machine M e).kind (liftConfig M e x (M.run (encode x.length) t)).state =
          (if (count (M.run (encode x.length) t).output).val = 1 then .accepting else .rejecting) := by
        simp only [machine,liftConfig,Equiv.symm_apply_apply,hq]
      refine ⟨.halted ?_,later.2⟩
      rw [tag]
      split <;> simp
    | some q =>
      have tag : (machine M e).kind (liftConfig M e x (M.run (encode x.length) t)).state = .existential := by
        simp only [machine,liftConfig,Equiv.symm_apply_apply,hq]
      have step (b : Bool) := lift_step M e x _ q hq (inputHead_bound M x.length t) b
      constructor
      · apply AlternatingMachine.HaltsWithin.step
        intro b
        rw [step]
        exact later.1
      · rw [cases_accepts,tag]
        simp only [step]
        exact ⟨fun ⟨_,ha⟩ => later.2.mp ha, fun hy => ⟨false,later.2.mpr hy⟩⟩

theorem simulate (x : List Bool) (t : Nat)
    (h : M.Outputs (encode x.length) (encode (Binary.mk (layout x.length))) t) :
    (machine M e).HaltsWithin x (machine M e).initial t ∧
      ((machine M e).Accepts x (machine M e).initial ↔ x ∈ language) := by
  have sim := simulate_from M e x (encode (Binary.mk (layout x.length))) t 0 (by simpa using h)
  rw [lift_init,count_layout] at sim
  exact sim

end Virtual

/-- Conversely, for *any* packing that uses one or two bits per cell,
charging its construction time suffices to recover the attached length bit.
The time function and its constant are unchanged, even at length zero. -/
theorem length_channel {k T : Nat → Nat} (bits : ∀ n, k n = 1 ∨ k n = 2)
    (easy : ConstructibleIn k T) : {x : List Bool | k x.length = 1} ∈ ATIME T := by
  obtain ⟨M,c,correct⟩ := easy
  let e := Fintype.equivFin (Virtual.Control M)
  refine ⟨Virtual.machine M e,c,fun x => ?_⟩
  have sim := Virtual.simulate_from M e x (encode (Binary.mk (k x.length))) (c*T x.length+c) 0
    (by rw [Nat.zero_add]; exact correct x.length)
  rw [Virtual.lift_init] at sim
  refine ⟨sim.1,sim.2.trans ?_⟩
  change (Virtual.count (encode (Binary.mk (k x.length)))).val = 1 ↔ k x.length = 1
  rcases bits x.length with h|h <;> rw [h] <;> decide

#print axioms length_channel

open Filter

/-- Every proposed layout generator has its own infinite progression of
lengths. At each such length, on the genuine unary encoding of n, it fails
to halt with the correct binary output anywhere up to the finite clock. -/
theorem constructor_errors (M : TuringMachine) :
    ∃ i : Nat, ∀ j, let n := position i j
      ∀ t ≤ clock n, ¬ M.Outputs (encode n) (encode (Binary.mk (layout n))) t := by
  let e := Fintype.equivFin (Virtual.Control M)
  obtain ⟨i,err⟩ := recurring_errors (Virtual.machine M e)
  refine ⟨i,fun j => ?_⟩
  obtain ⟨bad,_,many,all⟩ := err j
  have nonempty : bad ≠ [] := by
    have := Nat.two_pow_pos (position i j)
    intro empty
    rw [empty,List.length_nil] at many
    omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil bad nonempty
  obtain ⟨len,wrong⟩ := all x hx
  intro n t bound out
  obtain ⟨halt,correct⟩ := Virtual.simulate M e x t (by rw [len]; exact out)
  exact wrong t bound halt correct

/-- Even the *layout itself* is outside every such construction budget.
No assumption about the RAM simulation theorem or a RAM processor occurs. -/
theorem no_constructor {T : Nat → Nat} (h : ∀ᶠ n in atTop, T n ≤ (n+1)^n) :
    ¬ ConstructibleIn layout T := by
  rintro ⟨M,c,correct⟩
  obtain ⟨N,ht⟩ := eventually_atTop.mp h
  obtain ⟨i,err⟩ := constructor_errors M
  let j := max N (2*c)
  let n := position i j
  have big : j ≤ n := (position_large i j).2
  have enough : c*T n + c ≤ clock n := room c (T n) n (by omega) (ht n (by omega))
  exact err j _ enough (correct n)

theorem no_constructor_speedup :
    ¬ ConstructibleIn layout (fun n => n + ⌈(2 : ℝ)^(3/4:ℝ)⌉₊) := by
  apply no_constructor
  refine (eventually_ge_atTop (2:Nat)).mono ?_
  intro n hn
  have coeff : ⌈(2 : ℝ)^(3/4:ℝ)⌉₊ ≤ 2 := by
    apply Nat.ceil_le.mpr
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (3/4:ℝ) ≤ 1)
  refine Nat.le_trans ?_ (Nat.pow_le_pow_right (Nat.succ_pos n) hn)
  nlinarith

/-- Failure even for a hypothetical polynomial-time constructor measured
against the length 2n+1 of the unary tree code, using the shared PolyTime. -/
theorem layout_not_polytime : ¬ PolyTime (fun n : Nat => Binary.mk (layout n)) := by
  rintro ⟨M,c,correct⟩
  obtain ⟨i,err⟩ := constructor_errors M
  let j := 2*c+1
  let n := position i j
  have big : 2*c+1 ≤ n := (position_large i j).2
  have small : codeLength n + 1 ≤ (n+1)^2 := by
    change (encode n).length + 1 ≤ _
    rw [Virtual.unary_len]
    nlinarith
  have upper := Nat.pow_le_pow_left small c
  rw [← Nat.pow_mul] at upper
  have bound : (codeLength n + 1)^c ≤ clock n :=
    upper.trans (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
  exact err j _ bound (correct n)

#print axioms Virtual.correct_read
#print axioms Virtual.correct_motion
#print axioms Virtual.lift_step
#print axioms Virtual.simulate
#print axioms constructor_errors
#print axioms no_constructor
#print axioms no_constructor_speedup
#print axioms layout_not_polytime

end SizeDepth.Effective
