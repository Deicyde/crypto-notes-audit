import AllWidths
import Shared.Complexity.Boolean.Basic
import MALowerBound.Definitions.Oracles
import MALowerBound.Definitions.Classes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Comparing the two oracle circuit size measures in Proposition 11.1

The imported classes and upper-bound circuits use the upstream definitions.
PaperCircuit.Circuit is the charged topological syntax. The bidirectional
translations include constant sources and outputs that select input wires.
-/

noncomputable section
namespace MALowerBound.Gap
open Complexity Classical

variable {n s t : Nat}

def address (s : Nat) (x : Fin n → Bool) (i : Nat) : List Bool :=
  List.ofFn fun j : Fin s => if h : j.val < n then x ⟨j.val,h⟩ else i.testBit (j.val-n)

theorem address_length (x : Fin n → Bool) (i : Nat) : (address s x i).length = s :=
  List.length_ofFn

theorem address_unique (wide : n + n ≤ s) (x y : Fin n → Bool) {i j : Nat}
    (hi : i < 2^n) (hj : j < 2^n) (eq : address s x i = address s y j) : x = y ∧ i = j := by
  have same (k : Nat) (hk : k < s) :
      (if h : k < n then x ⟨k,h⟩ else i.testBit (k-n)) =
      (if h : k < n then y ⟨k,h⟩ else j.testBit (k-n)) := by
    have ge := congrArg (fun l => l[k]?) eq
    simpa [address, hk] using ge
  constructor
  · funext k
    simpa [k.isLt] using same k.val (by omega)
  · apply Nat.eq_of_testBit_eq
    intro k
    by_cases low : k < n
    · simpa [show ¬k+n < n by omega] using same (k+n) (by omega)
    · have bound : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right Nat.two_pos (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi bound),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj bound)]

end MALowerBound.Gap
end

#print axioms MALowerBound.Gap.address_unique

/-!
# One charged circuit for each bounded-fan-in library circuit

The source is the pinned shared definition used by note 156. The target
circuit has binary gates of cost one and oracle gates of cost arity plus one.
We preserve evaluation on all inputs with one circuit. A binary truth table
of arity zero or one is padded with unused arguments.
-/

namespace PaperCircuit
open Complexity (Source)
variable {n m b : Nat}

/-- Translate one gate, using a dummy source when fewer than two inputs are read. -/
theorem realize {A : Oracle} (g : Complexity.Gate) (allowed : Complexity.GateSet.oracle A b g)
    (args : Fin g.arity → Fin m) (dummy : Fin m) :
    ∃ gate : Gate m, gate.cost ≤ b+1 ∧
      ∀ y : Wires m, gate.eval A y = g.fn (fun i => y (args i)) := by
  rcases allowed with binary | ⟨width, ask⟩
  · change g.arity ≤ 2 at binary
    let source (i : Nat) := if h : i < g.arity then args ⟨i,h⟩ else dummy
    let op (a c : Bool) := g.fn (fun i => if i.val = 0 then a else c)
    refine ⟨.binary op (source 0) (source 1), Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    intro y
    apply congrArg g.fn
    funext i
    change (if i.val = 0 then y (source 0) else y (source 1)) = y (args i)
    have at_i : source i.val = args i := by simp [source]
    by_cases first : i.val = 0
    · rw [ite_eq_left first, ← first, at_i]
    · have second : i.val = 1 := by omega
      rw [ite_eq_right first, ← second, at_i]
  · refine ⟨.query (List.ofFn args), ?_, ?_⟩
    · simpa [Gate.cost] using width
    · intro y
      rw [Gate.eval, List.map_ofFn, ask]
      rfl

/-- At boundary j, the available wires simultaneously realize every source
that does not reference a gate numbered j or higher. -/
def Available (C : Complexity.Circuit (Fin n) Unit) (j : Nat) (state : Wires n → Wires m) : Prop :=
  ∀ w : Source (Fin n) C.size, (∀ i, w = .gate i → i.val < j) →
    ∃ wire : Fin m, ∀ x, state x wire = C.wire x w

theorem start (C : Complexity.Circuit (Fin n) Unit) : Available C 0 input := by
  intro w old
  cases w with
  | input i =>
    exact ⟨i.succ.succ, fun x => by simp [input, push, Complexity.Circuit.wire]⟩
  | const b =>
    cases b with
    | false => exact ⟨0, fun _ => rfl⟩
    | true => exact ⟨(0 : Fin (n+1)).succ, fun _ => rfl⟩
  | gate i => exact False.elim (Nat.not_lt_zero _ (old i rfl))

theorem extend {A : Oracle} {C : Complexity.Circuit (Fin n) Unit}
    (j : Fin C.size) (allowed : Complexity.GateSet.oracle A b (C.gate j))
    (state : Wires n → Wires m) (available : Available C j.val state) :
    ∃ gate : Gate m, gate.cost ≤ b+1 ∧
      Available C (j.val+1) (fun x => push (gate.eval A (state x)) (state x)) := by
  have supplied (i : Fin (C.gate j).arity) :=
    available (C.arg j i) (fun k e => C.acyclic j i k e)
  let args (i : Fin (C.gate j).arity) := Classical.choose (supplied i)
  obtain ⟨dummy,_⟩ := available (.const false) (by intro i e; contradiction)
  obtain ⟨gate, cheap, spec⟩ := realize (C.gate j) allowed args dummy
  refine ⟨gate,cheap,?_⟩
  intro w old
  by_cases isNew : w = .gate j
  · subst w
    refine ⟨0,?_⟩
    intro x
    change gate.eval A (state x) = C.value x j
    rw [spec, Complexity.Circuit.value_eq]
    apply congrArg (C.gate j).fn
    funext i
    exact Classical.choose_spec (supplied i) x
  · have earlier (i : Fin C.size) (e : w = .gate i) : i.val < j.val := by
      have le := old i e
      have diff : i.val ≠ j.val := fun eq => isNew (e.trans (congrArg Source.gate (Fin.ext eq)))
      omega
    obtain ⟨wire, law⟩ := available w earlier
    refine ⟨wire.succ,?_⟩
    intro x
    simp only [push, Fin.cases_succ]
    exact law x

theorem suffix {A : Oracle} {C : Complexity.Circuit (Fin n) Unit}
    (width bill : Nat → Nat)
    (allowed : ∀ j, Complexity.GateSet.oracle A (width j.val) (C.gate j))
    (pay : ∀ j : Fin C.size, width j.val + 1 + bill (j.val+1) ≤ bill j.val)
    (remaining j : Nat)
    (count : j + remaining = C.size)
    (state : Wires n → Wires m) (available : Available C j state) :
    ∃ c : Circuit m, c.cost ≤ bill j ∧ ∀ x, c.eval A (state x) = C.eval x () := by
  induction remaining generalizing j m with
  | zero =>
    obtain ⟨wire, law⟩ := available (C.out ()) (by intro i _; omega)
    exact ⟨.out wire, Nat.zero_le _, fun x => (law x).trans (C.eval_eq x ()).symm⟩
  | succ remaining ih =>
    let pos : Fin C.size := ⟨j,by omega⟩
    obtain ⟨gate, cheap, next⟩ := extend pos (allowed pos) state available
    obtain ⟨rest, cost, spec⟩ := ih (j+1) (by omega) _ next
    refine ⟨.step gate rest, ?_, ?_⟩
    · exact Nat.le_trans (Nat.add_le_add cheap cost) (pay pos)
    · exact fun x => spec x

/-- The statement is uniform in the oracle and in the circuit input. -/
theorem translate_oracle {A : Oracle} {f : Wires n → Bool}
    (h : Complexity.InSize (Complexity.GateSet.oracle A b) f b) :
    ∃ c : Small n (b*(b+1)), ∀ x, c.val.eval A (input x) = f x := by
  obtain ⟨C,allowed,size,eq⟩ := h
  let bill (j : Nat) := (C.size-j)*(b+1)
  have pay (j : Fin C.size) : b+1 + bill (j.val+1) ≤ bill j.val := by
    unfold bill
    rw [show C.size - j.val = (C.size - (j.val+1))+1 by omega, Nat.succ_mul _ (b+1),
      Nat.add_comm (b+1)]
  obtain ⟨c,cost,spec⟩ := suffix (fun _ => b) bill allowed pay C.size 0 (Nat.zero_add _) input (start C)
  refine ⟨⟨c, Nat.le_trans cost (Nat.mul_le_mul_right _ size)⟩, ?_⟩
  intro x
  exact (spec x).trans (congrFun (congrFun eq x) ())

open Classical in
theorem translate {A : Complexity.Lang} {f : Wires n → Bool}
    (h : Complexity.InSize (MALowerBound.gatesWith A b) f b) :
    ∃ c : Small n (b*(b+1)), ∀ x, c.val.eval (fun q => decide (q ∈ A)) (input x) = f x :=
  translate_oracle h

/-- Read a Boolean oracle as its membership predicate in the upstream slice. -/
def language (A : Oracle) : Complexity.Lang := fun q => A q = true

theorem translate_bool {A : Oracle} {f : Wires n → Bool}
    (h : Complexity.InSize (MALowerBound.gatesWith (language A) b) f b) :
    ∃ c : Small n (b*(b+1)), ∀ x, c.val.eval A (input x) = f x := by
  classical
  obtain ⟨c,spec⟩ := translate h
  have same : (fun q => decide (q ∈ language A)) = A := by
    funext q
    exact Bool.decide_eq_true
  rw [same] at spec
  exact ⟨c,spec⟩

#print axioms translate_oracle
#print axioms translate
#print axioms translate_bool
end PaperCircuit

/-!
# Equality in the conversion forces every gate to use the whole budget

For a concrete upstream circuit C, charge at most one per gate plus
C.wires. If the cheapest charged circuit already costs b(b+1), every
upstream witness at budget b must have b gates of arity b. For b > 2,
each such gate must be an oracle gate. This argument applies to any
oracle and any Boolean function with that extremal cost.
-/

namespace PaperCircuit.Maximum
variable {n b : Nat}

/-- Charge at most one plus each original gate’s arity. -/
theorem wire_translation (A : Oracle) (C : Complexity.Circuit (Fin n) Unit)
    (allowed : C.Over (Complexity.GateSet.oracle A b)) :
    ∃ d : Circuit (n+2), d.cost ≤ C.size + C.wires ∧
      ∀ x, d.eval A (input x) = C.eval x () := by
  let arities := List.ofFn (fun j => (C.gate j).arity)
  let width (j : Nat) := if h : j < C.size then (C.gate ⟨j,h⟩).arity else 0
  let bill (j : Nat) := (C.size-j) + (arities.drop j).sum
  have ok (j : Fin C.size) : Complexity.GateSet.oracle A (width j.val) (C.gate j) := by
    rcases allowed j with binary | ⟨_,oracle⟩
    · exact Or.inl binary
    · exact Or.inr ⟨by simp [width],oracle⟩
  have pay (j : Fin C.size) : width j.val + 1 + bill (j.val+1) ≤ bill j.val := by
    have i : j.val < arities.length := by simp [arities]
    have head : arities[j.val] = width j.val := by
      simp only [arities, List.getElem_ofFn, width, j.isLt, dite_true]
    unfold bill
    rw [List.drop_eq_getElem_cons i,List.sum_cons,head]
    omega
  obtain ⟨d, bound, spec⟩ := suffix width bill ok pay C.size 0 (Nat.zero_add _) input (start C)
  unfold bill at bound
  rw [Nat.sub_zero,List.drop_zero] at bound
  exact ⟨d,bound,spec⟩

theorem sum_saturated (L : List Nat) (le : ∀ a ∈ L, a ≤ b) :
    L.sum ≤ L.length*b ∧ (L.sum = L.length*b → ∀ a ∈ L, a = b) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := le a List.mem_cons_self
    obtain ⟨small,full⟩ := ih (fun z hz => le z (List.mem_cons_of_mem _ hz))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    refine ⟨by omega, ?_⟩
    intro eq z hz
    rcases List.mem_cons.mp hz with e | h
    · omega
    · exact full (by omega) z h

theorem saturation {A : Oracle} {f : Wires n → Bool} (hb : 2 < b)
    (minimum : ∀ d : Circuit (n+2), (∀ x, d.eval A (input x) = f x) → b*(b+1) ≤ d.cost)
    (C : Complexity.Circuit (Fin n) Unit)
    (allowed : C.Over (MALowerBound.gatesWith (language A) b))
    (size : C.size ≤ b) (same : ∀ x, C.eval x () = f x) :
    C.size = b ∧ C.wires = b*b ∧
      ∀ j, (C.gate j).arity = b ∧ ∀ y, (C.gate j).fn y = A (List.ofFn y) := by
  classical
  have ok : C.Over (Complexity.GateSet.oracle A b) := by
    have eq : MALowerBound.gatesWith (language A) b = Complexity.GateSet.oracle A b := by
      unfold MALowerBound.gatesWith
      rw [show (fun q => decide (q ∈ language A)) = A from funext fun _ => Bool.decide_eq_true]
    exact eq ▸ allowed
  have le (j : Fin C.size) : (C.gate j).arity ≤ b := by
    rcases ok j with binary | ⟨bound,_⟩
    · exact Nat.le_trans binary (Nat.le_of_lt hb)
    · exact bound
  obtain ⟨d,charge,represents⟩ := wire_translation A C ok
  have need := minimum d (fun x => (represents x).trans (same x))
  let widths := List.ofFn (fun j => (C.gate j).arity)
  obtain ⟨small,full⟩ := sum_saturated (b := b) widths (by
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact le j)
  have len : widths.length = C.size := List.length_ofFn
  rw [len] at small full
  change C.wires ≤ C.size*b at small
  have cap := Nat.mul_le_mul_right b size
  rw [Nat.mul_add, Nat.mul_one] at need
  have exactSize : C.size = b := by omega
  have wires : C.wires = b*b := by omega
  have tight : widths.sum = C.size*b := by rw [exactSize]; exact wires
  refine ⟨exactSize,wires,?_⟩
  intro j
  have width := full tight _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  refine ⟨width,?_⟩
  rcases ok j with binary | ⟨_,oracle⟩
  · change (C.gate j).arity ≤ 2 at binary
    omega
  · exact oracle

#print axioms wire_translation
#print axioms saturation
end PaperCircuit.Maximum

/-!
# Charged circuits embed into the upstream size convention at the same budget

The intermediate circuit exposes every wire as an output. Appending a gate
extends its output tuple at the front, in the order used by PaperCircuit.push.
The final projection costs nothing. This is the inclusion used in transferring
the circuit lower bound to the paper convention.
-/

namespace PaperCircuit
namespace Reverse

open Complexity (Source GateSet)
variable {m n s b : Nat} {A : Oracle}

structure Node (α : Type) where
  op : Complexity.Gate
  arg : Fin op.arity → α

def Node.read {α : Type} (d : Node α) (x : α → Bool) := d.op.fn (fun i => x (d.arg i))

def Node.map {α β : Type} (f : α → β) (d : Node α) : Node β := ⟨d.op, f ∘ d.arg⟩

theorem Node.congr {α β : Type} (d : Node α) (f : α → β) (x : β → Bool) (y : α → Bool)
    (agree : ∀ i, x (f (d.arg i)) = y (d.arg i)) : (d.map f).read x = d.read y := by
  exact congrArg d.op.fn (funext agree)

def node (A : Oracle) : Gate m → Node (Fin m)
  | .binary op i j => ⟨⟨2,fun x => op (x 0) (x 1)⟩, fun k => if k.val = 0 then i else j⟩
  | .query args => ⟨⟨args.length,fun x => A (List.ofFn x)⟩, fun k => args[k.val]⟩

theorem node_read (A : Oracle) (g : Gate m) (x : Wires m) :
    (node A g).read x = g.eval A x := by
  cases g with
  | binary => rfl
  | query args =>
    change A (List.ofFn (fun i : Fin args.length => x args[i.val])) = A (args.map x)
    have h := List.map_ofFn (g := x) (f := fun i : Fin args.length => args[i.val])
    rw [List.ofFn_getElem] at h
    exact congrArg A h.symm

theorem node_allowed (A : Oracle) (g : Gate m) (le : g.cost ≤ b) :
    GateSet.oracle A b (node A g).op := by
  cases g with
  | binary => exact Or.inl (Nat.le_refl 2)
  | query args =>
    change args.length + 1 ≤ b at le
    exact Or.inr ⟨show args.length ≤ b by omega, fun _ => rfl⟩

abbrev SourceAt (n s : Nat) := Source (Fin n) s
abbrev OpenCircuit (n m : Nat) := Complexity.Circuit (Fin n) (Fin m)

def widen : SourceAt n s → SourceAt n (s+1)
  | .const x => .const x
  | .input i => .input i
  | .gate j => .gate j.castSucc

theorem widen_gate (v : SourceAt n s) (i : Fin (s+1)) (e : widen v = .gate i) :
    ∃ j, v = .gate j ∧ i = j.castSucc := by
  cases v with
  | gate j => exact ⟨j,rfl,(Source.gate.inj e).symm⟩
  | const | input => contradiction

theorem widen_read (x : Wires n) (a : Wires s) (a' : Wires (s+1)) (v : SourceAt n s)
    (agree : ∀ j, v = .gate j → a' j.castSucc = a j) :
    (widen v).value x a' = v.value x a := by
  cases v with
  | gate j => exact agree j rfl
  | const | input => rfl

def old (C : OpenCircuit n m) (i : Fin C.size) : Node (SourceAt n C.size) :=
  ⟨C.gate i, C.arg i⟩

def blocks (C : OpenCircuit n m) (A : Oracle) (g : Gate m) :
    Fin (C.size+1) → Node (SourceAt n (C.size+1)) :=
  Fin.lastCases (motive := fun _ => Node (SourceAt n (C.size+1)))
    ((node A g).map (fun i => widen (C.out i))) (fun i => (old C i).map widen)

def Earlier (j : Fin s) (d : Node (SourceAt n s)) : Prop :=
  ∀ a i, d.arg a = .gate i → i < j

theorem earlier (C : OpenCircuit n m) (A : Oracle) (g : Gate m) (j : Fin (C.size+1)) :
    Earlier j (blocks C A g j) := by
  cases j using Fin.lastCases with
  | last =>
    rw [blocks, Fin.lastCases_last]
    intro a i e
    obtain ⟨k,_,rfl⟩ := widen_gate (C.out ((node A g).arg a)) i e
    exact Fin.castSucc_lt_last _
  | cast j =>
    rw [blocks, Fin.lastCases_castSucc]
    intro a i e
    obtain ⟨k,eq,rfl⟩ := widen_gate (C.arg j a) i e
    exact Fin.castSucc_lt_castSucc_iff.mpr (C.acyclic j a k eq)

def append (C : OpenCircuit n m) (A : Oracle) (g : Gate m) : OpenCircuit n (m+1) where
  size := C.size + 1
  gate j := (blocks C A g j).op
  arg j := (blocks C A g j).arg
  out := Fin.cases (motive := fun _ => SourceAt n (C.size+1))
    (.gate (Fin.last C.size)) (fun i => widen (C.out i))
  acyclic := earlier C A g

theorem append_allowed (C : OpenCircuit n m) (g : Gate m)
    (ok : C.Over (GateSet.oracle A b)) (le : g.cost ≤ b) :
    (append C A g).Over (GateSet.oracle A b) := by
  intro j
  change Fin (C.size+1) at j
  change GateSet.oracle A b (blocks C A g j).op
  cases j using Fin.lastCases with
  | last =>
    rw [blocks, Fin.lastCases_last]
    exact node_allowed A g le
  | cast j =>
    rw [blocks, Fin.lastCases_castSucc]
    exact ok j

theorem append_value (C : OpenCircuit n m) (A : Oracle) (g : Gate m) (x : Wires n)
    (j : Fin (C.size+1)) :
    (append C A g).value x j = (blocks C A g j).read ((append C A g).wire x) :=
  Complexity.Circuit.value_eq _ _ _

theorem preserved (C : OpenCircuit n m) (A : Oracle) (g : Gate m) (x : Wires n)
    (j : Fin C.size) :
    (append C A g).value x j.castSucc = C.value x j := by
  rw [append_value, blocks, Fin.lastCases_castSucc, Complexity.Circuit.value_eq C]
  apply Node.congr (old C j) widen _ (C.wire x)
  intro a
  apply widen_read x (C.value x) ((append C A g).value x)
  intro i e
  have forward : i < j := C.acyclic j a i e
  exact preserved C A g x i
termination_by j.val
decreasing_by exact forward

theorem preserved_wire (C : OpenCircuit n m) (A : Oracle) (g : Gate m) (x : Wires n)
    (w : SourceAt n C.size) :
    (append C A g).wire x (widen w) = C.wire x w :=
  widen_read x (C.value x) ((append C A g).value x) w (fun j _ => preserved C A g x j)

theorem appended (C : OpenCircuit n m) (A : Oracle) (g : Gate m) (x : Wires n) :
    (append C A g).value x (Fin.last C.size) = g.eval A (C.eval x) := by
  rw [append_value, blocks, Fin.lastCases_last, ← node_read]
  apply Node.congr
  intro i
  exact (preserved_wire C A g x _).trans (C.eval_eq x _).symm

theorem extend_eval (C : OpenCircuit n m) (A : Oracle) (g : Gate m) (x : Wires n) :
    (append C A g).eval x = push (g.eval A (C.eval x)) (C.eval x) := by
  funext i
  rw [Complexity.Circuit.eval_eq]
  cases i using Fin.cases with
  | zero =>
    change (append C A g).wire x
      (Fin.cases (motive := fun _ => SourceAt n (C.size+1)) (.gate (Fin.last C.size))
        (fun i => widen (C.out i)) 0) = _
    rw [Fin.cases_zero]
    exact appended C A g x
  | succ i =>
    change (append C A g).wire x
      (Fin.cases (motive := fun _ => SourceAt n (C.size+1)) (.gate (Fin.last C.size))
        (fun i => widen (C.out i)) i.succ) = _
    rw [Fin.cases_succ, push, Fin.cases_succ]
    exact (preserved_wire C A g x _).trans (C.eval_eq x i).symm

def focus (C : OpenCircuit n m) (i : Fin m) : Complexity.Circuit (Fin n) Unit where
  size := C.size
  gate := C.gate
  arg := C.arg
  out _ := C.out i
  acyclic := C.acyclic

theorem focus_value (C : OpenCircuit n m) (i : Fin m) (x : Wires n) (j : Fin C.size) :
    (focus C i).value x j = C.value x j := by
  refine ((focus C i).value_eq x j).trans ?_
  rw [Complexity.Circuit.value_eq C]
  apply congrArg (C.gate j).fn
  funext a
  change (C.arg j a).value x ((focus C i).value x) = (C.arg j a).value x (C.value x)
  cases h : C.arg j a with
  | input | const => rfl
  | gate k =>
    have forward : k < j := C.acyclic j a k h
    exact focus_value C i x k
termination_by j.val
decreasing_by exact forward

theorem focus_eval (C : OpenCircuit n m) (i : Fin m) (x : Wires n) :
    (focus C i).eval x () = C.eval x i := by
  rw [Complexity.Circuit.eval_eq, Complexity.Circuit.eval_eq C]
  exact congrArg (Source.value x · (C.out i)) (funext (focus_value C i x))

def base (n : Nat) : OpenCircuit n (n+2) where
  size := 0
  gate := Fin.elim0
  arg j := Fin.elim0 j
  out := Fin.cases (motive := fun _ => SourceAt n 0) (.const false)
    (Fin.cases (motive := fun _ => SourceAt n 0) (.const true) Source.input)
  acyclic j := Fin.elim0 j

theorem base_eval (x : Wires n) : (base n).eval x = input x := by
  funext i
  rw [Complexity.Circuit.eval_eq]
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp [base, Complexity.Circuit.wire, input, push]

theorem continue_circuit (C : OpenCircuit n m) (c : Circuit m)
    (allowed : C.Over (GateSet.oracle A b)) (budget : C.size + c.cost ≤ b) :
    Complexity.InSize (GateSet.oracle A b) (fun x => c.eval A (C.eval x)) b := by
  induction c with
  | out i =>
    refine ⟨focus C i, allowed, ?_, ?_⟩
    · change C.size ≤ b
      exact Nat.le_trans (Nat.le_add_right _ _) budget
    · funext x u
      cases u
      exact focus_eval C i x
  | step g rest ih =>
    rw [Circuit.cost] at budget
    have pos : 0 < g.cost := by cases g <;> simp [Gate.cost]
    have ok := append_allowed C g allowed (by omega)
    have room : (append C A g).size + rest.cost ≤ b := by
      change C.size+1+rest.cost ≤ b
      omega
    have next := ih (append C A g) ok room
    simpa only [extend_eval, Circuit.eval] using next

end Reverse

theorem reverse_oracle {n b : Nat} (c : Small n b) (A : Oracle) :
    Complexity.InSize (Complexity.GateSet.oracle A b) (fun x => c.val.eval A (input x)) b := by
  have empty : (Reverse.base n).Over (Complexity.GateSet.oracle A b) := fun i => Fin.elim0 i
  have budget : (Reverse.base n).size + c.val.cost ≤ b := by
    rw [show (Reverse.base n).size = 0 by rfl, Nat.zero_add]
    exact c.property
  simpa only [Reverse.base_eval] using Reverse.continue_circuit (Reverse.base n) c.val empty budget

open Classical in
theorem reverse_lang {n b : Nat} (c : Small n b) (A : Complexity.Lang) :
    Complexity.InSize (MALowerBound.gatesWith A b)
      (fun x => c.val.eval (fun q => decide (q ∈ A)) (input x)) b :=
  reverse_oracle c _

theorem reverse_bool {n b : Nat} (c : Small n b) (A : Oracle) :
    Complexity.InSize (MALowerBound.gatesWith (language A) b)
      (fun x => c.val.eval A (input x)) b := by
  classical
  have eq : (fun q => decide (q ∈ language A)) = A := by
    funext q
    exact Bool.decide_eq_true
  have cover := reverse_lang c (language A)
  rw [eq] at cover
  exact cover

#print axioms reverse_oracle
#print axioms reverse_lang
#print axioms reverse_bool
end PaperCircuit

/-!
# One final lookup combines the inner answers

The first t gates query width-(t+1) words starting with false. The last
gate queries a word starting with true, followed by their t answers.
Constant sources and direct wires are the only other features used.
-/

namespace PaperCircuit.Maximum
open Complexity (Source)
variable {n t : Nat}

def nested (A : Oracle) (x : Wires n) (t : Nat) :=
  A (true :: List.ofFn (fun i : Fin t => A (false :: MALowerBound.Gap.address t x i.val)))

def incoming (n : Nat) (j : Fin (t+1)) : Fin (t+1) → Source (Fin n) (t+1) :=
  Fin.cases (motive := fun _ => Source (Fin n) (t+1))
    (.const (decide (j.val = t))) (fun i =>
      if j.val = t then .gate i.castSucc
      else if h : i.val < n then .input ⟨i.val,h⟩
      else .const (j.val.testBit (i.val-n)))

theorem earlier (j k i : Fin (t+1)) (eq : incoming n j k = .gate i) : i < j := by
  cases k using Fin.cases with
  | zero =>
    rw [incoming, Fin.cases_zero] at eq
    contradiction
  | succ k =>
    rw [incoming, Fin.cases_succ] at eq
    split at eq
    · rename_i last
      cases eq
      exact Fin.lt_def.mpr (by rw [Fin.val_castSucc,last]; exact k.isLt)
    · split at eq <;> contradiction

def nestedCircuit (A : Oracle) (n t : Nat) : Complexity.Circuit (Fin n) Unit where
  size := t+1
  gate _ := ⟨t+1, fun y => A (List.ofFn y)⟩
  arg j := incoming n j
  out _ := .gate (Fin.last t)
  acyclic := earlier

theorem nested_allowed (A : Oracle) (n t : Nat) :
    (nestedCircuit A n t).Over (MALowerBound.gatesWith (language A) (t+1)) := by
  intro _
  exact Or.inr ⟨Nat.le_refl _,fun _ => Bool.decide_eq_true.symm⟩

theorem read_gate (A : Oracle) (x : Wires n) (j : Fin (t+1)) :
    (nestedCircuit A n t).value x j =
      A (List.ofFn (fun k => (nestedCircuit A n t).wire x (incoming n j k))) :=
  Complexity.Circuit.value_eq _ _ _

theorem inner_answer (A : Oracle) (x : Wires n) (j : Fin t) :
    (nestedCircuit A n t).value x j.castSucc =
      A (false :: MALowerBound.Gap.address t x j.val) := by
  rw [read_gate, List.ofFn_succ]
  have ne := Nat.ne_of_lt j.isLt
  simp only [incoming, Fin.cases_zero, Fin.val_castSucc, decide_eq_false ne,
    Complexity.Circuit.wire, Complexity.Source.value, Fin.cases_succ, ite_eq_right ne]
  apply congrArg A
  apply congrArg (List.cons false)
  apply congrArg List.ofFn
  funext i
  by_cases h : i.val < n <;> simp [h]

theorem outer_answer (A : Oracle) (x : Wires n) (t : Nat) :
    (nestedCircuit A n t).eval x () = nested A x t := by
  rw [Complexity.Circuit.eval_eq]
  change (nestedCircuit A n t).value x (Fin.last t) = _
  rw [read_gate, List.ofFn_succ, nested]
  simp only [incoming, Fin.cases_zero, Fin.val_last, decide_true,
    Complexity.Circuit.wire, Complexity.Source.value, Fin.cases_succ, ite_true, inner_answer]

theorem nested_upper (A : Oracle) (n t : Nat) :
    Complexity.InSize (MALowerBound.gatesWith (language A) (t+1))
      (fun x : Wires n => nested A x t) (t+1) := by
  refine ⟨nestedCircuit A n t, nested_allowed A n t, Nat.le_refl _, ?_⟩
  funext x u
  cases u
  exact outer_answer A x t

#print axioms nestedCircuit
#print axioms nested_upper
end PaperCircuit.Maximum

noncomputable section
namespace PaperCircuit.Width
open MALowerBound Filter

theorem exponent (k : ℝ) (hk : 1 < k) :
    ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) < k ∧ k ≤ 2*(j : ℝ) := by
  by_cases h : k ≤ 2
  · exact ⟨1, le_rfl, by simpa using hk, by simpa using h⟩
  · have pos : 0 < k/2 := by linarith
    have lo := Nat.le_ceil (k/2)
    have hi := Nat.ceil_lt_add_one pos.le
    exact ⟨⌈k/2⌉₊, Nat.ceil_pos.mpr pos, by linarith, by linarith⟩

/-- Each real power with exponent greater than one lies in one of the
integer-exponent windows, at all sufficiently large input lengths. -/
theorem real_window (k : ℝ) (hk : 1 < k) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      3*n^j ≤ power k n ∧ power k n ≤ n^(2*j) := by
  obtain ⟨j,hj,lo,hi⟩ := exponent k hk
  obtain ⟨x,hx⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr lo)) 3
  refine ⟨j,hj,⌈x⌉₊+1,?_⟩
  intro n hn
  have base : (1 : ℝ) ≤ ↑n := by exact_mod_cast (by omega : 1 ≤ n)
  have positive : (0 : ℝ) < ↑n := lt_of_lt_of_le zero_lt_one base
  have large : x ≤ (n : ℝ) := (Nat.le_ceil x).trans (Nat.cast_le.mpr (by omega))
  have factor : (3 : ℝ) ≤ (n : ℝ)^(k-j) := hx n large
  have larger : k ≤ ((2*j : ℕ) : ℝ) := by simpa using hi
  unfold power
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, ← Real.rpow_natCast]
    calc
      _ ≤ (n : ℝ)^(k-j) * (n : ℝ)^(j : ℝ) :=
        mul_le_mul_of_nonneg_right factor (Real.rpow_nonneg positive.le _)
      _ = (n : ℝ)^k := by rw [← Real.rpow_add positive,sub_add_cancel]
  · apply Nat.floor_le_of_le
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le base larger

#print axioms exponent
#print axioms real_window
end PaperCircuit.Width
end

namespace PaperCircuit
open MALowerBound MALowerBound.Gap Filter

variable {n s b : Nat}

/-- Explicitly charged size. Inputs, constants and the final output wire are free. -/
def Charged (A : Oracle) (f : Wires n → Bool) (b : Nat) : Prop :=
  ∃ d : Circuit (n+2), d.cost ≤ b ∧ ∀ x, d.eval A (input x) = f x

def Budget (A : Oracle) (f : Wires n → Bool) (b : Nat) : Prop :=
  Complexity.InSize (gatesWith (language A) b) f b

theorem charged_to_budget {A : Oracle} {f : Wires n → Bool} (h : Charged A f b) :
    Budget A f b := by
  obtain ⟨d,cost,right⟩ := h
  have h' := reverse_bool (n := n) (b := b) ⟨d,cost⟩ A
  change Budget A (fun x => d.eval A (input x)) b at h'
  rwa [show (fun x => d.eval A (input x)) = f from funext right] at h'

theorem budget_to_charged {A : Oracle} {f : Wires n → Bool} (h : Budget A f b) :
    Charged A f (b*(b+1)) := by
  obtain ⟨d,h⟩ := translate_bool h
  exact ⟨d.val,d.property,h⟩

theorem budget_le {A : Oracle} {f : Wires n → Bool} (h : Budget A f b) (le : b ≤ s) :
    Budget A f s := by
  obtain ⟨C,ok,size,right⟩ := h
  refine ⟨C,?_,size.trans le,right⟩
  intro j
  rcases ok j with binary | ⟨bound,eval⟩
  · exact Or.inl binary
  · exact Or.inr ⟨bound.trans le,eval⟩

def rowInput (i : Fin (2^n)) : Wires n := fun j => i.val.testBit j.val

theorem rowInput_injective : Function.Injective (rowInput (n := n)) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases low : k < n
  · exact congrFun h ⟨k,low⟩
  · have span : 2^n ≤ 2^k := Nat.pow_le_pow_right Nat.two_pos (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le i.isLt span),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt span)]

/-- The tag bit separates all inner questions from every possible outer question. -/
def families : Width.Batches := fun n s h => {
  rows := rowInput
  inner := fun z => false :: address (s-1) (rowInput z.1) z.2.val
  outer := fun y => true :: List.ofFn y
  inner_width := by
    intro z
    have := h.2.1
    rw [List.length_cons,address_length]
    omega
  outer_width := by
    intro y
    have := h.2.1
    rw [List.length_cons,List.length_ofFn]
    omega
  inner_inj := by
    intro z v eq
    have := h.2.1
    have room := Width.columns h
    obtain ⟨hx,hi⟩ := address_unique (n := n) (s := s-1) (by omega)
      (rowInput z.1) (rowInput v.1)
      (show z.2.val < 2^n by omega) (show v.2.val < 2^n by omega) (List.cons.inj eq).2
    exact Prod.ext (rowInput_injective hx) (Fin.ext hi)
  outer_inj := by
    intro a b eq
    have same := (List.cons.inj eq).2
    funext i
    have at_i := congrArg (fun l => l[i.val]?) same
    simpa [i.isLt] using at_i
  disjoint := by intro z a eq; cases eq
}

def fixedOracle : Oracle := Width.chosenOracle families

def task (s : Nat) (x : Wires n) := Maximum.nested fixedOracle x (s-1)

theorem smallest_charge (h : Width.Supported n s) (d : Circuit (n+2))
    (agrees : ∀ x, d.eval fixedOracle (input x) = task s x) : s*(s+1) ≤ d.cost :=
  Width.cost_ge families n s h d (funext fun r => agrees (rowInput r))

theorem budget_attained (h : Width.Supported n s) :
    Budget fixedOracle (task (n := n) s) s := by
  have ex := Maximum.nested_upper fixedOracle n (s-1)
  have := h.2.1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at ex
  exact ex

theorem budget_minimal (h : Width.Supported n s) (trial : Budget fixedOracle (task (n := n) s) b) :
    s ≤ b := by
  obtain ⟨d,cost,agrees⟩ := budget_to_charged trial
  have need := (smallest_charge h d agrees).trans cost
  by_contra! lt
  have bad := Nat.mul_lt_mul_of_lt_of_le lt (Nat.succ_le_succ lt.le) (Nat.succ_pos s)
  exact (Nat.not_lt_of_le need) bad

def Minimum (P : Nat → Prop) (k : Nat) : Prop := P k ∧ ∀ b, P b → k ≤ b

theorem exact_minima (h : Width.Supported n s) :
    Minimum (Budget fixedOracle (task (n := n) s)) s ∧
    Minimum (Charged fixedOracle (task (n := n) s)) (s*(s+1)) := by
  refine ⟨⟨budget_attained h,fun _ => budget_minimal h⟩,
    budget_to_charged (budget_attained h),?_⟩
  rintro _ ⟨d,cost,agrees⟩
  exact (smallest_charge h d agrees).trans cost

theorem numbers :
    Minimum (Budget fixedOracle (task (n := 128) 16384)) 16384 ∧
    Minimum (Charged fixedOracle (task (n := 128) 16384)) 268451840 :=
  exact_minima (Width.square 128 le_rfl)

/-- Switching to a different optimal circuit cannot reduce the number of wires. -/
theorem all_optima (h : Width.Supported n s) (C : Complexity.Circuit (Fin n) Unit)
    (allowed : C.Over (gatesWith (language fixedOracle) s))
    (size : C.size ≤ s) (same : ∀ x, C.eval x () = task s x) :
    C.size = s ∧ C.wires = s*s ∧
      ∀ j, (C.gate j).arity = s ∧ ∀ y, (C.gate j).fn y = fixedOracle (List.ofFn y) := by
  have := h.1
  have := h.2.1
  exact Maximum.saturation (by omega) (smallest_charge h) C allowed size same

theorem family_roundtrip (f : ∀ n, Wires n → Bool) (n : Nat) :
    Complexity.atLength (Complexity.Lang.ofFamily f) n = f n := by
  funext x
  have same : f (List.ofFn x).length (List.ofFn x).get = f n x := by
    generalize eq : List.ofFn x = xs
    have len : xs.length = n := by rw [← eq, List.length_ofFn]
    subst n
    have he : xs.get = x := by
      funext i
      have val := congrArg (fun ys => ys[i.val]?) eq
      simpa [List.get, i.isLt] using val.symm
    rw [he]
  exact Eq.trans Bool.decide_eq_true same

def PaperSize (A : Oracle) (f : Nat → Nat) : Set Complexity.Lang :=
  {L | ∀ᶠ n in atTop, Charged A (Complexity.atLength L n) (f n)}

theorem paper_in_library (A : Oracle) (f : Nat → Nat) :
    PaperSize A f ⊆ SIZEWith (language A) f := by
  intro L h
  exact Filter.Eventually.mono h (fun _ => charged_to_budget)

def targetLanguage (j : Nat) : Complexity.Lang :=
  Complexity.Lang.ofFamily (fun n => task (3*n^j))

/-- One and the same witness Oracle works for every real exponent greater than one.
The witness language can vary with the exponent. The separation holds at every
sufficiently large length, not just infinitely many. -/
theorem outside_at_all_large_lengths (k : ℝ) (hk : 1 < k) :
    ∃ j : Nat, 1 ≤ j ∧ ∀ᶠ n in atTop,
      let f := Complexity.atLength (targetLanguage j) n
      Budget fixedOracle f (power k n) ∧ ¬Charged fixedOracle f (power k n) := by
  obtain ⟨j,hj,N,window⟩ := Width.real_window k hk
  obtain ⟨M,ok⟩ := Width.eventual j hj
  refine ⟨j,hj,Filter.eventually_atTop.2 ⟨max N M, fun n large => ?_⟩⟩
  obtain ⟨lo,hi⟩ := window n (by omega)
  have h := ok n (by omega)
  have big := h.1
  unfold targetLanguage
  rw [family_roundtrip]
  refine ⟨budget_le (budget_attained h) lo,?_⟩
  rintro ⟨d,cost,agrees⟩
  exact (Nat.not_lt_of_le ((smallest_charge h d agrees).trans (cost.trans hi))) (Width.above n j (by omega))

theorem strict_for_every_exponent (k : ℝ) (hk : 1 < k) :
    PaperSize fixedOracle (power k) ⊂ SIZEWith (language fixedOracle) (power k) := by
  obtain ⟨j,_,h⟩ := outside_at_all_large_lengths k hk
  refine ⟨paper_in_library _ _,fun back => ?_⟩
  have lib : targetLanguage j ∈ SIZEWith (language fixedOracle) (power k) := h.mono fun _ a => a.1
  have paper : ∀ᶠ n in atTop, Charged fixedOracle (Complexity.atLength (targetLanguage j) n) (power k n) :=
    back lib
  exact (h.and paper).exists.elim fun _ a => a.1.2 a.2

#print axioms fixedOracle
#print axioms exact_minima
#print axioms numbers
#print axioms all_optima
#print axioms outside_at_all_large_lengths
#print axioms strict_for_every_exponent

end PaperCircuit

namespace PaperCircuit
open MALowerBound Filter

def PaperPoly (A : Oracle) : Set Complexity.Lang :=
  {L | ∃ c : Nat, L ∈ PaperSize A (fun n => n^c)}

/-- The size measures produce exactly the same polynomial union for every oracle. -/
theorem polynomial_union (A : Oracle) : PaperPoly A = PPolyWith (language A) := by
  ext L
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,paper_in_library A _ h⟩
  · rintro ⟨c,h⟩
    refine ⟨c+c+1,?_⟩
    have h' : ∀ᶠ n in atTop, Budget A (Complexity.atLength L n) (n^c) := h
    refine (h'.and (eventually_ge_atTop 2)).mono ?_
    rintro n ⟨h₁,h₂⟩
    obtain ⟨d,small,ok⟩ := budget_to_charged h₁
    refine ⟨d,small.trans ?_,ok⟩
    change n^c * (n^c+1) ≤ n^(c+c+1)
    rw [Nat.pow_succ,Nat.pow_add,Nat.mul_assoc]
    have pos : 0 < n^c := Nat.pow_pos (by omega)
    have enough := Nat.mul_le_mul_left (n^c) h₂
    exact Nat.mul_le_mul_left _ (by omega)

/-- Replacing the circuit cost convention in both parts of Proposition 11.1.
All verifier, field and space conventions stay fixed. The two statements
are pointwise hypotheses here, so this needs no proof of the original bound. -/
theorem transfer (A : Oracle) (k : ℝ) (𝔽 : BinaryFields)
    (E : LowDegreeExtension 𝔽 (language A))
    (h : (NPWith E.oracle ⊆ SIZEWith (language A) (power k) →
           PSPACEWith (language A) ⊆ PPolyWith (language A) ∧ PSPACEWith (language A) ⊆ MAWith E.oracle) ∧
         ¬MAWith E.oracle ⊆ SIZEWith (language A) (power k)) :
    (NPWith E.oracle ⊆ PaperSize A (power k) →
        PSPACEWith (language A) ⊆ PaperPoly A ∧ PSPACEWith (language A) ⊆ MAWith E.oracle) ∧
      ¬MAWith E.oracle ⊆ PaperSize A (power k) := by
  rw [polynomial_union]
  exact ⟨fun sub => h.1 (Set.Subset.trans sub (paper_in_library A _)),
    fun sub => h.2 (Set.Subset.trans sub (paper_in_library A _))⟩

#print axioms polynomial_union
#print axioms transfer
end PaperCircuit
