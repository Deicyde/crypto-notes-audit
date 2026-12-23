import FiniteChoice

namespace ProbeBound

abbrev Site (R t : Nat) := Fin R × Fin t
abbrev Table (R t : Nat) := Site R t → Bool
end ProbeBound

/-!
# Simultaneous finite counting for all descriptions

Tag each successful full oracle prefix by one description witnessing success.
Insert U extra bits in its selected table cells using ProbeBound.success_bound.
The other bits are unchanged, so the procedure can be reconstructed from
the tag and the modified prefix. This works for arbitrary cross-row probes.
-/

namespace FiniteUnion
open ProbeBound FiniteCounts

abbrev Bits (h : Nat) := Fin h → Bool

variable {h R t : Nat}

/-- Total lookup, with a default for prefixes shorter than h. -/
def read (p : List Bool) (i : Fin h) : Bool := p[i.val]?.getD false

def grid (slot : Site R t → Fin h) (x : Bits h) : Table R t :=
  fun z => x (slot z)

/-- Erase all the chosen cells before fixing the rest of the oracle. -/
noncomputable def mask (slot : Site R t → Fin h) (x : Bits h) : Bits h := by
  classical
  exact fun i => if ∃ z, slot z = i then false else x i

theorem mask_away (slot : Site R t → Fin h) (x : Bits h) (i : Fin h)
    (off : ∀ z, slot z ≠ i) : mask slot x i = x i := by
  have no : ¬∃ z, slot z = i := fun ⟨z,e⟩ => off z e
  simp [mask, no]

theorem mask_at (slot : Site R t → Fin h) (x : Bits h) (z : Site R t) :
    mask slot x (slot z) = false := by
  have yes : ∃ y, slot y = slot z := ⟨z,rfl⟩
  simp [mask, yes]

end FiniteUnion

namespace FiniteUnion
open ProbeBound FiniteCounts

variable {h R t U n c : Nat} {D : Type}

theorem read_list (p : List Bool) (len : p.length = h) :
    List.ofFn (read (h := h) p) = p := by
  subst h
  have eq : read (h := p.length) p = (fun i : Fin p.length => p[i.val]) := by
    funext i
    simp [read]
  rw [eq, List.ofFn_getElem]

theorem list_read (x : Bits h) : read (List.ofFn x) = x := by
  funext i
  unfold read
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  rfl

theorem read_inj {p q : List Bool} (hp : p.length = h) (hq : q.length = h)
    (eq : read (h := h) p = read q) : p = q := by
  exact (read_list p hp).symm.trans ((congrArg List.ofFn eq).trans (read_list q hq))

/-- Overwrite just the chosen cells. Only the injection proof needs this map. -/
noncomputable def write (slot : Site R t → Fin h) (x : Bits h) (a : Table R t) : Bits h := by
  classical
  exact fun i => if e : ∃ z, slot z = i then a (Classical.choose e) else x i

theorem grid_write (slot : Site R t → Fin h) (inj : Function.Injective slot)
    (x : Bits h) (a : Table R t) : grid slot (write slot x a) = a := by
  funext z
  have e : ∃ y, slot y = slot z := ⟨z,rfl⟩
  rw [grid, write, dite_eq_left e]
  exact congrArg a (inj (Classical.choose_spec e))

theorem mask_write (slot : Site R t → Fin h) (x : Bits h) (a : Table R t) :
    mask slot (write slot x a) = mask slot x := by
  funext i
  by_cases hit : ∃ z, slot z = i
  · obtain ⟨z,rfl⟩ := hit
    rw [mask_at, mask_at]
  · simp [mask, write, hit]

theorem restore (slot : Site R t → Fin h) {x y : Bits h}
    (outside : mask slot x = mask slot y) (inside : grid slot x = grid slot y) :
    x = y := by
  funext i
  by_cases hit : ∃ z, slot z = i
  · obtain ⟨z,rfl⟩ := hit
    exact congrFun inside z
  · have none : ∀ z, slot z ≠ i := fun z eq => hit ⟨z,eq⟩
    rw [← mask_away slot x i none, ← mask_away slot y i none, outside]

end FiniteUnion

namespace PaperCircuit

open ProbeBound
variable {m n R t s : Nat}

abbrev Oracle := List Bool → Bool
abbrev Wires (m : Nat) := Fin m → Bool

/-- The new wire is number zero. Every previous wire moves one place up. -/
def push (value : Bool) (x : Wires m) : Wires (m+1) :=
  Fin.cases (motive := fun _ => Bool) value x

def input (x : Wires n) : Wires (n+2) := push false (push true x)

inductive Gate (m : Nat) where
  | binary (op : Bool → Bool → Bool) (left right : Fin m)
  | query (args : List (Fin m))

/-- The m available sources are all earlier gates, constants and inputs. -/
inductive Circuit : Nat → Type where
  | out {m : Nat} (wire : Fin m) : Circuit m
  | step {m : Nat} (gate : Gate m) (rest : Circuit (m+1)) : Circuit m

def Gate.cost : Gate m → Nat
  | .binary .. => 1
  | .query args => args.length + 1

def Circuit.cost : {m : Nat} → Circuit m → Nat
  | _, .out _ => 0
  | _, .step g rest => g.cost + rest.cost

abbrev Small (n T : Nat) := {c : Circuit (n+2) // c.cost ≤ T}

def Gate.eval (g : Gate m) (A : Oracle) (x : Wires m) : Bool :=
  match g with
  | .binary op i j => op (x i) (x j)
  | .query args => A (args.map x)

def Circuit.eval : {m : Nat} → Circuit m → Oracle → Wires m → Bool
  | _, .out i, _, x => x i
  | _, .step g rest, A, x => rest.eval A (push (g.eval A x) x)

def Circuit.outputs (c : Circuit (n+2)) (rows : Fin R → Wires n) (A : Oracle) : Fin R → Bool :=
  fun i => c.eval A (input (rows i))

end PaperCircuit

/-!
# Testing all bounded circuits on a finite initial segment

Bits of one infinite sequence give the answers to the empty word, then
the words of length one, then two, and so on. Within each length they
are in lexicographic order with false before true. A depth long enough
for both the target addresses and the charged circuit is sufficient.
-/

namespace PaperCircuit

open ProbeBound FiniteCounts FiniteUnion
variable {n R t s T m h : Nat}

def reverseRank : List Bool → Nat
  | [] => 0
  | x :: xs => 2 * reverseRank xs + 1 + x.toNat

def shortlex (q : List Bool) := reverseRank q.reverse

theorem reverseRank_injective : Function.Injective reverseRank := by
  intro x y
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact fun _ => rfl
    | cons b ys => simp only [reverseRank]; omega
  | cons b xs ih =>
    cases y with
    | nil => simp only [reverseRank]; omega
    | cons c ys =>
      intro eq
      rw [reverseRank, reverseRank] at eq
      have e : b = c := by cases b <;> cases c <;> simp [Bool.toNat] at eq ⊢ <;> omega
      subst c
      exact congrArg (List.cons b) (ih (by omega))

theorem shortlex_injective : Function.Injective shortlex :=
  fun _ _ eq => List.reverse_inj.mp (reverseRank_injective eq)

theorem reverseRank_range (q : List Bool) :
    2^q.length ≤ reverseRank q + 1 ∧ reverseRank q + 1 < 2^(q.length+1) := by
  induction q with
  | nil => decide
  | cons b xs ih =>
    have s : 2^(xs.length+1) = 2^xs.length*2 := Nat.pow_succ _ _
    rw [List.length_cons, reverseRank, Nat.pow_succ 2 (xs.length+1)]
    cases b <;> simp [Bool.toNat] <;> omega

theorem shortlex_lt (q : List Bool) (bound : q.length ≤ m) :
    shortlex q < 2^(m+1)-1 := by
  have h := (reverseRank_range q.reverse).2
  rw [List.length_reverse] at h
  have k := Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ bound))
  unfold shortlex
  omega

def byRank (A : Nat → Bool) : Oracle := fun q => A (shortlex q)

def fromBits (x : Bits h) : Oracle := fun q =>
  if hi : shortlex q < h then x ⟨shortlex q,hi⟩ else false

theorem from_prefix (A : Nat → Bool) (q : List Bool) (hq : shortlex q < h) :
    fromBits (h := h) (read ((List.range h).map A)) q = byRank A q := by
  simp [fromBits, hq, FiniteUnion.read, byRank]

/-- A charged circuit cannot inspect any longer string than its total cost. -/
theorem Circuit.locality (c : Circuit m) (A B : Oracle) (x : Wires m)
    (agree : ∀ q : List Bool, q.length ≤ c.cost → A q = B q) : c.eval A x = c.eval B x := by
  induction c with
  | out => rfl
  | step g rest ih =>
    rw [cost] at agree
    have same : g.eval A x = g.eval B x := by
      cases g with
      | binary => rfl
      | query args =>
        exact agree (args.map x) (by simp only [List.length_map, Gate.cost]; omega)
    rw [eval, eval, same]
    exact ih _ (fun q hq => agree q (by omega))

def depth (s T : Nat) := 2^(max s T + 1) - 1
#print axioms shortlex_injective
#print axioms Circuit.locality
end PaperCircuit

/-!
# A finite list and explicit descriptions for all circuits under budget

Each natural reference uses unary notation. A single bit at each branch
distinguishes output from step, query from binary and nil from cons.
A description has a unique parse even with an arbitrary suffix.
-/

namespace PaperCircuit
namespace Syntax
variable {m n u T : Nat}

def ops : List (Bool → Bool → Bool) :=
  let bs := [false,true]
  bs.flatMap fun a => bs.flatMap fun b => bs.flatMap fun c => bs.map fun d =>
    fun x y => if x then (if y then d else c) else (if y then b else a)

theorem op_mem (op : Bool → Bool → Bool) : op ∈ ops := by
  have inB (z : Bool) : z ∈ [false,true] := by cases z <;> simp
  refine List.mem_flatMap.mpr ⟨_,inB (op false false),List.mem_flatMap.mpr
    ⟨_,inB (op false true),List.mem_flatMap.mpr ⟨_,inB (op true false),
      List.mem_map.mpr ⟨_,inB (op true true),?_⟩⟩⟩⟩
  funext x y
  cases x <;> cases y <;> rfl

def tuples (m : Nat) : Nat → List (List (Fin m))
  | 0 => [[]]
  | k+1 => [] :: (List.finRange m).flatMap fun i => (tuples m k).map (i :: ·)

theorem tuple_mem (xs : List (Fin m)) (h : xs.length ≤ T) : xs ∈ tuples m T := by
  induction T generalizing xs with
  | zero => simp only [tuples, List.mem_singleton]; exact List.length_eq_zero_iff.mp (by omega)
  | succ k ih =>
    rw [tuples]
    cases xs with
    | nil => exact List.mem_cons_self
    | cons i l =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
        List.mem_map.mpr ⟨l,ih l (Nat.le_of_succ_le_succ h),rfl⟩⟩)

def gates (m T : Nat) : List (Gate m) :=
  (ops.flatMap fun f => (List.finRange m).flatMap fun a =>
    (List.finRange m).map (Gate.binary f a)) ++ (tuples m T).map Gate.query

theorem gate_mem (g : Gate m) (h : g.cost ≤ T) : g ∈ gates m T := by
  apply List.mem_append.mpr
  cases g with
  | binary op a b =>
    exact .inl (List.mem_flatMap.mpr ⟨_,op_mem op,List.mem_flatMap.mpr
      ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩⟩⟩)
  | query l =>
    exact .inr (List.mem_map.mpr ⟨l,tuple_mem _ (Nat.le_trans (Nat.le_succ _) h),rfl⟩)

def all : (T m : Nat) → List (Circuit m)
  | 0, m => (List.finRange m).map Circuit.out
  | k+1, m => (List.finRange m).map Circuit.out ++
    (gates m (k+1)).flatMap fun g => (all k (m+1)).map (Circuit.step g)

theorem listed (d : Circuit m) (h : d.cost ≤ T) : d ∈ all T m := by
  induction T generalizing m with
  | zero =>
    cases d with
    | out i => exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    | step g d => cases g <;> simp [Circuit.cost,Gate.cost] at h
  | succ k ih =>
    apply List.mem_append.mpr
    cases d with
    | out i => exact .inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    | step g d =>
      have hpos : 1 ≤ g.cost := by cases g <;> simp [Gate.cost]
      rw [Circuit.cost] at h
      exact .inr (List.mem_flatMap.mpr ⟨g,gate_mem _ (by omega),
        List.mem_map.mpr ⟨d,ih d (by omega),rfl⟩⟩)

abbrev Bits := List Bool

def index (k : Nat) := List.replicate k true ++ [false]

theorem index_sep {i j : Nat} {p q : Bits} (eq : index i ++ p = index j ++ q) :
    i = j ∧ p = q := by
  induction i generalizing j with
  | zero => cases j <;> simp [index,List.replicate_succ] at eq ⊢; assumption
  | succ i ih =>
    cases j with
    | zero => simp [index,List.replicate_succ] at eq
    | succ j =>
      have e : index i ++ p = index j ++ q := List.cons.inj eq |>.2
      exact ⟨congrArg Nat.succ (ih e).1, (ih e).2⟩

def args : List (Fin m) → Bits
  | [] => [false]
  | i :: l => true :: (index i.val ++ args l)

theorem args_sep {a b : List (Fin m)} {p q : Bits} (eq : args a ++ p = args b ++ q) :
    a = b ∧ p = q := by
  induction a generalizing b with
  | nil => cases b <;> simp [args] at eq ⊢; assumption
  | cons i a ih =>
    cases b with
    | nil => simp [args] at eq
    | cons j b =>
      simp only [args, List.cons_append,List.append_assoc,List.cons.injEq,true_and] at eq
      obtain ⟨e, h⟩ := index_sep eq
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨by rw [Fin.ext e],rfl⟩

def gate : Gate m → Bits
  | .query a => true :: args a
  | .binary f i j => false :: f false false :: f false true :: f true false :: f true true ::
      (index i.val ++ index j.val)

theorem gate_sep {a b : Gate m} {p q : Bits} (eq : gate a ++ p = gate b ++ q) :
    a = b ∧ p = q := by
  cases a <;> cases b <;> simp only [gate,List.cons_append,List.cons.injEq,Bool.false_eq_true,
    Bool.true_eq_false,false_and,true_and,List.append_assoc] at eq
  · obtain ⟨w,x,y,z,h⟩ := eq
    obtain ⟨i, rest⟩ := index_sep h
    obtain ⟨j, last⟩ := index_sep rest
    refine ⟨?_,last⟩
    rw [Fin.ext i,Fin.ext j]
    congr 1
    funext s t
    cases s <;> cases t <;> assumption
  · obtain ⟨rfl,rfl⟩ := args_sep eq
    exact ⟨rfl,rfl⟩

def desc : {m : Nat} → Circuit m → Bits
  | _, .out i => false :: index i.val
  | _, .step g d => true :: (gate g ++ desc d)

theorem desc_sep {a b : Circuit m} {p q : Bits} (eq : desc a ++ p = desc b ++ q) : a = b := by
  induction a generalizing p q with
  | out i =>
    cases b with
    | out j => exact congrArg Circuit.out (Fin.ext (index_sep (List.cons.inj eq).2).1)
    | step => simp [desc] at eq
  | step g d ih =>
    cases b with
    | out => simp [desc] at eq
    | step g' d' =>
      simp only [desc,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at eq
      obtain ⟨rfl,h⟩ := gate_sep eq
      rw [ih h]

theorem args_size (a : List (Fin m)) : (args a).length ≤ (m+1)*a.length + 1 := by
  induction a with
  | nil => simp [args]
  | cons i l ih =>
    have := i.isLt
    simp only [args, index, List.length_cons, List.length_append, List.length_replicate,
      List.length_nil, Nat.mul_succ]
    omega

theorem gate_size (g : Gate m) : (gate g).length + 1 ≤ (2*m+7)*g.cost := by
  cases g with
  | binary f i j =>
    have := i.isLt
    have := j.isLt
    simp only [gate, Gate.cost, index, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil, Nat.mul_one]
    omega
  | query a =>
    have := args_size a
    have := Nat.mul_le_mul_right a.length (show m+1 ≤ 2*m+7 by omega)
    simp only [gate, Gate.cost, List.length_cons, Nat.mul_succ]
    omega

theorem desc_size (d : Circuit m) (bound : m+d.cost ≤ u) :
    (desc d).length ≤ (2*u+7)*(d.cost+1) := by
  induction d with
  | out i =>
    simp only [Circuit.cost] at bound
    have := i.isLt
    simp only [desc, Circuit.cost, index, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil]
    omega
  | @step m g d ih =>
    rw [Circuit.cost] at bound
    have hp : 1 ≤ g.cost := by cases g <;> simp [Gate.cost]
    have hd := ih (by omega)
    have hg := Nat.le_trans (gate_size g)
      (Nat.mul_le_mul_right _ (show 2*m+7 ≤ 2*u+7 by omega))
    rw [desc, List.length_cons, List.length_append, Circuit.cost, Nat.add_assoc g.cost, Nat.mul_add]
    omega

theorem room (h : 8 ≤ T) : (4*T+7)*(T+1) ≤ 3*T^3 := by
  have first := Nat.mul_le_mul (by omega : 4*T+7 ≤ 5*T) (by omega : T+1 ≤ 2*T)
  apply Nat.le_trans first
  rw [Nat.mul_mul_mul_comm, ← Nat.pow_two, Nat.pow_succ T 2, Nat.mul_comm (T^2), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end Syntax
open Syntax

def candidates (n T : Nat) : List (Small n T) :=
  (all T (n+2)).filterMap fun d => if h : d.cost ≤ T then some ⟨d,h⟩ else none

theorem complete (n T : Nat) (c : Small n T) : c ∈ candidates n T := by
  refine List.mem_filterMap.mpr ⟨c.val, listed _ c.property, ?_⟩
  rw [dite_eq_left c.property]

theorem encode_small {n T : Nat} (large : 8 ≤ T) (size : n+2 ≤ T) :
    ∃ code : Small n T → List Bool, Function.Injective code ∧ ∀ c, (code c).length = 3*T^3 := by
  let code (d : Small n T) := desc d.val ++ List.replicate (3*T^3-(desc d.val).length) false
  refine ⟨code, fun a b h => Subtype.ext (desc_sep h), ?_⟩
  intro d
  have hc := d.property
  have len := desc_size d.val (show n+2 + d.val.cost ≤ 2*T by omega)
  have h := Nat.le_trans len (Nat.le_trans
    (Nat.mul_le_mul (by omega : 2*(2*T)+7 ≤ 4*T+7) (by omega : d.val.cost+1 ≤ T+1)) (room large))
  unfold code
  rw [List.length_append,List.length_replicate,Nat.add_sub_of_le h]

#print axioms candidates
#print axioms complete
#print axioms encode_small
end PaperCircuit
