import Std

/- Lean 4.34.1. Source extracts from anthropics/crypto-notes, note 172,
   a9d52cd52f439085d5bcb306a8c318cd258878e9 (see LICENSE-MIT).
   Std-only harness. Set membership uses function application, literal
   assignments are pairs, and set builder notation is expanded once.
   The added proofs start after the final source excerpt. -/
noncomputable section
namespace CircuitBounds
local notation "ℕ" => Nat
abbrev Set (A : Type) := A → Prop
instance {A : Type} : Membership A (Set A) := ⟨fun s a => s a⟩
abbrev PartialAssignment (A : Type) := List (A × Bool)
variable {V V' V'' : Type}

-- Upstream Basics/Projections.lean, lines 15–40
/-- A constant, or the literal which says that `v` has the value `b`. -/
inductive Atom (V : Type)
  | const (b : Bool)
  | lit (v : V) (b : Bool)

namespace Atom

def eval (y : V → Bool) : Atom V → Bool
  | const b => b
  | lit v b => y v == b

@[simp] theorem eval_const (y : V → Bool) (b : Bool) : (const b).eval y = b := rfl

@[simp] theorem eval_lit (y : V → Bool) (v : V) (b : Bool) : (lit v b).eval y = (y v == b) := rfl

/-- The atom which says that `a` has the value `c`. -/
def is (a : Atom V) (c : Bool) : Atom V := match a with
  | const b => const (b == c)
  | lit v b => lit v (b == c)

@[simp] theorem eval_is (a : Atom V) (c : Bool) (y : V → Bool) : (a.is c).eval y = (a.eval y == c) := by
  cases a with
  | const b => rfl
  | lit v b => cases b <;> cases c <;> simp [is]

end Atom

-- Upstream Basics/Projections.lean, lines 79–83
/-- A projection from the variables `V'` to the variables `V`. -/
abbrev Projection (V' V : Type) := V' → Atom V

/-- The values that the old variables take when the new ones have the values `y`. -/
def Projection.values (ρ : Projection V' V) (y : V → Bool) : V' → Bool := fun z => (ρ z).eval y

-- Upstream Basics/Projections.lean, lines 90–98
def Atom.project (ρ : Projection V' V) : Atom V' → Atom V
  | .const b => .const b
  | .lit z b => (ρ z).is b

@[simp] theorem Atom.eval_project (ρ : Projection V' V) (a : Atom V') (y : V → Bool) :
    (a.project ρ).eval y = a.eval (ρ.values y) := by
  cases a with
  | const b => rfl
  | lit z b => exact Atom.eval_is _ _ _

-- Upstream Basics/Projections.lean, lines 116–126
/-- First `ρ'`, then `ρ`. -/
def Projection.trans (ρ' : Projection V'' V') (ρ : Projection V' V) : Projection V'' V := fun z => (ρ' z).project ρ

@[simp] theorem Projection.values_trans (ρ' : Projection V'' V') (ρ : Projection V' V) (y : V → Bool) :
    (ρ'.trans ρ).values y = ρ'.values (ρ.values y) :=
  funext fun _ => Atom.eval_project ..

/-! ## Reductions -/

/-- A formula, given as a set of conditions on assignments. -/
abbrev Constraints (V : Type) := Set ((V → Bool) → Prop)

-- Upstream Basics/Projections.lean, lines 131–155
/-- `P` follows from at most one constraint. -/
def Constraints.OneImplies (Ψ : Constraints V) (P : (V → Bool) → Prop) : Prop :=
  (∀ y, P y) ∨ ∃ Γ ∈ Ψ, ∀ y, Γ y → P y

variable {Ψ : Constraints V} {Ψ' : Constraints V'} {Ψ'' : Constraints V''}

theorem Constraints.OneImplies.mono {P Q : (V → Bool) → Prop} (h : Ψ.OneImplies P) (imp : ∀ y, P y → Q y) :
    Ψ.OneImplies Q :=
  Or.imp (fun h y => imp y (h y)) (fun ⟨Γ, mem, h⟩ => ⟨Γ, mem, fun y hy => imp y (h y hy)⟩) h

/-- **Definition 9.3.** The image of each constraint of `Ψ'` follows from a single constraint of `Ψ`. -/
def Projection.Reduces (ρ : Projection V' V) (Ψ' : Constraints V') (Ψ : Constraints V) : Prop :=
  ∀ Γ ∈ Ψ', Ψ.OneImplies fun y => Γ (ρ.values y)

def Constraints.ReducesTo (Ψ' : Constraints V') (Ψ : Constraints V) : Prop := ∃ ρ : Projection V' V, ρ.Reduces Ψ' Ψ

theorem Constraints.OneImplies.project {ρ : Projection V' V} {P : (V' → Bool) → Prop} (h : Ψ'.OneImplies P)
    (reduces : ρ.Reduces Ψ' Ψ) : Ψ.OneImplies fun y => P (ρ.values y) := by
  obtain h | ⟨Γ, mem, h⟩ := h
  · exact .inl fun _ => h _
  · exact (reduces Γ mem).mono fun _ => h _

theorem Projection.Reduces.trans {ρ' : Projection V'' V'} {ρ : Projection V' V} (first : ρ'.Reduces Ψ'' Ψ')
    (second : ρ.Reduces Ψ' Ψ) : (ρ'.trans ρ).Reduces Ψ'' Ψ :=
  fun Γ mem => ((first Γ mem).project second).mono fun _ h => by rwa [Projection.values_trans]

-- Upstream Lifting.lean, lines 28–30
theorem Constraints.ReducesTo.trans {V V' V'' : Type} {Ψ'' : Constraints V''} {Ψ' : Constraints V'} {Ψ : Constraints V} :
    Ψ''.ReducesTo Ψ' → Ψ'.ReducesTo Ψ → Ψ''.ReducesTo Ψ :=
  fun ⟨_, first⟩ ⟨_, second⟩ => ⟨_, first.trans second⟩

-- Upstream Basics/Strategies.lean, lines 13–13
def Extends (y : V → Bool) (π : PartialAssignment V) : Prop := ∀ l ∈ π, y l.1 = l.2

-- Upstream Basics/Strategies.lean, lines 20–29
/-- **Definition 8.1.** The answers that the examiner may hold are those in `H`. -/
structure Constraints.Strategy (Ψ : Constraints V) (t : ℕ) (H : PartialAssignment V → Prop) : Prop where
  empty : H []
  forget : ∀ {π π'}, H π → π' ⊆ π → H π'
  extend : ∀ {π}, H π → π.length < t → ∀ v, ∃ b, H ((v, b) :: π)
  /-- The answers can be reconciled with any one constraint. The paper asks this only when all variables of the constraint
  have been answered. For τ_f(U) the difference is at most 3 in `t`. -/
  safe : ∀ {π P}, H π → Ψ.OneImplies P → ∃ y, Extends y π ∧ P y

def Constraints.Consistent (Ψ : Constraints V) (t : ℕ) : Prop := ∃ H, Ψ.Strategy t H

-- Upstream Definitions.lean, lines 30–32
/-- The type of a gate. A gate of type `not` ignores its second argument. -/
inductive Op | not | and | or
  deriving DecidableEq

-- Upstream Definitions.lean, lines 44–51
abbrev Input (n : ℕ) := Fin n → Bool

/-- The nodes of a circuit with `n` inputs and `s` gates. -/
inductive Node (n s : ℕ)
  | const (b : Bool)
  | input (j : Fin n)
  | gate (g : Fin s)
  deriving DecidableEq

-- Upstream Seeded/Circuits.lean, lines 11–69
variable {n s : ℕ}

/-! ## Circuits -/

def Op.apply : Op → Bool → Bool → Bool
  | .not, a, _ => !a
  | .and, a, b => a && b
  | .or, a, b => a || b

/-- The value of a node on the input `α`, if the gates have the values `val`. -/
def Node.value (α : Input n) (val : Fin s → Bool) : Node n s → Bool
  | .const b => b
  | .input j => α j
  | .gate g => val g

attribute [simp] Op.apply.eq_1 Op.apply.eq_2 Op.apply.eq_3 Node.value.eq_1 Node.value.eq_2 Node.value.eq_3

/-- A circuit with `n` inputs and `s` gates. -/
structure Circuit (n s : ℕ) where
  type : Fin s → Op
  arg : Fin s → Fin 2 → Node n s
  acyclic : ∀ g i a, arg g i = .gate a → a < g

/-- The value claimed for the gate `g` follows from the values claimed for its arguments. -/
def Circuit.CorrectAt (K : Circuit n s) (α : Input n) (val : Fin s → Bool) (g : Fin s) : Prop :=
  val g = (K.type g).apply ((K.arg g 0).value α val) ((K.arg g 1).value α val)

/-! ## Seeded circuits -/

/-- The seed bits are numbered together with the gates. Their type and arguments mean nothing. -/
structure SeededCircuit (n : ℕ) where
  size : ℕ
  circuit : Circuit n size
  IsSeed : Fin size → Prop
  output : Fin size
  output_last : output.val + 1 = size
  output_not_seed : ¬IsSeed output

namespace SeededCircuit
variable (U : SeededCircuit n) (f : Input n → Bool)

theorem size_pos : 0 < U.size := U.output.pos

/-- The variables of τ_f(U). -/
abbrev Var := Input n × Fin U.size

open Classical in
/-- The variable of the node `a` on the input `α`. A seed bit has the same variable on all inputs. -/
def var (α : Input n) (a : Fin U.size) : U.Var := (if U.IsSeed a then fun _ => false else α, a)

/-- The value that the assignment `y` claims for the node `a` on the input `α`. For the output it is `f α`. -/
def value (y : U.Var → Bool) (α : Input n) (a : Fin U.size) : Bool := if a = U.output then f α else y (U.var α a)

/-- The constraint Γ_{α,g}: the gate `g` is evaluated correctly on the input `α`. -/
def constraint (α : Input n) (g : Fin U.size) (y : U.Var → Bool) : Prop :=
  ¬U.IsSeed g → U.circuit.CorrectAt α (U.value f y α) g

/-- **The formula τ_f(U).** -/
def tau : Constraints U.Var := fun Γ => ∃ α g, Γ = U.constraint f α g

end SeededCircuit
end CircuitBounds

/- Independent proofs. -/
namespace Audit
open CircuitBounds
variable {A B X : Type}

def Sat (P : Constraints A) : Prop := ∃ y, ∀ Γ ∈ P, Γ y

/-- A solvable system reduces to *any* system via a constant assignment. -/
theorem const_reduction {P : Constraints A} (ok : Sat P) (Q : Constraints B) :
    P.ReducesTo Q := by
  obtain ⟨y, hy⟩ := ok
  exact ⟨fun a => .const (y a), fun Γ mem => .inl fun _ => hy Γ mem⟩

/-- Any formula reducing to a solvable system also has a solution. -/
theorem sat_back {P : Constraints A} {Q : Constraints B}
    (r : P.ReducesTo Q) (ok : Sat Q) : Sat P := by
  obtain ⟨ρ, hρ⟩ := r
  obtain ⟨y, hy⟩ := ok
  refine ⟨ρ.values y, fun Γ mem => ?_⟩
  rcases hρ Γ mem with good | ⟨Δ, md, imp⟩
  · exact good y
  · exact imp y (hy Δ md)

/-- Any proof-size conclusion follows if a refutation would imply unsatisfiability.
    The proof bound can even be replaced by an arbitrary predicate on lines. -/
theorem any_bound {P : Constraints A} {Q : Constraints B}
    (ok : Sat Q) (r : P.ReducesTo Q) (refutes : X → Prop)
    (sound : ∀ lines, refutes lines → ¬ Sat P) (bound : X → Prop) :
    ∀ lines, refutes lines → bound lines :=
  fun lines ref => False.elim (sound lines ref (sat_back r ok))

theorem weaken {t t' : Nat} {P : Constraints A} (h : t ≤ t') (hc : P.Consistent t') :
    P.Consistent t := by
  obtain ⟨H, s⟩ := hc
  exact ⟨H, s.empty, s.forget, fun hH hlen => s.extend hH (Nat.lt_of_lt_of_le hlen h), s.safe⟩

end Audit

namespace Audit
open CircuitBounds
variable {n : Nat}

/-- The two node counts include the open seed node. -/
def fixed (n : Nat) : SeededCircuit n where
  size := 1
  circuit := ⟨fun _ => .or, fun _ _ => .const true, by intros; contradiction⟩
  IsSeed := fun _ => False
  output := ⟨0, by decide⟩
  output_last := rfl
  output_not_seed := id

def free (n : Nat) : SeededCircuit n where
  size := 2
  circuit := ⟨fun _ => .or, fun g _ => if g.val = 0 then .const true else .gate ⟨0, by decide⟩, by
    intro g i a e
    split at e
    · contradiction
    · cases e
      exact Nat.pos_of_ne_zero (by assumption)⟩
  IsSeed := fun g => g.val = 0
  output := ⟨1, by decide⟩
  output_last := rfl
  output_not_seed := by decide

theorem small_reduces (f : Input n → Bool) :
    ((free n).tau f).ReducesTo ((fixed n).tau f) := by
  refine ⟨fun _ => .const true, ?_⟩
  rintro Γ ⟨α,g,rfl⟩
  refine .inr ⟨_, ⟨α, (fixed n).output, rfl⟩, ?_⟩
  intro y h notSeed
  have e : g = (free n).output := by
    apply Fin.ext
    change g.val = 1
    have lt : g.val < 2 := g.isLt
    change ¬g.val = 0 at notSeed
    omega
  subst g
  exact h (fun e => e)

theorem small_strict (n : Nat) :
    ¬ Sat ((fixed n).tau (fun _ => false)) ∧ Sat ((free n).tau (fun _ => false)) := by
  constructor
  · rintro ⟨y, hy⟩
    have e : false = true :=
      hy _ ⟨fun _ => false, (fixed n).output, rfl⟩ (fun h => h)
    contradiction
  · refine ⟨fun _ => false, ?_⟩
    rintro Γ ⟨α, g, rfl⟩ notSeed
    have e : g = (free n).output := by
      apply Fin.ext
      change g.val = 1
      have lt : g.val < 2 := g.isLt
      change ¬g.val = 0 at notSeed
      omega
    subst g
    rfl

/-- This is the non-numerical part of lifting, parameterized by the predicate
    on formulas (the paper uses a size bound on Frege refutations). -/
def Contract {I A B : Type} (U : I → Constraints A) (W : I → Constraints B)
    (t : Nat) (claim : (X : Type) → Constraints X → Prop) : Prop :=
  (∀ f, (W f).ReducesTo (U f)) ∧
  ∀ f, (U f).Consistent t → ∀ (X : Type) (P : Constraints X), P.ReducesTo (W f) → claim X P

theorem inherits {I A B Z : Type} {U : I → Constraints A} {W : I → Constraints B}
    {V : I → Constraints Z} {t : Nat} {claim : (X : Type) → Constraints X → Prop}
    (base : Contract U W t claim) (r : ∀ f, (V f).ReducesTo (W f)) :
    Contract U V t claim := by
  exact ⟨fun f => (r f).trans (base.1 f),
    fun f c X P hyp => base.2 f c X P (hyp.trans (r f))⟩

theorem universal {I A B : Type} (U : I → Constraints A) (V : I → Constraints B)
    (t : Nat) (claim : (X : Type) → Constraints X → Prop)
    (sounds : ∀ X P, Sat P → claim X P) (all : ∀ f, Sat (V f)) :
    Contract U V t claim :=
  ⟨fun f => const_reduction (all f) (U f), fun f _ X P r => sounds X P (sat_back r (all f))⟩

/- Named-wire representation of the disjoint union of W and T and a selector.
   Former output values, forced in the individual tau systems, become internal
   variables indexed by the input row. Unused components of W.Var and T.Var
   can be dropped. The selector is one global seed, hence has no gate equation. -/
namespace Join
variable (W T : SeededCircuit n)
inductive Wire where
  | old : W.Var → Wire
  | extra : T.Var → Wire
  | ow : Input n → Wire
  | ot : Input n → Wire
  | select
  | neg : Input n → Wire
  | left : Input n → Wire
  | right : Input n → Wire
inductive Gate where
  | old : Input n → Fin W.size → Gate
  | extra : Input n → Fin T.size → Gate
  | neg : Input n → Gate
  | left : Input n → Gate
  | right : Input n → Gate
  | out : Input n → Gate

def check (f : Input n → Bool) (g : Gate W T) (y : Wire W T → Bool) : Prop :=
  match g with
  | .old a j => W.constraint (fun x => y (.ow x)) a j (fun z => y (.old z))
  | .extra a j => T.constraint (fun x => y (.ot x)) a j (fun z => y (.extra z))
  | .neg a => y (.neg a) = (!y .select)
  | .left a => y (.left a) = (y (.ow a) && y (.neg a))
  | .right a => y (.right a) = (y (.ot a) && y .select)
  | .out a => f a = (y (.left a) || y (.right a))

def joined (f : Input n → Bool) : Constraints (Wire W T) :=
  fun Γ => ∃ g, Γ = check W T f g

def turnOff (f t : Input n → Bool) (z : T.Var → Bool) : Projection (Wire W T) W.Var
  | .old v => .lit v true
  | .extra v => .const (z v)
  | .ow a | .left a => .const (f a)
  | .ot a => .const (t a)
  | .select | .right _ => .const false
  | .neg _ => .const true

theorem off (f t : Input n → Bool) (ok : Sat (T.tau t)) :
    (joined W T f).ReducesTo (W.tau f) := by
  obtain ⟨z, hz⟩ := ok
  refine ⟨turnOff W T f t z, ?_⟩
  rintro Γ ⟨g, rfl⟩
  cases g with
  | old a j =>
    refine .inr ⟨_, ⟨a,j,rfl⟩, fun y h => ?_⟩
    simpa [check, Projection.values, turnOff] using h
  | extra a j => exact .inl fun _ => hz _ ⟨a,j,rfl⟩
  | neg a => exact .inl fun _ => rfl
  | left a => exact .inl fun _ => by simp [check, Projection.values, turnOff]
  | right a => exact .inl fun _ => by simp [check, Projection.values, turnOff]
  | out a => exact .inl fun _ => by simp [check, Projection.values, turnOff]

def turnOn (w f : Input n → Bool) (y : W.Var → Bool) (z : T.Var → Bool) : Wire W T → Bool
  | .old v => y v
  | .extra v => z v
  | .ow a => w a
  | .ot a | .right a => f a
  | .select => true
  | .neg _ | .left _ => false

theorem on (w f : Input n → Bool) (hw : Sat (W.tau w)) (ht : Sat (T.tau f)) :
    Sat (joined W T f) := by
  obtain ⟨y, hy⟩ := hw
  obtain ⟨z, hz⟩ := ht
  refine ⟨turnOn W T w f y z, ?_⟩
  rintro Γ ⟨g,rfl⟩
  cases g with
  | old a j => exact hy _ ⟨a,j,rfl⟩
  | extra a j => exact hz _ ⟨a,j,rfl⟩
  | neg a => rfl
  | left a => simp [check, turnOn]
  | right a => simp [check, turnOn]
  | out a => simp [check, turnOn]

theorem preserves (U : SeededCircuit n) (t : Nat) (claim : (X : Type) → Constraints X → Prop)
    (base : Contract U.tau W.tau t claim) (g : Input n → Bool) (ok : Sat (T.tau g)) :
    Contract U.tau (joined W T) t claim :=
  inherits base (fun f => off W T f g ok)
end Join

#print axioms small_reduces
#print axioms small_strict
#print axioms any_bound
#print axioms universal
#print axioms Join.preserves
#print axioms Join.on
end Audit

namespace Audit.Table
open CircuitBounds
variable {n : Nat}

def consBit (b : Bool) (tail : Input n) : Input (n+1) := Fin.cases b tail

def rows : (n : Nat) → List (Input n)
  | 0 => [Fin.elim0]
  | n+1 => (rows n).map (consBit false) ++ (rows n).map (consBit true)

theorem length_rows (n : Nat) : (rows n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rows, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

theorem all_rows (x : Input n) : x ∈ rows n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    let tail : Input n := fun i => x i.succ
    have e : consBit (x 0) tail = x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [consBit]
      · simp [consBit, tail]
    rw [rows, List.mem_append]
    cases hx : x 0 with
    | false => exact Or.inl (List.mem_map.mpr ⟨tail, ih tail, hx ▸ e⟩)
    | true => exact Or.inr (List.mem_map.mpr ⟨tail, ih tail, hx ▸ e⟩)

/-- The Boolean expression for the seeded row circuit. Each test uses an
    input or its negation. Per row this takes a seed, at most n negations,
    n binary conjunctions and one disjunction with the accumulator. -/
def lookup (addresses : List (Input n)) (seeds : Input n → Bool) (x : Input n) : Bool :=
  addresses.any fun a => seeds a && (List.finRange n).all (fun i => x i == a i)

theorem programmable (addresses : List (Input n)) (seeds : Input n → Bool) (x : Input n) :
    lookup addresses seeds x = true ↔ x ∈ addresses ∧ seeds x = true := by
  simp only [lookup, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨a, ha, sa, bits⟩
    have e : x = a := funext fun i => bits i (List.mem_finRange i)
    exact e.symm ▸ And.intro ha sa
  · rintro ⟨m, sx⟩
    exact ⟨x, m, sx, fun _ _ => rfl⟩

theorem every_target (f : Input n → Bool) : lookup (rows n) f = f := by
  funext x
  exact Bool.eq_iff_iff.mpr (by rw [programmable, and_iff_right (all_rows x)])

#print axioms length_rows
#print axioms every_target
end Audit.Table

namespace Audit.Table
open CircuitBounds
private theorem mapped {n : Nat} {xs : List (Input n)} (b : Bool) (h : xs.Nodup) :
    (xs.map (consBit b)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ h
  intro a a' ne same
  apply ne
  funext i
  simpa [consBit] using congrFun same i.succ

theorem distinct (n : Nat) : (rows n).Nodup := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows, List.nodup_append]
    refine ⟨mapped false ih, mapped true ih, ?_⟩
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    intro e
    have : false = true := by simpa [consBit] using congrFun e 0
    contradiction

/-- A table with at most m occupied addresses cannot mark all inputs. -/
theorem cannot_mark_all {m n : Nat} (hm : m < 2^n) (slots : Fin m → Option (Input n)) :
    ¬ ∀ a, ∃ j, slots j = some a := by
  intro covers
  have sub : rows n ⊆ (List.finRange m).filterMap slots := by
    intro a _
    obtain ⟨j,h⟩ := covers a
    exact List.mem_filterMap.mpr ⟨j, List.mem_finRange j, h⟩
  have small := Nat.le_trans ((distinct n).length_le_of_subset sub)
    (List.length_filterMap_le slots (List.finRange m))
  rw [length_rows, List.length_finRange] at small
  exact Nat.not_le_of_gt hm small

#print axioms cannot_mark_all
end Audit.Table

namespace Audit.Override
open CircuitBounds
variable {n : Nat} (W : SeededCircuit n)

/-- Add one free global bit and OR it with the old output. The old output is
    now an ordinary internal gate and its claimed value can depend on the row. -/
inductive Wire where
  | old : W.Var → Wire
  | result : Input n → Wire
  | bit

def extended (f : Input n → Bool) : Constraints (Wire W) :=
  fun Γ => (∃ a j, Γ = fun y => W.constraint (fun x => y (.result x)) a j (fun z => y (.old z))) ∨
           (∃ a, Γ = fun y => f a = (y (.result a) || y .bit))

def disable (f : Input n → Bool) : Projection (Wire W) W.Var
  | .old v => .lit v true
  | .result a => .const (f a)
  | .bit => .const false

theorem off (f : Input n → Bool) : (extended W f).ReducesTo (W.tau f) := by
  refine ⟨disable W f, ?_⟩
  rintro Γ (⟨a,j,rfl⟩ | ⟨a,rfl⟩)
  · refine .inr ⟨_, ⟨a,j,rfl⟩, fun y h => ?_⟩
    simpa [Projection.values, disable] using h
  · exact .inl fun _ => by simp [Projection.values, disable]

theorem on (w : Input n → Bool) (hw : Sat (W.tau w)) :
    Sat (extended W (fun _ => true)) := by
  obtain ⟨y,hy⟩ := hw
  let assign : Wire W → Bool
    | .old v => y v
    | .result a => w a
    | .bit => true
  refine ⟨assign, ?_⟩
  rintro Γ (⟨a,j,rfl⟩ | ⟨a,rfl⟩)
  · exact hy _ ⟨a,j,rfl⟩
  · simp [assign]

theorem separation (U : SeededCircuit n) (t : Nat) (claim : (X : Type) → Constraints X → Prop)
    (base : Contract U.tau W.tau t claim) (w : Input n → Bool) (hw : Sat (W.tau w))
    (no : ¬ Sat (U.tau (fun _ => true))) :
    Contract U.tau (extended W) t claim ∧
      Sat (extended W (fun _ => true)) ∧ ¬ Sat (U.tau (fun _ => true)) :=
  ⟨inherits base (off W), on W w hw, no⟩

#print axioms separation
end Audit.Override

namespace Audit.Slots
open CircuitBounds
variable {A R : Type} {t : Nat}

abbrev Store (t : Nat) (R : Type) := Fin (2*t+1) → Option R
def Marked (s : Store t R) (a : R) := ∃ j, s j = some a
def Unique (s : Store t R) := ∀ i j a, s i = some a → s j = some a → i = j

/-- Properties of the ordinary evaluation of the slot circuit for the all-ones
    target. A wire is local to one slot and the match flags on its own input.
    Every gate equation on a row holds when that row has a match. -/
structure LocalData (P : Constraints A) (t : Nat) (R : Type) where
  addr : A → R
  slot : A → Fin (2*t+1)
  read : Store t R → A → Bool
  locality : ∀ s s' v, s' (slot v) = s (slot v) →
    (∀ j, s' j = some (addr v) ↔ s j = some (addr v)) → read s' v = read s v
  correct : ∀ Γ ∈ P, ∃ a, ∀ s, Marked s a → Γ (read s)

variable {P : Constraints A} (L : LocalData P t R)
def Explains (s : Store t R) (π : PartialAssignment A) : Prop :=
  Unique s ∧ ∀ l ∈ π, Marked s (L.addr l.1) ∧ L.read s l.1 = l.2

theorem extend {s : Store t R} {π : PartialAssignment A} (h : Explains L s π)
    (hlen : π.length ≤ t) (a : R) :
    ∃ s', Explains L s' π ∧ Marked s' a := by
  classical
  by_cases seen : Marked s a
  · exact ⟨s, h, seen⟩
  let use : A → Fin (2*t+1) := fun v =>
    if e : Marked s (L.addr v) then Classical.choose e else L.slot v
  let reserved := π.map (fun l => L.slot l.1) ++ π.map (fun l => use l.1)
  have fresh : ∃ i : Fin (2*t+1), i ∉ reserved := by
    apply Classical.byContradiction
    intro missing
    have all : List.finRange (2*t+1) ⊆ reserved := by
      intro j _
      exact Classical.byContradiction fun absent => missing ⟨j,absent⟩
    have := (List.nodup_finRange (2*t+1)).length_le_of_subset all
    simp only [List.length_finRange, reserved, List.length_append, List.length_map] at this
    omega
  obtain ⟨i,hi⟩ := fresh
  let s' : Store t R := fun j => if j = i then some a else s j
  have unique : Unique s' := by
    intro j k b hj hk
    by_cases ji : j = i
    · subst j
      by_cases ki : k = i
      · exact ki.symm
      simp only [s', ite_eq_left rfl, Option.some.injEq] at hj
      subst b
      exact False.elim (seen ⟨k, by simpa [s', ki] using hk⟩)
    · by_cases ki : k = i
      · subst k
        simp only [s', ite_eq_left rfl, Option.some.injEq] at hk
        subst b
        exact False.elim (seen ⟨j, by simpa [s', ji] using hj⟩)
      · exact h.1 j k b (by simpa [s', ji] using hj) (by simpa [s', ki] using hk)
  refine ⟨s', ⟨unique, ?_⟩, ⟨i, by simp [s']⟩⟩
  intro l hl
  obtain ⟨marked, val⟩ := h.2 l hl
  have own : L.slot l.1 ≠ i := fun e =>
    hi (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨l, hl, e⟩)))
  have keep : use l.1 ≠ i := fun e =>
    hi (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨l, hl, e⟩)))
  have atUse : s (use l.1) = some (L.addr l.1) := by
    simp only [use, dite_eq_left marked]
    exact Classical.choose_spec marked
  have same (j) : s' j = some (L.addr l.1) ↔ s j = some (L.addr l.1) := by
    by_cases ji : j = i
    · subst j
      have other : a ≠ L.addr l.1 := fun e => seen (e.symm ▸ marked)
      have absent : s i ≠ some (L.addr l.1) := fun e => keep (h.1 _ _ _ atUse e)
      simp [s', other, absent]
    · simp [s', ji]
  exact ⟨⟨use l.1, (same _).mpr atUse⟩,
    (L.locality s s' l.1 (by simp [s', own]) same).trans val⟩

theorem local_consistency (L : LocalData P t R) : P.Consistent t := by
  let H : PartialAssignment A → Prop := fun π =>
    ∃ record : PartialAssignment A, record.length ≤ t ∧ π ⊆ record ∧ ∃ s, Explains L s record
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · refine ⟨[], by simp, List.Subset.refl _, fun _ => none, ?_, by simp⟩
    intro i j a e
    contradiction
  · rintro π π' ⟨record, hlen, sub, ok⟩ fewer
    exact ⟨record, hlen, fun _ h => sub (fewer h), ok⟩
  · rintro π ⟨record, _, sub, s, hs⟩ few v
    have hπ : Explains L s π := ⟨hs.1, fun l hl => hs.2 l (sub hl)⟩
    obtain ⟨s', h', marked⟩ := extend L hπ (Nat.le_of_lt few) (L.addr v)
    refine ⟨L.read s' v, (v,L.read s' v)::π, few, List.Subset.refl _, s', h'.1, ?_⟩
    exact List.forall_mem_cons.mpr ⟨⟨marked,rfl⟩, h'.2⟩
  · rintro π Q ⟨record, hlen, sub, s, hs⟩ (always | ⟨Γ, mem, imp⟩)
    · exact ⟨L.read s, fun l hl => (hs.2 l (sub hl)).2, always _⟩
    · obtain ⟨a, good⟩ := L.correct Γ mem
      obtain ⟨s',h',marked⟩ := extend L hs hlen a
      exact ⟨L.read s', fun l hl => (h'.2 l (sub hl)).2, imp _ (good s' marked)⟩

#print axioms local_consistency
end Audit.Slots
