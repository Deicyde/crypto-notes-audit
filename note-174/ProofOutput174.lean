import Std

/-!
Note 174. A bound depending only on the literal count and on the minimum
number of proof lines cannot cover writing the raw parity refutation.
These upstream source blocks depend on Lean core only.
-/
/-!
# Literals, clauses and CNFs

The variables range over any type `V`, and an assignment is a function `V → Bool`.
-/
namespace ProofSystems
variable {V : Type}

/-- The literal `(v, b)` says that the variable `v` has the value `b`. -/
abbrev Literal (V : Type) := V × Bool

/-- A disjunction of literals. Its width is its length. -/
abbrev Clause (V : Type) := List (Literal V)

/-- A conjunction of clauses. -/
abbrev CNF (V : Type) := List (Clause V)

/-- Some literal of the clause is true at `x`. -/
def Clause.Holds (C : Clause V) (x : V → Bool) : Prop := ∃ l ∈ C, x l.1 = l.2

/-- Every clause is true at `x`. -/
def CNF.Holds (Φ : CNF V) (x : V → Bool) : Prop := ∀ C ∈ Φ, C.Holds x

def CNF.Satisfiable (Φ : CNF V) : Prop := ∃ x, Φ.Holds x

/-- `Φ` is a `k`-CNF: no clause has more than `k` literals. -/
def CNF.WidthAtMost (Φ : CNF V) (k : Nat) : Prop := ∀ C ∈ Φ, C.length ≤ k

/-- The number of occurrences of literals, so an empty clause costs nothing. The number of clauses is `Φ.length`. -/
def CNF.size (Φ : CNF V) : Nat := (Φ.map List.length).sum

end ProofSystems

/-!
# Derivations

A proof system is given by a type `Line` and a relation `Infers premises conclusion`. An axiom is inferred from no
premises.
-/
namespace ProofSystems
variable {Line : Type}

/-- A list of lines, newest first, each of which is inferred from earlier ones. A line may serve as a premise any number
of times, so derivations are dag-like. -/
inductive Derivation (Infers : List Line → Line → Prop) : List Line → Prop
  | nil : Derivation Infers []
  | cons {earlier premises line} : Derivation Infers earlier → Infers premises line → premises ⊆ earlier →
      Derivation Infers (line :: earlier)

/-- The premises can be chosen so that every path from lines to their premises has at most `h` edges. -/
def HeightAtMost (Infers : List Line → Line → Prop) (lines : List Line) (h : Nat) : Prop :=
  ∃ level : Line → Nat, ∀ line ∈ lines, level line ≤ h ∧
    ∃ premises, Infers premises line ∧ ∀ p ∈ premises, p ∈ lines ∧ level p < level line

end ProofSystems

/-!
# Resolution over parities

The system Res(⊕) of Itsykson and Sokolov, with the semantic rule. The size of a refutation is `lines.length`.
-/
namespace ProofSystems
variable {V : Type}

/-- The sum modulo 2 of the listed variables at `x`. -/
def parity (x : V → Bool) : List V → Bool
  | [] => false
  | v :: vs => x v ^^ parity x vs

/-- The equation `(vs, b)` says that the variables `vs` add up to `b` modulo 2. -/
abbrev LinearEquation (V : Type) := List V × Bool

/-- A disjunction of linear equations. -/
abbrev LinearClause (V : Type) := List (LinearEquation V)

def LinearClause.Holds (C : LinearClause V) (x : V → Bool) : Prop := ∃ e ∈ C, parity x e.1 = e.2

/-- A literal is an equation in one variable. -/
def Clause.toLinear (C : Clause V) : LinearClause V := C.map fun l => ([l.1], l.2)

def CNF.toLinear (Φ : CNF V) : List (LinearClause V) := Φ.map Clause.toLinear

namespace ParityResolution

/-- A line belongs to `Φ`, or is true wherever two premises are true. The premises may be equal. -/
inductive Infers (Φ : List (LinearClause V)) : List (LinearClause V) → LinearClause V → Prop
  | clause {C} : C ∈ Φ → Infers Φ [] C
  | implied {A B C : LinearClause V} : (∀ x, A.Holds x → B.Holds x → C.Holds x) → Infers Φ [A, B] C

/-- A derivation of the empty clause. For a CNF `Φ`, write `Refutation Φ.toLinear lines`. -/
def Refutation (Φ lines : List (LinearClause V)) : Prop := Derivation (Infers Φ) lines ∧ [] ∈ lines

end ParityResolution
end ProofSystems

/-!
# Turing machines

The deterministic multitape machine of the textbooks. It has a read-only input tape, finitely many work tapes that
are infinite in both directions, and a write-only output. This file uses only core Lean.
-/

namespace Complexity

/-- A movement of a head. -/
inductive Move
  | left | stay | right

/-- The change in the position of the head. -/
def Move.offset : Move → Int
  | .left => -1
  | .stay => 0
  | .right => 1

/-- What a machine does in one step. A cell of a tape holds a bit or is blank (`none`). -/
structure TuringMachine.Action (states tapes : Nat) where
  /-- The next state, or `none` to halt. -/
  next : Option (Fin states)
  /-- The movement of the input head. -/
  inputMove : Move
  /-- What is written under the head of each work tape. -/
  write : Fin tapes → Option Bool
  /-- The movement of each of these heads, after it has written. -/
  move : Fin tapes → Move
  /-- The bit that is appended to the output, if any. -/
  print : Option Bool

/-- A Turing machine. Its action depends on its state and on the cells under its heads. -/
structure TuringMachine where
  (states tapes : Nat)
  start : Fin states
  action : Fin states → Option Bool → (Fin tapes → Option Bool) → TuringMachine.Action states tapes

namespace TuringMachine

/-- A configuration. The state is `none` once the machine has halted. -/
structure Config (M : TuringMachine) where
  state : Option (Fin M.states)
  inputHead : Nat
  tape : Fin M.tapes → Int → Option Bool
  head : Fin M.tapes → Int
  output : List Bool

/-- The input tape holds `x` in the cells `1, …, x.length`, with a blank cell at each end. -/
def inputCell (x : List Bool) : Nat → Option Bool
  | 0 => none
  | i + 1 => x[i]?

/-- One step on the input `x`. The input head cannot move past the two blank cells. -/
def step (M : TuringMachine) (x : List Bool) (c : M.Config) : M.Config :=
  match c.state with
  | none => c
  | some q =>
    let a := M.action q (inputCell x c.inputHead) fun k => c.tape k (c.head k)
    { state := a.next
      inputHead := min (c.inputHead + a.inputMove.offset).toNat (x.length + 1)
      tape := fun k i => if i = c.head k then a.write k else c.tape k i
      head := fun k => c.head k + (a.move k).offset
      output := c.output ++ a.print.toList }

/-- The configuration after `t` steps on the input `x`. The work tapes start blank. -/
def run (M : TuringMachine) (x : List Bool) : Nat → M.Config
  | 0 => { state := some M.start, inputHead := 1, tape := fun _ _ => none, head := fun _ => 0, output := [] }
  | t + 1 => M.step x (M.run x t)

/-- On the input `x`, the machine halts within `t` steps, and its output is `y`. -/
def Outputs (M : TuringMachine) (x y : List Bool) (t : Nat) : Prop :=
  (M.run x t).state = none ∧ (M.run x t).output = y

/-- On the input `x`, no head of a work tape ever moves more than `s` cells from where it started. -/
def UsesSpace (M : TuringMachine) (x : List Bool) (s : Nat) : Prop :=
  ∀ t k, ((M.run x t).head k).natAbs ≤ s

end TuringMachine

end Complexity


namespace ProofOutput174
open ProofSystems ProofSystems.ParityResolution Complexity

/-- Binary trees without labels. -/
inductive Tree : Type
  | nil
  | node (l r : Tree)
deriving DecidableEq

namespace Tree

/-- The bit string that a tree gives when it is read in preorder. -/
def word : Tree → List Bool
  | .nil => [false]
  | .node l r => true :: (l.word ++ r.word)

/-- The tree that carries the members of a list along its right spine. -/
def ofList : List Tree → Tree
  | [] => nil
  | a :: l => node a (ofList l)

/-- The tree that codes a truth value. -/
def ofBool (b : Bool) : Tree := if b then node nil nil else nil

end Tree

abbrev Line := LinearClause Nat
abbrev Rows := List Line

-- Each clause uses the three distinct variables j, j+1, j+2.
def ordinary (j : Nat) (a b c : Bool) : Clause Nat := [(j,a),(j+1,b),(j+2,c)]
def formula (j : Nat) : CNF Nat :=
  [ordinary j false false false, ordinary j true false false,
   ordinary j false true false, ordinary j true true false,
   ordinary j false false true, ordinary j true false true,
   ordinary j false true true, ordinary j true true true]

theorem shape (j : Nat) :
    (formula j).size = 24 ∧ (formula j).length = 8 ∧ (formula j).Nodup ∧
    ∀ C ∈ formula j, C.length = 3 ∧ (C.map Prod.fst).Nodup ∧ ∀ l ∈ C, j ≤ l.1 := by
  simp [formula, ordinary, CNF.size, List.nodup_cons]
  grind (splits := 36)

theorem unsat (j : Nat) : ¬(formula j).Satisfiable := by
  rintro ⟨x,good⟩
  have mem : ordinary j (!x j) (!x (j+1)) (!x (j+2)) ∈ formula j := by
    cases (x j) <;> cases (x (j+1)) <;> cases (x (j+2)) <;> simp [formula]
  have bad := good _ mem
  simp [ordinary, Clause.Holds] at bad

theorem premises {Φ : Rows} (Γ : Rows) (incl : Γ ⊆ Φ) : Derivation (Infers Φ) Γ := by
  induction Γ with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (ih (fun _ h => incl (List.mem_cons_of_mem _ h))) (.clause (incl (.head _))) (by simp)

-- Ordinary resolution is an instance of the paper's semantic rule.
theorem drop_variable {Φ Γ : Rows} (d : Derivation (Infers Φ) Γ) (v : Nat) (C : Line)
    (zero : (([v],false) :: C) ∈ Γ) (one : (([v],true) :: C) ∈ Γ) :
    Derivation (Infers Φ) (C :: Γ) := by
  have inference : Infers Φ [([v],false) :: C, ([v],true) :: C] C := by
    apply Infers.implied
    intro x h0 h1
    cases h : x v
    · obtain ⟨e, he, good⟩ := h1
      rcases List.mem_cons.mp he with rfl | he
      · simp [parity,h] at good
      · exact ⟨_,he,good⟩
    · obtain ⟨e, he, good⟩ := h0
      rcases List.mem_cons.mp he with rfl | he
      · simp [parity,h] at good
      · exact ⟨_,he,good⟩
  exact .cons d inference (by simp [zero,one])

def pairLine (j : Nat) (b c : Bool) : Line := [([j+1],b),([j+2],c)]
def lastLine (j : Nat) (c : Bool) : Line := [([j+2],c)]

theorem fifteen (j : Nat) : ∃ lines, Refutation (formula j).toLinear lines ∧ lines.length = 15 := by
  have d0 := premises (Φ := (formula j).toLinear) (formula j).toLinear (List.Subset.refl _)
  have d1 := drop_variable d0 j (pairLine j false false)
    (by simp [formula, CNF.toLinear, Clause.toLinear, ordinary, pairLine])
    (by simp [formula, CNF.toLinear, Clause.toLinear, ordinary, pairLine])
  have d2 := drop_variable d1 j (pairLine j true false)
    (by simp [formula, CNF.toLinear, Clause.toLinear, ordinary, pairLine])
    (by simp [formula, CNF.toLinear, Clause.toLinear, ordinary, pairLine])
  have d3 := drop_variable d2 j (pairLine j false true)
    (by simp [formula, CNF.toLinear, Clause.toLinear, ordinary, pairLine])
    (by simp [formula, CNF.toLinear, Clause.toLinear, ordinary, pairLine])
  have d4 := drop_variable d3 j (pairLine j true true)
    (by simp [formula, CNF.toLinear, Clause.toLinear, ordinary, pairLine])
    (by simp [formula, CNF.toLinear, Clause.toLinear, ordinary, pairLine])
  have d5 := drop_variable d4 (j+1) (lastLine j false)
    (by simp [pairLine,lastLine]) (by simp [pairLine,lastLine])
  have d6 := drop_variable d5 (j+1) (lastLine j true)
    (by simp [pairLine,lastLine]) (by simp [pairLine,lastLine])
  have d7 := drop_variable d6 (j+2) [] (by simp [lastLine]) (by simp [lastLine])
  exact ⟨_, ⟨d7, by simp⟩, rfl⟩

-- A derivation may skip axioms entirely if they are not needed. But the
-- first line (last in Lean's list) must be some axiom, with its names intact.
theorem uses_axiom {Φ Γ : Rows} (d : Derivation (Infers Φ) Γ) (nonempty : Γ ≠ []) :
    ∃ C ∈ Γ, C ∈ Φ := by
  induction d with
  | nil => exact False.elim (nonempty rfl)
  | @cons earlier ps line d step sub ih =>
    by_cases E : earlier = []
    · subst earlier
      cases step with
      | clause h => exact ⟨_,List.Mem.head _,h⟩
      | implied _ => exact False.elim (List.not_mem_nil (sub (.head _)))
    · obtain ⟨C,hC,mem⟩ := ih E
      exact ⟨C,List.mem_cons_of_mem _ hC,mem⟩

theorem uses_name (j : Nat) {Γ : Rows} (valid : Refutation (formula j).toLinear Γ) :
    ∃ C ∈ Γ, ∃ b : Bool, ([j],b) ∈ C := by
  have nonempty : Γ ≠ [] := by intro h; exact List.not_mem_nil (h ▸ valid.2 : ([] : Line) ∈ ([] : Rows))
  obtain ⟨C,hC,ax⟩ := uses_axiom valid.1 nonempty
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ax
  refine ⟨_,hC,?_⟩
  simp only [formula,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ordinary,Clause.toLinear]

#print axioms shape
#print axioms unsat
#print axioms fifteen
#print axioms uses_name


/-! ## Serializing a proof

Use the source's preorder tree format. These are its list, pair and
Boolean instances specialized to the types of a parity refutation.
-/

def unary (n : Nat) : Tree := .ofList (List.replicate n .nil)
def binary (n : Nat) : Tree :=
  .ofList (((List.range (n.log2+1)).map n.testBit).map Tree.ofBool)

def encodeEq (name : Nat → Tree) (e : LinearEquation Nat) : Tree :=
  .node (.ofList (e.1.map name)) (.ofBool e.2)
def encodeLine (name : Nat → Tree) (C : Line) : Tree := .ofList (C.map (encodeEq name))
def writeProof (name : Nat → Tree) (Γ : Rows) : List Bool := (Tree.ofList (Γ.map (encodeLine name))).word

theorem list_floor (xs : List Tree) : xs.length < (Tree.ofList xs).word.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [Tree.ofList, Tree.word, List.length_cons, List.length_append]
    omega

theorem member_cost {xs : List Tree} {x : Tree} (h : x ∈ xs) :
    x.word.length ≤ (Tree.ofList xs).word.length := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons y ys ih =>
    simp only [Tree.ofList, Tree.word, List.length_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

theorem output_carries_name (name : Nat → Tree) (j : Nat) {Γ : Rows}
    (valid : Refutation (formula j).toLinear Γ) : (name j).word.length ≤ (writeProof name Γ).length := by
  obtain ⟨C,hC,b,hb⟩ := uses_name j valid
  have line := member_cost (List.mem_map_of_mem (f := encodeLine name) hC)
  have eqn := member_cost (List.mem_map_of_mem (f := encodeEq name) hb)
  refine Nat.le_trans ?_ (Nat.le_trans eqn line)
  simp [encodeEq, Tree.ofList, Tree.word]
  omega

theorem unary_large (r : Nat) : r < (unary (2^r)).word.length := by
  have large := list_floor (List.replicate (2^r) Tree.nil)
  rw [List.length_replicate] at large
  exact Nat.lt_trans Nat.lt_two_pow_self large

theorem binary_large (r : Nat) : r < (binary (2^r)).word.length := by
  have large := list_floor (((List.range ((2^r).log2+1)).map (2^r).testBit).map Tree.ofBool)
  rw [List.length_map,List.length_map,List.length_range,Nat.log2_two_pow] at large
  rw [binary, Nat.log2_two_pow]
  exact Nat.lt_trans (Nat.lt_succ_self r) large

-- Every transition of the actual Turing machine appends at most one bit.
theorem output_floor (M : TuringMachine) (input output : List Bool) (t : Nat)
    (halts : M.Outputs input output t) : output.length ≤ t := by
  have bound (n : Nat) : (M.run input n).output.length ≤ n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [TuringMachine.run, TuringMachine.step]
      split
      · exact Nat.le_succ_of_le ih
      · simp only [List.length_append]
        have few (o : Option Bool) : o.toList.length ≤ 1 := by cases o <;> simp
        exact Nat.add_le_add ih (few _)
  rw [← halts.2]
  exact bound t

-- A possibly nonmonotone running time budget is still bounded on the
-- sixteen possible values 0,...,15 for the shortest proof's line count.
theorem finite_budget (f : Nat → Nat) (s : Nat) : ∃ b, ∀ k ≤ s, f k ≤ b := by
  induction s with
  | zero =>
    refine ⟨f 0, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    exact Nat.le_refl _
  | succ s ih =>
    obtain ⟨b, bound⟩ := ih
    refine ⟨b + f (s+1), fun k hk => ?_⟩
    by_cases le : k ≤ s
    · have := bound k le
      omega
    · have : k = s+1 := by omega
      subst k
      omega

-- 'input' can be arbitrary, even the answer supplied in an auxiliary
-- string. The obstruction is entirely on the write-only output tape.
theorem no_raw_bound (M : TuringMachine) (budget : Nat → Nat → Nat) :
    ∃ j : Nat, (formula j).size = 24 ∧
      (∃ lines, Refutation (formula j).toLinear lines ∧ lines.length = 15) ∧
      ∀ input Γ, Refutation (formula j).toLinear Γ → ∀ k ≤ 15,
        ¬M.Outputs input (writeProof unary Γ) (budget (formula j).size k) ∧
        ¬M.Outputs input (writeProof binary Γ) (budget (formula j).size k) := by
  obtain ⟨r,bound⟩ := finite_budget (budget 24) 15
  refine ⟨2^r, (shape _).1, fifteen _, fun input Γ valid k small => ?_⟩
  rw [(shape _).1]
  have impossible (name : Nat → Tree) (large : r < (name (2^r)).word.length) :
      ¬M.Outputs input (writeProof name Γ) (budget 24 k) := by
    intro output
    have lower := output_carries_name name _ valid
    have upper := output_floor _ _ _ _ output
    have := bound k small
    omega
  exact ⟨impossible unary (unary_large _), impossible binary (binary_large _)⟩

#print axioms output_carries_name
#print axioms output_floor
#print axioms no_raw_bound

end ProofOutput174
