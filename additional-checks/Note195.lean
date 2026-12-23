import Std

/- Independent model of note 195, Lueck/Definitions/Graphs.lean:51–74.
   Use lean +leanprover/lean4:v4.34.1 Note195.lean.
   This checks the quantifiers and the masked matrix entries, not the upstream proof. -/

namespace Note195

inductive V where | a | b | c deriving DecidableEq
open V

def adj (x y : V) : Bool :=
  match x,y with
  | a,b | b,a | b,c | c,b => true
  | _,_ => false

def label (k : Nat) (x y : V) : Int :=
  match x,y with
  | a,c | c,a => k
  | _,_ => if adj x y then 1 else 0

def allBounded (f : Nat → V → V → Int) : Prop :=
  ∃ C : Int, ∀ n x y, -C ≤ f n x y ∧ f n x y ≤ C

def edgeBounded (f : Nat → V → V → Int) : Prop :=
  ∃ C : Int, ∀ n x y, adj x y = true → -C ≤ f n x y ∧ f n x y ≤ C

def masked (k : Nat) (x y : V) := if adj x y then label k x y else 0

theorem symmetric (k : Nat) (x y : V) : label k x y = label k y x := by
  cases x <;> cases y <;> rfl

theorem same_edges (k : Nat) (x y : V) (h : adj x y = true) :
    label k x y = label 0 x y := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem same_matrix (k : Nat) (x y : V) : masked k x y = masked 0 x y := by
  cases x <;> cases y <;> rfl

theorem bounded_extension : allBounded (fun _ => label 0) := by
  refine ⟨1, ?_⟩
  intro n x y
  change -1 ≤ label 0 x y ∧ label 0 x y ≤ 1
  cases x <;> cases y <;> decide

theorem true_edge_bound : edgeBounded label := by
  obtain ⟨C, h⟩ := bounded_extension
  refine ⟨C, ?_⟩
  intro n x y hxy
  rw [same_edges n x y hxy]
  exact h 0 x y

theorem unbounded_extension : ¬ allBounded label := by
  rintro ⟨C, h⟩
  have hx := (h (C.toNat + 1) a c).2
  change ((C.toNat + 1 : Nat) : Int) ≤ C at hx
  omega

#print axioms same_edges
#print axioms same_matrix
#print axioms bounded_extension
#print axioms true_edge_bound
#print axioms unbounded_extension
end Note195
