import Std

/-!
Note 195, Lueck/Definitions/Graphs.lean, specialized to a fixed graph with
two vertices and one edge. This standalone check uses Std rather than
Mathlib. The integer bound at line 74 is written with Int.natAbs.
-/

namespace Nonedges

structure WeightedGraph where
  weight : Bool → Bool → Int
  weight_symm : ∀ v w, weight v w = weight w v

-- Only the two diagonal entries can vary. The edge always has weight one.
def diagonal (k : Int) : WeightedGraph where
  weight v w := if v = w then k else 1
  weight_symm v w := by cases v <;> cases w <;> rfl

def zeros (_ : Nat) := diagonal 0
def growing (n : Nat) := diagonal n

-- Adjacency is inequality in the simple graph with one edge on two vertices.
def entry (G : WeightedGraph) (v w : Bool) : Int :=
  if v ≠ w then G.weight v w else 0

def boundedWeight (G : Nat → WeightedGraph) : Prop :=
  ∃ C : Int, ∀ n v w, ((G n).weight v w).natAbs ≤ C

def boundedOnEdges (G : Nat → WeightedGraph) : Prop :=
  ∃ C : Int, ∀ n v w, v ≠ w → ((G n).weight v w).natAbs ≤ C

theorem same_entries (n : Nat) (v w : Bool) :
    entry (zeros n) v w = entry (growing n) v w := by
  cases v <;> cases w <;> rfl

theorem same_edge_weights (n : Nat) (v w : Bool) (h : v ≠ w) :
    (zeros n).weight v w = (growing n).weight v w := by
  simp [zeros, growing, diagonal, h]

theorem growing_edges_bounded : boundedOnEdges growing := by
  refine ⟨1, ?_⟩
  intro n v w h
  simp [growing, diagonal, h]

theorem zero_bounded : boundedWeight zeros := by
  refine ⟨1, ?_⟩
  intro n v w
  cases v <;> cases w <;> simp [zeros, diagonal]

theorem growing_unbounded : ¬boundedWeight growing := by
  rintro ⟨C, h⟩
  specialize h (C.natAbs + 1) false false
  simp [growing, diagonal] at h
  omega

#print axioms same_entries
#print axioms same_edge_weights
#print axioms growing_edges_bounded
#print axioms zero_bounded
#print axioms growing_unbounded

end Nonedges
