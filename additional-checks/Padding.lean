import Std
/-!
Independent arithmetic check for the padding example from note 192.
This file has no dependency on the paper's project or on Mathlib.
The correspondence between these functions and the reduction is a
source-level argument, not a kernel-checked equivalence of the programs.
-/
namespace Padding

-- A word variable in the right child of Gadget.and is given an odd name.
def right : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => 2 * right k x + 1

-- With k earlier nonempty suffixes and starting auxiliary index x:
-- take the left branch once, then k right branches, then the left branch
-- of products.and _, project, and finally add d = 1 in toEquation.
def finalIndex (k x : Nat) : Nat :=
  1 + (2 * (2 * right k (2*x)) + 1)

theorem right_bound (k x : Nat) : 2^k ≤ right k x + 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, right]; omega

theorem index_bound (k x : Nat) : 2^(k+2) ≤ finalIndex k x + 2 := by
  have h := right_bound k (2*x)
  unfold finalIndex
  rw [Nat.pow_succ, Nat.pow_succ]
  omega

-- The definition of ConstrainedEquation.pad uses this entire range.
def candidateCount (mentioned : List Nat) := mentioned.sum + 1

theorem mem_sum {l : List Nat} {i : Nat} (h : i ∈ l) : i ≤ l.sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

theorem scan_bound {k x : Nat} {mentioned : List Nat} (h : finalIndex k x ∈ mentioned) :
    2^(k+2) - 1 ≤ candidateCount mentioned := by
  have := mem_sum h
  have := index_bound k x
  unfold candidateCount
  omega

-- x^64 has 64 nonempty suffixes. The last has 63 earlier ones.
theorem degree64 {x : Nat} {mentioned : List Nat} (h : finalIndex 63 x ∈ mentioned) :
    36893488147419103231 ≤ candidateCount mentioned := scan_bound h

-- A repair need only consider the names that actually occur.
theorem same_members (mentioned old : List Nat) (i : Nat) :
    i ∈ ((List.range (candidateCount mentioned)).filter
      fun n => decide (n ∈ mentioned ∧ n ∉ old)) ↔
    i ∈ (mentioned.filter fun n => decide (n ∉ old)) := by
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (mem_sum h.1), h⟩⟩

/-- Sort the names that actually occur and remove repeats. -/
def sparse (mentioned old : List Nat) : List Nat :=
  (Std.TreeSet.ofList (mentioned.filter fun n => decide (n ∉ old))).toList

/-- Equality as lists, including both order and multiplicity. -/
theorem exact_padding (mentioned old : List Nat) :
    ((List.range (candidateCount mentioned)).filter
      fun n => decide (n ∈ mentioned ∧ n ∉ old)) = sparse mentioned old := by
  have src : List.Pairwise (· < ·) ((List.range (candidateCount mentioned)).filter
      fun n => decide (n ∈ mentioned ∧ n ∉ old)) := List.pairwise_lt_range.filter _
  have dst : List.Pairwise (· < ·) (sparse mentioned old) := by
    unfold sparse
    exact Std.TreeSet.ordered_toList.imp fun h => Nat.compare_eq_lt.mp h
  apply List.Perm.eq_of_pairwise (fun a b _ _ ab ba => by omega) src dst
  apply (List.perm_ext_iff_of_nodup (src.imp fun h => Nat.ne_of_lt h)
    (dst.imp fun h => Nat.ne_of_lt h)).mpr
  intro i
  rw [same_members, sparse, Std.TreeSet.mem_toList, Std.TreeSet.mem_ofList]
  simp

#print axioms exact_padding
#eval sparse [9, 3, 9, 2^65-2, 7] [3, 7]
#print axioms degree64
#print axioms same_members
#eval finalIndex 63 0 + 1
end Padding
