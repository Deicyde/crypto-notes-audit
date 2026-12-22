import Std

/- The following Tree type, word and ofList are from the pinned shared
   library, Encoding.lean, lines 17–33. See LICENSE-MIT in this directory.
   This file checks encoding lengths and growth only. -/
namespace OutputLengths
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

theorem repeated_word (p : Tree) (k : Nat) :
    (ofList (List.replicate k p)).word.length = k * (1 + p.word.length) + 1 := by
  induction k with
  | zero => simp [ofList, word]
  | succ k ih =>
    rw [List.replicate_succ, ofList, word, List.length_cons, List.length_append, ih,
        Nat.succ_mul]
    omega

/-- The bits for some (representative, repeated generators). -/
def answer (representative p : Tree) (k : Nat) : Tree :=
  node (node representative (ofList (List.replicate k p))) nil

theorem answer_bound (representative p : Tree) (k : Nat) :
    k < (answer representative p k).word.length := by
  have h : k ≤ k * (1 + p.word.length) := Nat.le_mul_of_pos_right _ (by omega)
  simp only [answer, word, List.length_cons, List.length_append, repeated_word]
  omega

end Tree

def copies (n d : Nat) := n ^ d.log2

theorem fixed (n : Nat) : copies n 2 = n := by
  change n ^ 1 = n
  exact Nat.pow_one n

theorem growth (m c k : Nat) (hm : m ≤ k) (hc : c + 1 < k) :
    m * (2 ^ k) ^ c < copies (2 ^ k) (2 ^ k) := by
  have hk : k < 2 ^ k := Nat.lt_pow_self (by decide)
  rw [copies, Nat.log2_two_pow]
  calc
    m * (2 ^ k) ^ c ≤ (2 ^ k) * (2 ^ k) ^ c := Nat.mul_le_mul_right _ (by omega)
    _ = (2 ^ k) ^ (c + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ < (2 ^ k) ^ k := Nat.pow_lt_pow_right (by omega) hc

theorem long_answer (r p : Tree) (m c k : Nat) (hm : m ≤ k) (hc : c + 1 < k) :
    m * (2 ^ k) ^ c < (Tree.answer r p (copies (2 ^ k) (2 ^ k))).word.length :=
  Nat.lt_trans (growth m c k hm hc) (Tree.answer_bound _ _ _)

#eval Lean.versionString
#eval [4, 16, 256, 1024].map fun n => (n, copies n 2, copies n n)
#print axioms Tree.repeated_word
#print axioms fixed
#print axioms long_answer
end OutputLengths
