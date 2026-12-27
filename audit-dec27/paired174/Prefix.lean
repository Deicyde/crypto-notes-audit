import Padding
import Transfer

/-!
# How far a reduction must read

All padding and all seven initial clauses are shared. Only the last two
clauses can differ. Their encodings cost 71 bits each as a two-clause
formula, and even their first 21 bits agree. The first disagreement is
therefore at position B - 49, numbering the first input bit as 1.

These statements concern an alternative clock based only on occurrences.
DenseCNF.ProofSearch itself uses the full encoded input length.
-/

namespace Audit174.Prefix
open ProofSystems Complexity

abbrev satInput (k m : ℕ) : CNF ℕ := Pair.pad k Pair.S m
abbrev unsatInput (k m : ℕ) : CNF ℕ := Pair.pad k Pair.U m

/-- Encode the list up to but excluding its final terminator. -/
def header : Pair.Formula → List Bool
  | [] => []
  | A :: F => (true :: encode A) ++ header F

theorem encode_append (F G : Pair.Formula) :
    encode (F ++ G) = header F ++ encode G := by
  induction F with
  | nil => rfl
  | cons A F ih =>
    change (true :: encode A) ++ encode (F ++ G) =
      ((true :: encode A) ++ header F) ++ encode G
    rw [ih, List.append_assoc]

theorem pad_append (k m : ℕ) (F G : Pair.Formula) :
    Pair.pad k (F ++ G) m = Pair.pad k F m ++ G := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Pair.pad, Pair.pad, ih, List.cons_append]

def shared (k m : ℕ) : List Bool := header (Pair.pad k Pair.common m)

/-- This split includes all m padding clauses and the seven common clauses. -/
theorem seven (k m i j : ℕ) :
    encode (Pair.pad k (Pair.common ++ Pair.lastTwo i j) m) =
      shared k m ++ encode (Pair.lastTwo i j) := by
  unfold shared
  rw [pad_append, encode_append]

def same21 : List Bool := (encode (Pair.lastTwo 2 3)).take 21
def satTail : List Bool := (encode (Pair.lastTwo 3 2)).drop 21
def unsatTail : List Bool := (encode (Pair.lastTwo 2 3)).drop 21

theorem suffix_profile :
    codeLength (Pair.lastTwo 3 2) = 71 ∧ codeLength (Pair.lastTwo 2 3) = 71 ∧
    same21.length = 21 ∧ satTail.length = 50 ∧ unsatTail.length = 50 ∧
    satTail.head? = some true ∧ unsatTail.head? = some false ∧
    encode (Pair.lastTwo 3 2) = same21 ++ satTail ∧
    encode (Pair.lastTwo 2 3) = same21 ++ unsatTail :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def front (k m : ℕ) : List Bool := shared k m ++ same21

theorem split_sat (k m : ℕ) :
    encode (satInput k m) = front k m ++ satTail := by
  calc
    _ = shared k m ++ encode (Pair.lastTwo 3 2) := seven k m 3 2
    _ = shared k m ++ (same21 ++ satTail) := rfl
    _ = _ := (List.append_assoc _ _ _).symm

theorem split_unsat (k m : ℕ) :
    encode (unsatInput k m) = front k m ++ unsatTail := by
  calc
    _ = shared k m ++ encode (Pair.lastTwo 2 3) := seven k m 2 3
    _ = shared k m ++ (same21 ++ unsatTail) := rfl
    _ = _ := (List.append_assoc _ _ _).symm

theorem tape_lengths (k m : ℕ) :
    codeLength (satInput k m) = (front k m).length + 50 ∧
    codeLength (unsatInput k m) = (front k m).length + 50 := by
  unfold codeLength
  rw [split_sat, split_unsat, List.length_append, List.length_append]
  exact ⟨rfl, rfl⟩

theorem literal_counts (k m : ℕ) :
    (satInput k m).size = 3*m + 27 ∧ (unsatInput k m).size = 3*m + 27 := by
  unfold CNF.size satInput unsatInput
  rw [← List.length_flatten, ← List.length_flatten, (Pair.pad_counts k m Pair.S).2,
    (Pair.pad_counts k m Pair.U).2, Pair.proper_S.2.1, Pair.proper_U.2.1]
  exact ⟨rfl,rfl⟩

/-- One extra clause can push the common prefix beyond any fixed budget. -/
theorem long_front (k m : ℕ) : k ≤ (front k (m+1)).length := by
  have pair (n : ℕ) : codeLength (n, true) = codeLength n + codeLength true + 1 :=
    congrArg (·+1) List.length_append
  have big : k ≤ codeLength (Pair.extra k m) := by
    unfold Pair.extra
    rw [DenseCNF.Search.codeLength_cons, pair, codeLength_eq (k + 6 + 3*m), size_enc_nat]
    omega
  unfold front shared
  rw [Pair.pad, header, List.length_append, List.length_append, List.length_cons]
  unfold codeLength at big
  omega

variable {reduce : CNF ℕ → CNF ℕ} {C : ℝ}

/-- The threshold depends on the gap constant, not the machine or the names. -/
theorem distinct_outputs (spec : Transfer.Branches reduce C) :
    ∃ K : ℕ, ∀ k m : ℕ, K ≤ 3*m + 27 → reduce (satInput k m) ≠ reduce (unsatInput k m) := by
  obtain ⟨K, sep⟩ := Transfer.separates spec
  refine ⟨K, fun k m large => ?_⟩
  exact sep (satInput k m) (unsatInput k m)
    (fun A h => ((Pair.valid_S k m).1 A h).1.le)
    (fun A h => ((Pair.valid_U k m).1 A h).1.le)
    (Pair.padded_sat k m) (Pair.padded_unsat k m)
    (large.trans_eq (literal_counts k m).1.symm)

/-- A machine selected separately for each pair must still reach the first
different bit on both inputs. The two runs may have different deadlines. -/
theorem lower_bound (spec : Transfer.Branches reduce C) :
    ∃ K : ℕ, ∀ k m : ℕ, K ≤ 3*m + 27 →
      ∀ (M : TuringMachine) (t u : ℕ),
      M.Outputs (encode (satInput k m)) (encode (reduce (satInput k m))) t →
      M.Outputs (encode (unsatInput k m)) (encode (reduce (unsatInput k m))) u →
      let B := codeLength (satInput k m)
      codeLength (unsatInput k m) = B ∧ B - 49 ≤ t ∧ B - 49 ≤ u ∧
        (∃ i < t, (M.run (encode (satInput k m)) i).inputHead = B - 49) ∧
        (∃ j < u, (M.run (encode (unsatInput k m)) j).inputHead = B - 49) := by
  obtain ⟨K, diff⟩ := distinct_outputs spec
  refine ⟨K, fun k m large M t u f g => ?_⟩
  obtain ⟨lt, lt', hit, hit'⟩ := Transfer.read_both
    (diff k m large) (split_sat k m) (split_unsat k m) f g
  have cell : codeLength (satInput k m) - 49 = (front k m).length + 1 := by
    rw [(tape_lengths k m).1]
    omega
  dsimp only
  rw [cell]
  exact ⟨(tape_lengths k m).2.trans (tape_lengths k m).1.symm, lt, lt', hit, hit'⟩

/-- No function of the number of literal occurrences alone can pay for
reading these raw inputs. Even the machine can be chosen after the pair. -/
theorem any_deadline (spec : Transfer.Branches reduce C) (T : ℕ → ℕ) (minL : ℕ) :
    ∃ k m : ℕ, minL ≤ 3*m + 27 ∧ ∀ M : TuringMachine,
      ¬ (M.Outputs (encode (satInput k m)) (encode (reduce (satInput k m)))
            (T (satInput k m).size) ∧
         M.Outputs (encode (unsatInput k m)) (encode (reduce (unsatInput k m)))
            (T (unsatInput k m).size)) := by
  obtain ⟨K, diff⟩ := distinct_outputs spec
  let m := K + minL
  let k := T (3*(m+1) + 27)
  have large : K ≤ 3*(m+1) + 27 := by unfold m; omega
  refine ⟨k, m+1, by unfold m; omega, ?_⟩
  rintro M ⟨f, g⟩
  obtain ⟨lt, _⟩ := Transfer.read_both (diff k (m+1) large)
    (split_sat k (m+1)) (split_unsat k (m+1)) f g
  rw [(literal_counts k (m+1)).1] at lt
  exact (Nat.not_lt_of_ge (long_front k m)) lt

#print axioms seven
#print axioms suffix_profile
#print axioms split_sat
#print axioms split_unsat
#print axioms tape_lengths
#print axioms literal_counts
#print axioms long_front
#print axioms distinct_outputs
#print axioms lower_bound
#print axioms any_deadline

end Audit174.Prefix
