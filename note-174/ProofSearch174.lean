import Std

/-!
Note 174, Theorem 11.7. This file uses the upstream CNF and depth declarations.
The remaining bridge is explicit in SizeData. No large CNF is materialized.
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


namespace Note174
open ProofSystems
notation "ℕ" => Nat

abbrev depth (n₀ : ℕ) (F : CNF ℕ) : ℕ := n₀ + F.size + F.length + (F.flatten.map Prod.fst).sum + 1


-- An ordinary 3-literal clause on three different variables for every r ≥ 1.
def row (r : ℕ) (a b c : Bool) : Clause ℕ :=
  [(0,a), (1,b), (2^r,c)]

def yes (r : ℕ) : CNF ℕ := [row r true true true]

-- This formula rules out each of the eight possible assignments.
def no (r : ℕ) : CNF ℕ :=
  [row r false false false, row r false false true, row r false true false, row r false true true,
   row r true false false, row r true false true, row r true true false, row r true true true]

def test (sat : Bool) (r : ℕ) := if sat then yes r else no r

theorem labels_distinct (r : ℕ) (hr : 1 ≤ r) :
    ([0, 1, 2^r] : List ℕ).Nodup := by
  have pos : 1 < 2^r := Nat.lt_of_le_of_lt hr Nat.lt_two_pow_self
  simp [show 0 ≠ 2^r by omega, show 1 ≠ 2^r by omega]

theorem test_width (sat : Bool) (r : ℕ) : (test sat r).WidthAtMost 3 := by
  cases sat <;> simp [test, yes, no, CNF.WidthAtMost, row]

theorem test_size (sat : Bool) (r : ℕ) :
    (test sat r).size = if sat then 3 else 24 := by cases sat <;> rfl

theorem test_sat (sat : Bool) (r : ℕ) : (test sat r).Satisfiable ↔ sat = true := by
  cases sat
  · simp only [test, Bool.false_eq_true, ite_false, iff_false]
    rintro ⟨x, hx⟩
    have mem : row r (!x 0) (!x 1) (!x (2^r)) ∈ no r := by
      cases (x 0) <;> cases (x 1) <;> cases (x (2^r)) <;> simp [no]
    have bad := hx _ mem
    simp [Clause.Holds, row] at bad
  · refine ⟨fun _ => rfl, fun _ => ⟨fun _ => true, ?_⟩⟩
    simp [test, yes, row, CNF.Holds, Clause.Holds]

-- Upper bound on the input bit count if variable names use Shared's Binary Nat.
-- Each binary digit costs ≤4 tree bits. An encoded name ends in one extra bit.
-- A pair and its sign then cost ≤4, and the literal list cell costs one.
-- Charge each clause two more bits and the outer list one final terminator.
def binaryCharge (F : CNF ℕ) :=
  (F.map fun C => (C.map fun l => 4 * (l.1.log2 + 1) + 6).sum + 2).sum + 1

theorem compact (sat : Bool) (r : ℕ) :
    binaryCharge (test sat r) ≤ 32*r + 257 := by
  cases sat <;> simp [binaryCharge, test, yes, no, row, Nat.log2_two_pow, show Nat.log2 0 = 0 by decide,
    show Nat.log2 1 = 0 by decide] <;> omega

theorem depth_large (n₀ : ℕ) (sat : Bool) (r : ℕ) :
    2^r ≤ depth n₀ (test sat r) := by
  have pos := Nat.two_pow_pos r
  cases sat <;> simp [depth, test, yes, no, row, CNF.size] <;> omega

-- Upstream le_two_pow_addressLength, size_formula (dropping the nonnegative
-- leaf sum) and size_rename imply these inequalities for the selected reduction.
def SizeData (n N : ℕ) : Prop :=
  ∃ ℓ : ℕ, 4 * n^3 ≤ 2^ℓ ∧ 64 * (n * 2^ℓ)^2 * (ℓ+6) ≤ N

theorem attainable (n : ℕ) : ∃ N, SizeData n N :=
  ⟨_, (4 * n^3).log2 + 1, Nat.le_of_lt Nat.lt_log2_self, Nat.le_refl _⟩

theorem huge (n₀ : ℕ) (sat : Bool) (r N : ℕ)
    (h : SizeData (depth n₀ (test sat r)) N) : 2^(8*r+10) ≤ N := by
  let n := depth n₀ (test sat r)
  obtain ⟨ℓ, groups, count⟩ := h
  have big : 2^r ≤ n := depth_large n₀ sat r
  have slots : 2^(2 + r*3) ≤ 2^ℓ := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left big 3)) groups
  have level : 2^(r+(2+r*3)) ≤ n * 2^ℓ := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul big slots
  calc
    2^(8*r+10) = 2^6 * (2^(r+(2+r*3)))^2 := by
      rw [← Nat.pow_mul, ← Nat.pow_add, show 8*r+10 = 6+(r+(2+r*3))*2 by omega]
    _ ≤ 64 * (n * 2^ℓ)^2 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left level 2)
    _ ≤ _ := Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0 < ℓ+6 by omega)) count

-- No function whatsoever of the input literal count bounds the output.
theorem no_literal_bound (n₀ : ℕ) (sat : Bool) (bound : ℕ → ℕ) :
    ∃ r ≥ 1, ∀ N, SizeData (depth n₀ (test sat r)) N → bound (test sat r).size < N := by
  let r := bound (if sat then 3 else 24) + 1
  refine ⟨r, Nat.succ_pos _, fun N h => ?_⟩
  rw [test_size]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (show bound (if sat then 3 else 24) ≤ 8*r+10
    by unfold r; omega) Nat.lt_two_pow_self) (huge _ _ _ _ h)

theorem square_le (k : ℕ) (h : 4 ≤ k) : k*k ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h3 : k = 3
    · subst k; decide
    have hk : 4 ≤ k := by omega
    specialize ih hk
    have p := Nat.mul_le_mul_right k hk
    rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
    omega

-- For either branch, even allowing arbitrary polynomial exponents, the
-- counterexamples have unbounded binary description lengths.
theorem no_binary_poly (n₀ : ℕ) (sat : Bool) (c r₀ : ℕ) :
    ∃ r > r₀, ∀ N, SizeData (depth n₀ (test sat r)) N → (binaryCharge (test sat r) + 2)^c < N := by
  let k := c+r₀+9
  have large : 9 ≤ k := by unfold k; omega
  have hc : c ≤ k := by unfold k; omega
  have pos : 0 < 2^k := Nat.two_pow_pos k
  refine ⟨2^k, Nat.lt_of_le_of_lt (show r₀ ≤ k by unfold k; omega) Nat.lt_two_pow_self, fun N h => ?_⟩
  have short : binaryCharge (test sat (2^k)) + 2 ≤ 2^(k+9) := by
    have := compact sat (2^k)
    exact Nat.le_trans (show binaryCharge (test sat (2^k)) + 2 ≤ 2^k*512 by omega) (Nat.le_of_eq (Nat.pow_add 2 k 9).symm)
  have scale := Nat.mul_le_mul (show k+9 ≤ k+k by omega) hc
  rw [Nat.add_mul k k k] at scale
  have bound : (k+9)*c < 8*(2^k)+10 := by
    have := square_le k (by omega)
    omega
  refine Nat.lt_of_le_of_lt (Nat.pow_le_pow_left short c) ?_
  rw [← Nat.pow_mul]
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) bound) (huge _ _ _ _ h)

#print axioms labels_distinct
#print axioms test_sat
#print axioms compact
#print axioms huge
#print axioms no_literal_bound
#print axioms no_binary_poly

/-! ## Renumbering the input before the map

One empty clause suffices if there are any. Every other clause pays for at
least one literal. Then replace each name by the index of its first occurrence.
The next lemmas hold for arbitrary CNFs, not just the two counterexamples.
-/

def prune (F : CNF ℕ) : CNF ℕ :=
  if [] ∈ F then [] :: F.filter (fun C => decide (C ≠ [])) else F

def labels (F : CNF ℕ) : List ℕ := F.flatten.map Prod.fst

def densely (F : CNF ℕ) : CNF ℕ :=
  F.map (List.map fun l => ((labels F).idxOf l.1, l.2))

def normalize (F : CNF ℕ) := densely (prune F)

theorem prune_flat (F : CNF ℕ) : (prune F).flatten = F.flatten := by
  unfold prune
  split
  · exact List.flatten_filter_ne_nil
  · rfl

theorem prune_sat (F : CNF ℕ) : (prune F).Satisfiable ↔ F.Satisfiable := by
  unfold prune
  split
  · rename_i empty
    have impossible (G : CNF ℕ) (h : [] ∈ G) : ¬G.Satisfiable := by
      rintro ⟨x, hx⟩
      obtain ⟨l, hl, -⟩ := hx _ h
      exact List.not_mem_nil hl
    exact iff_of_false (impossible _ (by simp)) (impossible _ empty)
  · rfl

theorem densely_sat (F : CNF ℕ) : (densely F).Satisfiable ↔ F.Satisfiable := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun v => x ((labels F).idxOf v), fun C hC => ?_⟩
    obtain ⟨_, hl, truth⟩ := hx _ (List.mem_map_of_mem hC)
    obtain ⟨l, hmem, rfl⟩ := List.mem_map.mp hl
    exact ⟨l, hmem, truth⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x (((labels F)[j]?).getD 0), fun D hd => ?_⟩
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hd
    obtain ⟨l, hl, truth⟩ := hx C hC
    have mem : l.1 ∈ labels F := List.mem_map_of_mem (List.mem_flatten.mpr ⟨C,hC,hl⟩)
    have ix := List.idxOf_lt_length_of_mem mem
    refine ⟨_, List.mem_map_of_mem hl, ?_⟩
    change x (((labels F)[(labels F).idxOf l.1]?).getD 0) = l.2
    rw [List.getElem?_eq_getElem ix, List.getElem_idxOf]
    exact truth

theorem normalize_spec (F : CNF ℕ) :
    (normalize F).Satisfiable ↔ F.Satisfiable := by
  exact Iff.trans (densely_sat _) (prune_sat _)

theorem normalize_width (F : CNF ℕ) (w : ℕ) (width : F.WidthAtMost w) :
    (normalize F).WidthAtMost w := by
  intro C h
  obtain ⟨D, hd, rfl⟩ := List.mem_map.mp h
  rw [List.length_map]
  unfold prune at hd
  split at hd
  · rcases List.mem_cons.mp hd with rfl | hD
    · exact Nat.zero_le _
    · exact width _ (List.mem_filter.mp hD).1
  · exact width _ hd

theorem normalize_size (F : CNF ℕ) : (normalize F).size = F.size := by
  simp only [normalize, densely, CNF.size, List.map_map, Function.comp_def, List.length_map]
  rw [← List.length_flatten, prune_flat, List.length_flatten]

theorem prune_length (F : CNF ℕ) : (prune F).length ≤ F.size + 1 := by
  have aux (G : CNF ℕ) : (G.filter fun C => decide (C ≠ [])).length ≤ G.size := by
    induction G with
    | nil => exact Nat.zero_le _
    | cons C G ih =>
      cases C <;> simp [CNF.size] at * <;> omega
  have h := aux F
  unfold prune
  split
  · exact Nat.succ_le_succ h
  · rename_i he
    have eq : F.filter (fun C => decide (C ≠ [])) = F :=
      List.filter_eq_self.mpr fun _ hc => decide_eq_true (by rintro rfl; contradiction)
    rw [eq] at h
    omega

theorem label_sum (F : CNF ℕ) : (labels (densely F)).sum ≤ F.size * F.size := by
  have le (xs : List (Literal ℕ)) :
      (xs.map fun l => (labels F).idxOf l.1).sum ≤ xs.length * (labels F).length := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.map_cons, List.sum_cons]
      exact Nat.add_le_add List.idxOf_le_length ih
  simpa [labels, densely, ← List.map_flatten, Function.comp_def, CNF.size, List.length_flatten] using le F.flatten

theorem depth_after_normalizing (n₀ : ℕ) (F : CNF ℕ) :
    depth n₀ (normalize F) ≤ n₀ + F.size*F.size + 2*F.size + 2 := by
  have hs : (prune F).size = F.size := by
    simp only [CNF.size, ← List.length_flatten, prune_flat]
  have a := label_sum (prune F)
  rw [hs] at a
  have b := prune_length F
  have c : (normalize F).length = (prune F).length := List.length_map _
  change n₀ + (normalize F).size + (normalize F).length + (labels (densely (prune F))).sum + 1 ≤ _
  rw [normalize_size, c]
  omega

#print axioms normalize_spec
#print axioms normalize_width
#print axioms normalize_size
#print axioms depth_after_normalizing

/-! ## Checking the binary length against the repository's tree format -/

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

-- Encoding.lean:98–105, 136–137. The data constructor Binary.mk is a
-- wrapper, and its code is exactly the list of bits below.
def encodedBinary (v : ℕ) : Tree :=
  .ofList (((List.range (v.log2 + 1)).map v.testBit).map Tree.ofBool)

def encodeClause (name : ℕ → Tree) (C : Clause ℕ) : Tree :=
  .ofList (C.map fun l => .node (name l.1) (.ofBool l.2))

def inputLength (name : ℕ → Tree) (F : CNF ℕ) : ℕ :=
  (Tree.ofList (F.map (encodeClause name))).word.length

theorem bool_length (b : Bool) : (Tree.ofBool b).word.length ≤ 3 := by cases b <;> decide

theorem bits_length (xs : List Bool) :
    (Tree.ofList (xs.map Tree.ofBool)).word.length ≤ 4 * xs.length + 1 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.map_cons, Tree.ofList, Tree.word, List.length_append, List.length_cons]
    have := bool_length x
    omega

theorem encoded_length (v : ℕ) : (encodedBinary v).word.length ≤ 4 * (v.log2 + 1) + 1 := by
  simpa [encodedBinary] using bits_length ((List.range (v.log2 + 1)).map v.testBit)

theorem clause_charge (C : Clause ℕ) :
    (encodeClause encodedBinary C).word.length ≤ (C.map fun l => 4 * (l.1.log2 + 1) + 6).sum + 1 := by
  unfold encodeClause
  induction C with
  | nil => decide
  | cons l C ih =>
    simp only [List.map_cons, Tree.ofList, Tree.word, List.length_append, List.length_cons, List.sum_cons]
    have := bool_length l.2
    have := encoded_length l.1
    omega

theorem input_charge (F : CNF ℕ) : inputLength encodedBinary F ≤ binaryCharge F := by
  unfold inputLength binaryCharge
  induction F with
  | nil => decide
  | cons C F ih =>
    simp only [List.map_cons, Tree.ofList, Tree.word, List.length_append, List.length_cons, List.sum_cons]
    have := clause_charge C
    omega

theorem output_larger_than_poly (n₀ : ℕ) (sat : Bool) (c r₀ : ℕ) :
    ∃ r > r₀, ∀ N, SizeData (depth n₀ (test sat r)) N → (inputLength encodedBinary (test sat r) + 1)^c < N := by
  obtain ⟨r, hr, huge⟩ := no_binary_poly n₀ sat c r₀
  refine ⟨r, hr, fun N info => Nat.lt_of_le_of_lt (Nat.pow_le_pow_left ?_ c) (huge N info)⟩
  have := input_charge (test sat r)
  omega

-- Any encoding of the variable name still writes at least one bit per
-- literal when used inside the ordinary list and pair constructors.
theorem output_bit_floor (name : ℕ → Tree) (F : CNF ℕ) : F.size ≤ inputLength name F := by
  have clause (C : Clause ℕ) : C.length ≤ (encodeClause name C).word.length := by
    unfold encodeClause
    induction C with
    | nil => exact Nat.zero_le _
    | cons l C ih =>
      simp only [List.map_cons, Tree.ofList, Tree.word, List.length_append, List.length_cons]
      omega
  unfold CNF.size inputLength
  induction F with
  | nil => exact Nat.zero_le _
  | cons C F ih =>
    simp only [List.map_cons, Tree.ofList, Tree.word, List.length_append, List.length_cons, List.sum_cons]
    have := clause C
    omega

theorem reduction_output (n₀ : ℕ) (sat : Bool) (c r₀ : ℕ) (name : ℕ → Tree) :
    ∃ r > r₀, ∀ G : CNF ℕ, SizeData (depth n₀ (test sat r)) G.size →
      (inputLength encodedBinary (test sat r) + 1)^c < inputLength name G := by
  obtain ⟨r, hr, large⟩ := output_larger_than_poly n₀ sat c r₀
  exact ⟨r, hr, fun G h => Nat.lt_of_lt_of_le (large G.size h) (output_bit_floor name G)⟩

#print axioms input_charge
#print axioms output_bit_floor
#print axioms reduction_output

-- A 32-bit variable name gives a 93-bit positive instance and a
-- 713-bit negative instance under the above binary tree encoding.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem example_lengths :
    inputLength encodedBinary (yes 31) = 93 ∧
    inputLength encodedBinary (no 31) = 713 := by decide

set_option exponentiation.threshold 512 in
theorem example_size (n₀ : ℕ) (sat : Bool) (N : ℕ)
    (data : SizeData (depth n₀ (test sat 31)) N) : 2^258 ≤ N :=
  huge n₀ sat 31 N data

theorem example_normalizes :
    normalize (yes 31) = yes 1 ∧ normalize (no 31) = no 1 := by decide

#print axioms example_lengths
#print axioms example_size
#print axioms example_normalizes

end Note174
