import Std

/-! Turn a sequence of finite conditional counts into a single deterministic
infinite table. The connection from circuit enumeration to these hypotheses
is a counting argument in the accompanying report. -/
namespace ComputableChoice

abbrev Prefix := List Bool
abbrev Cost := Nat → Prefix → Rat

def nextBit (r : Cost) (i : Nat) (p : Prefix) : Bool :=
  decide (r i (p ++ [true]) < r i (p ++ [false]))

def chosen (r : Cost) : Nat → Prefix
  | 0 => []
  | i+1 => chosen r i ++ [nextBit r i (chosen r i)]

def table (r : Cost) (i : Nat) := nextBit r i (chosen r i)

theorem consistent (r : Cost) (i : Nat) :
    (List.range i).map (table r) = chosen r i := by
  induction i with
  | zero => rfl
  | succ i h =>
    rw [List.range_succ,List.map_append,h]
    rfl

theorem size (r : Cost) (i : Nat) : (chosen r i).length = i := by
  rw [← consistent]
  simp

/-- Two newly included tests after fixing bit i. Start at n=128 and
increase the horizon by two lengths for every bit. -/
def increase (i : Nat) : Rat :=
  (2:Rat)^(i+1) * ((1/2:Rat)^(128+2*i) + (1/2:Rat)^(129+2*i))

theorem half (i : Nat) : 2 * increase (i+1) = increase i := by
  unfold increase
  rw [show 128+2*(i+1) = (128+2*i+1)+1 by omega,show 129+2*(i+1) = (129+2*i+1)+1 by omega]
  rw [Rat.pow_succ (2:Rat) (i+1), Rat.pow_succ _ (128+2*i+1),Rat.pow_succ _ (128+2*i),
      Rat.pow_succ _ (129+2*i+1), Rat.pow_succ _ (129+2*i)]
  grind

theorem nonneg (i : Nat) : 0 ≤ increase i := by
  induction i with
  | zero => decide +kernel
  | succ i h => have := half i; grind

structure Counts (r : Cost) : Prop where
  empty : r 0 [] = 0
  split : ∀ i p, p.length = i → r i (p++[false]) + r i (p++[true]) = 2 * r i p
  extra : ∀ i p, p.length = i+1 → r (i+1) p ≤ r i p + increase i

theorem cheap_child (r : Cost) (h : Counts r) (i : Nat) :
    r i (chosen r (i+1)) ≤ r i (chosen r i) := by
  have s := h.split i _ (size r i)
  rw [chosen, nextBit]
  by_cases a : r i (chosen r i ++ [true]) < r i (chosen r i ++ [false])
  · rw [decide_eq_true a]; grind
  · rw [decide_eq_false a]; grind

theorem invariant_bound (r : Cost) (h : Counts r) (i : Nat) :
    r i (chosen r i) + 2 * increase i ≤ 1/2 := by
  induction i with
  | zero => rw [chosen, h.empty]; decide +kernel
  | succ i ih =>
    have c := cheap_child r h i
    have a := h.extra i _ (size r (i+1))
    have b := half i
    grind

/-- If any failure would eventually contribute a full unit to the
finite conditional count, this bit-by-bit selection avoids every failure.
Computability is relative to the supplied rational count function. -/
theorem avoids (r : Cost) (h : Counts r) (bad : (Nat → Bool) → Prop)
    (detected : ∀ A, bad A → ∃ i, 1 ≤ r i ((List.range i).map A)) :
    ¬bad (table r) := by
  intro fail
  obtain ⟨i,large⟩ := detected _ fail
  rw [consistent] at large
  have := invariant_bound r h i
  have := nonneg i
  grind

#print axioms half
#print axioms consistent
#print axioms invariant_bound
#print axioms avoids
end ComputableChoice

/-!
# Avoiding one family of finite tests

A test at length n examines an arbitrary finite initial segment of a Boolean
table. Neither the number of bits examined nor the time to compute the test
needs a growth bound. The only quantitative hypothesis is its fraction of
successful inputs at each length n ≥ 128.

The table below is a function of the supplied tests, built by finite rational
averages. It is computable when the family of tests is computable.
-/

namespace FiniteCounts
open ComputableChoice

structure Test where
  depth : Nat
  run : Prefix → Bool

/-- Average the 0/1 results over all extensions by exactly d more bits. -/
def average (e : Test) : Nat → Prefix → Rat
  | 0, p => if e.run (p.take e.depth) then 1 else 0
  | d+1, p => (average e d (p ++ [false]) + average e d (p ++ [true])) * (1/2)

def mass (e : Test) (p : Prefix) : Rat := average e (e.depth - p.length) p

theorem average_nonneg (e : Test) (d : Nat) (p : Prefix) : 0 ≤ average e d p := by
  induction d generalizing p with
  | zero => rw [average]; split <;> decide
  | succ d ih =>
    rw [average]
    have hf := ih (p++[false])
    have ht := ih (p++[true])
    grind

theorem mass_nonneg (e : Test) (p : Prefix) : 0 ≤ mass e p :=
  average_nonneg e _ _

theorem fixed (e : Test) (p : Prefix) (long : e.depth ≤ p.length) :
    mass e p = if e.run (p.take e.depth) then 1 else 0 := by
  rw [mass, Nat.sub_eq_zero_of_le long, average]

/-- Exact averaging still holds once the result is determined. -/
theorem split_mass (e : Test) (p : Prefix) :
    mass e (p++[false]) + mass e (p++[true]) = 2 * mass e p := by
  by_cases long : e.depth ≤ p.length
  · have extra (b : Bool) : e.depth ≤ (p++[b]).length := by simp; omega
    rw [fixed e p long, fixed e _ (extra false), fixed e _ (extra true),
      List.take_append_of_le_length long, List.take_append_of_le_length long]
    grind
  · have branches (b : Bool) : (p++[b]).length = p.length + 1 := by simp
    unfold mass
    rw [branches, branches, show e.depth - p.length = (e.depth - (p.length+1)) + 1 by omega,
      average]
    grind

theorem one_branch (e : Test) (p : Prefix) (b : Bool) :
    mass e (p++[b]) ≤ 2 * mass e p := by
  have hs := split_mass e p
  have hf := mass_nonneg e (p++[false])
  have ht := mass_nonneg e (p++[true])
  cases b <;> grind

theorem conditional (e : Test) (p : Prefix) :
    mass e p ≤ (2:Rat)^p.length * mass e [] := by
  generalize hp : p.length = i
  induction i generalizing p with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero hp
    simp [nil]
  | succ i ih =>
    rcases List.eq_nil_or_concat p with rfl | ⟨q,b,rfl⟩
    · simp at hp
    rw [List.concat_eq_append] at *
    have len : q.length = i := by simpa using hp
    have h := ih q len
    have s := one_branch e q b
    rw [Rat.pow_succ]
    grind

/-- Sum over precisely the test indices 128, ..., 127+k. -/
def total (E : Nat → Test) (p : Prefix) : Nat → Rat
  | 0 => 0
  | k+1 => total E p k + mass (E (128+k)) p

def cost (E : Nat → Test) : Cost := fun i p => total E p (2*i)

theorem total_nonneg (E : Nat → Test) (p : Prefix) (k : Nat) : 0 ≤ total E p k := by
  induction k with
  | zero => rw [total]; decide
  | succ k ih =>
    rw [total]
    have h := mass_nonneg (E (128+k)) p
    grind

theorem split_total (E : Nat → Test) (p : Prefix) (k : Nat) :
    total E (p++[false]) k + total E (p++[true]) k = 2 * total E p k := by
  induction k with
  | zero => simp [total]; grind
  | succ k ih =>
    simp only [total]
    have h := split_mass (E (128+k)) p
    grind

theorem covered (E : Nat → Test) (p : Prefix) (k n : Nat) (lo : 128 ≤ n) (hi : n < 128+k) :
    mass (E n) p ≤ total E p k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total]
    by_cases last : n = 128+k
    · rw [last]
      have h := total_nonneg E p k
      grind
    · have h := ih (by omega)
      have positive := mass_nonneg (E (128+k)) p
      grind

def Rare (E : Nat → Test) : Prop := ∀ n, 128 ≤ n → mass (E n) [] ≤ (1/2:Rat)^n

theorem conditional_rare (E : Nat → Test) (h : Rare E) (p : Prefix) (n : Nat) (lo : 128 ≤ n) :
    mass (E n) p ≤ (2:Rat)^p.length * (1/2:Rat)^n :=
  Rat.le_trans (conditional _ _) (Rat.mul_le_mul_of_nonneg_left (h n lo) (Rat.pow_nonneg (by decide)))

theorem counts (E : Nat → Test) (h : Rare E) : Counts (cost E) := by
  refine ⟨rfl, fun i p _ => split_total E p (2*i), ?_⟩
  intro i p len
  have a := conditional_rare E h p (128+2*i) (by omega)
  have b := conditional_rare E h p (129+2*i) (by omega)
  rw [len] at a b
  unfold cost increase
  rw [Nat.mul_succ, total, total, show 128+(2*i+1) = 129+2*i by omega]
  grind

def fails (E : Nat → Test) (A : Nat → Bool) : Prop :=
  ∃ n, 128 ≤ n ∧ (E n).run ((List.range (E n).depth).map A) = true

theorem detected (E : Nat → Test) (A : Nat → Bool) (bad : fails E A) :
    ∃ i, 1 ≤ cost E i ((List.range i).map A) := by
  obtain ⟨n,hn,hit⟩ := bad
  let i := n + (E n).depth + 1
  have long : (E n).depth ≤ i := by unfold i; omega
  have hi : n < 128 + 2*i := by unfold i; omega
  refine ⟨i, Rat.le_trans ?_ (covered E _ (2*i) n hn hi)⟩
  rw [fixed (E n) _ (by simpa using long), ← List.map_take, List.take_range,
      Nat.min_eq_left long, hit]
  decide

/-- One table simultaneously avoids all the tests from n = 128 onwards. -/
theorem avoid_all (E : Nat → Test) (h : Rare E) (n : Nat) (hn : 128 ≤ n) :
    (E n).run ((List.range (E n).depth).map (table (cost E))) = false := by
  have safe := avoids (cost E) (counts E h) (fails E) (detected E)
  apply Bool.eq_false_iff.mpr
  exact fun hit => safe ⟨n,hn,hit⟩


/-! ## Integer counting interface -/

/-- All extensions of p by exactly d more bits, in lexicographic order. -/
def words : Nat → Prefix → List Prefix
  | 0, p => [p]
  | d+1, p => words d (p++[false]) ++ words d (p++[true])

theorem mem_words (d : Nat) (p x : Prefix) :
    x ∈ words d p ↔ ∃ t : Prefix, t.length = d ∧ x = p ++ t := by
  induction d generalizing p with
  | zero => simp [words]
  | succ d ih =>
    rw [words, List.mem_append, ih, ih]
    constructor
    · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
      · exact ⟨false :: t, by simp [ht], by simp⟩
      · exact ⟨true :: t, by simp [ht], by simp⟩
    · rintro ⟨t,ht,rfl⟩
      cases t with
      | nil => contradiction
      | cons b t =>
        have len : t.length = d := by simpa using ht
        cases b
        · exact Or.inl ⟨t, len, by simp⟩
        · exact Or.inr ⟨t, len, by simp⟩

theorem all_words (d : Nat) (x : Prefix) : x ∈ words d [] ↔ x.length = d := by
  simp [mem_words]

theorem words_nodup (d : Nat) (p : Prefix) : (words d p).Nodup := by
  induction d generalizing p with
  | zero => simp [words]
  | succ d ih =>
    rw [words, List.nodup_append]
    refine ⟨ih _, ih _, ?_⟩
    intro x hx y hy eq
    obtain ⟨s,_,rfl⟩ := (mem_words _ _ _).mp hx
    obtain ⟨t,_,rfl⟩ := (mem_words _ _ _).mp hy
    simp at eq

theorem words_length (d : Nat) (p : Prefix) : (words d p).length = 2^d := by
  induction d generalizing p with
  | zero => simp [words]
  | succ d ih => rw [words, List.length_append, ih, ih, Nat.pow_succ, Nat.mul_two]

def hits (e : Test) : List Prefix := (words e.depth []).filter e.run

theorem hits_nodup (e : Test) : (hits e).Nodup :=
  List.Pairwise.filter _ (words_nodup _ _)

theorem mem_hits (e : Test) (x : Prefix) :
    x ∈ hits e ↔ x.length = e.depth ∧ e.run x = true := by
  rw [hits, List.mem_filter, all_words]

theorem average_count (e : Test) (d : Nat) (p : Prefix) (len : p.length+d = e.depth) :
    average e d p * (2:Rat)^d = (((words d p).filter e.run).length : Rat) := by
  induction d generalizing p with
  | zero =>
    rw [average, words, List.take_of_length_le (by omega), Rat.pow_zero, Rat.mul_one]
    cases hit : e.run p <;> simp [hit]
  | succ d ih =>
    rw [average, words, List.filter_append, List.length_append, Rat.natCast_add,
      ← ih (p++[false]) (by simp; omega), ← ih (p++[true]) (by simp; omega), Rat.pow_succ]
    grind

theorem mass_count (e : Test) : mass e [] * (2:Rat)^e.depth = ((hits e).length : Rat) := by
  simpa [mass, hits] using average_count e e.depth [] (by simp)

theorem reciprocal (n : Nat) : (1/2:Rat)^n * (2:Rat)^n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ]; grind

theorem rare_of_count (E : Nat → Test)
    (bound : ∀ n, 128 ≤ n → (hits (E n)).length * 2^n ≤ 2^(E n).depth) : Rare E := by
  intro n hn
  have h := Rat.natCast_le_natCast.mpr (bound n hn)
  rw [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow, Rat.natCast_ofNat, ← mass_count] at h
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (a := 2) (n := n) (by decide))
  rw [reciprocal]
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (a := 2) (n := (E n).depth) (by decide))
  rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_comm ((2:Rat)^n), ← Rat.mul_assoc]
  exact h

/-- A single computable choice from per-test cardinality bounds.
The antecedent counts all accepted strings, with no multiplicity. -/
theorem avoid_by_count (E : Nat → Test)
    (bound : ∀ n, 128 ≤ n → (hits (E n)).length * 2^n ≤ 2^(E n).depth)
    (n : Nat) (hn : 128 ≤ n) :
    (E n).run ((List.range (E n).depth).map (table (cost E))) = false :=
  avoid_all E (rare_of_count E bound) n hn

#print axioms all_words
#print axioms hits_nodup
#print axioms mem_hits
#print axioms mass_count
#print axioms avoid_by_count

#print axioms split_mass
#print axioms counts
#print axioms detected
#print axioms avoid_all
end FiniteCounts
