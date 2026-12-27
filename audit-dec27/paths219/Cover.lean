import Std

/-! Combinatorics of the selected bases in the box-slice example.
For each coordinate record which lower normals the basis uses. -/
namespace Basis219

abbrev Sign := List Bool

inductive Row where
  | empty
  | one (sign : Bool)
  | both
deriving DecidableEq

def words : Nat → List Sign
  | 0 => [[]]
  | p + 1 => (words p).map (false :: ·) ++ (words p).map (true :: ·)

theorem word_count (p : Nat) : (words p).length = 2^p := by
  induction p with
  | zero => rfl
  | succ p ih => simp only [words, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

theorem no_duplicates (p : Nat) : (words p).Nodup := by
  induction p with
  | zero => simp [words]
  | succ p ih =>
    have nd (b : Bool) : ((words p).map (b :: ·)).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact ih.imp (by simp)
    refine List.nodup_append.mpr ⟨nd _, nd _, ?_⟩
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    simp

/-- Which signed patterns are contained in these rows? -/
def covers : List Row → List Sign
  | [] => [[]]
  | .empty :: _ => []
  | .one b :: t => (covers t).map (b :: ·)
  | .both :: t => (covers t).map (false :: ·) ++ (covers t).map (true :: ·)

/-- A vanishing linear combination of the lower normals has equal
coefficients on the two signs of a coordinate. One missing sign forces
both coefficients to vanish. The remaining t equation is sum c = 0.
Integer dependencies suffice for the obstruction. -/
def admissible : List Row → List Int → Prop
  | [], [] => True
  | r :: rs, a :: t => (a = 0 ∨ r = .both) ∧ admissible rs t
  | _, _ => False

def Independent (rs : List Row) : Prop :=
  ∀ c, admissible rs c → c.sum = 0 → ∀ z ∈ c, z = 0

theorem coefficients_zero (rs : List Row) : admissible rs (rs.map fun _ => 0) ∧
    (rs.map (fun _ => (0:Int))).sum = 0 := by
  induction rs with
  | nil => exact ⟨trivial,rfl⟩
  | cons a rs ih => simp [admissible,ih]

theorem tail {r : Row} {rs : List Row} (h : Independent (r :: rs)) : Independent rs := by
  intro c hc s z hz
  exact h (0::c) ⟨Or.inl rfl, hc⟩ (by simp [s]) z (List.mem_cons_of_mem _ hz)

theorem free (rs : List Row) (h : 1 < (covers rs).length) :
    ∃ c, admissible rs c ∧ c.sum = 1 := by
  induction rs with
  | nil => simp [covers] at h
  | cons r rs ih =>
    cases r with
    | empty => simp [covers] at h
    | one b =>
      obtain ⟨c, good, e⟩ := ih (by simpa [covers] using h)
      exact ⟨0 :: c, ⟨Or.inl rfl, good⟩, by simp [e]⟩
    | both =>
      obtain ⟨g,s⟩ := coefficients_zero rs
      exact ⟨1 :: rs.map (fun _ => 0), ⟨Or.inr rfl, g⟩, by simp [s]⟩

theorem at_most_two (rs : List Row) (h : Independent rs) : (covers rs).length ≤ 2 := by
  induction rs with
  | nil => simp [covers]
  | cons r rs ih =>
    cases r with
    | empty => simp [covers]
    | one b => simpa [covers] using ih (tail h)
    | both =>
      have one : (covers rs).length ≤ 1 := by
        apply Nat.le_of_not_gt
        intro gt
        obtain ⟨c,g,s⟩ := free rs gt
        have := h (-1 :: c) ⟨Or.inr rfl, g⟩ (by simp [s]) (-1) (by simp)
        contradiction
      simp only [covers, List.length_append, List.length_map]
      omega

theorem union_size (bs : List (List Row)) (h : ∀ b ∈ bs, Independent b) :
    (bs.flatMap covers).length ≤ 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have first := at_most_two b (h b (by simp))
    have rest := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- Only the three final distances are needed. The earlier and later
vertices force all patterns, and the middle layer has only the apex. -/
theorem forced (q : Nat) (bs : List (List Row)) (h : ∀ b ∈ bs, Independent b)
    (layer : Nat → Sign → Prop)
    (early : ∀ v ∈ words (q+1), layer (q+1) v)
    (late : ∀ v ∈ words (q+1), layer (q+3) v)
    (between : ∀ i j k, i < j → j < k → ∀ v, layer i v → layer k v → layer j v)
    (apex : ∀ v, layer (q+2) v → v ∈ bs.flatMap covers) :
    2^q ≤ bs.length := by
  have sub : words (q+1) ⊆ bs.flatMap covers := fun v hv =>
    apex _ (between (q+1) (q+2) (q+3) (by omega) (by omega) v (early v hv) (late v hv))
  have k := Nat.le_trans ((no_duplicates _).length_le_of_subset sub) (union_size bs h)
  rw [word_count, Nat.pow_succ] at k
  omega

def pairs (q : Nat) : List (List Row) := (words q).map (fun v => .both :: v.map Row.one)

theorem one_each (v : Sign) (c : List Int) (g : admissible (v.map Row.one) c) :
    c.sum = 0 ∧ ∀ z ∈ c, z = 0 := by
  induction v generalizing c with
  | nil => cases c <;> simp_all [admissible]
  | cons b v ih =>
    cases c with
    | nil => contradiction
    | cons a t =>
      simp only [List.map_cons, admissible, reduceCtorEq, or_false] at g
      obtain ⟨total,zero⟩ := ih t g.2
      rw [g.1]
      simp only [List.sum_cons, total, Int.add_zero, List.mem_cons, true_and]
      intro z h
      exact h.elim id (zero z)

theorem one_pattern (v : Sign) : covers (v.map Row.one) = [v] := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [covers,ih]

theorem sharp (q : Nat) :
    (pairs q).length = 2^q ∧ (∀ b ∈ pairs q, Independent b) ∧
    words (q+1) ⊆ (pairs q).flatMap covers := by
  refine ⟨by simp [pairs,word_count], ?_, ?_⟩
  · intro b hb c g sum
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    cases c with
    | nil => contradiction
    | cons a t =>
      have ht : admissible (v.map Row.one) t := (show _ ∧ _ from g).2
      obtain ⟨total,zero⟩ := one_each v t ht
      rw [List.sum_cons,total,Int.add_zero] at sum
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact sum
      · exact zero z h
  · intro u hu
    rw [words] at hu
    rcases List.mem_append.mp hu with h | h <;>
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h <;>
      exact List.mem_flatMap.mpr ⟨.both :: v.map Row.one, List.mem_map.mpr ⟨v,hv,rfl⟩,
        by simp [covers, one_pattern]⟩

#print axioms word_count
#print axioms no_duplicates
#print axioms at_most_two
#print axioms union_size
#print axioms forced
#print axioms sharp
end Basis219
