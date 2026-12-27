/- The input variable 0 is the guard. The remaining n variables encode a row.
   Every formula and proof uses the source definitions imported by extract.py. -/
namespace Guard175

open ProofSystems ParityInterpolation
abbrev Row (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def put (b : Bool) (x : Row n) : Row (n+1) := Fin.cases b x

def rows : (n : ℕ) → List (Row n)
  | 0 => [fun _ => false]
  | n+1 => (rows n).map (put false) ++ (rows n).map (put true)

theorem all_rows (x : Row n) : x ∈ rows n := by
  induction n with
  | zero =>
    have eq : x = (fun _ => false) := by funext i; exact Fin.elim0 i
    simp [rows, eq]
  | succ n ih =>
    let y := fun i : Fin n => x i.succ
    have eq : put (x 0) y = x := by
      funext i
      cases i using Fin.cases <;> simp [put, y]
    rw [rows, List.mem_append]
    cases h : x 0
    · exact Or.inl (List.mem_map.mpr ⟨y, ih y, h ▸ eq⟩)
    · exact Or.inr (List.mem_map.mpr ⟨y, ih y, h ▸ eq⟩)

theorem rows_length (n : ℕ) : (rows n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rows, ih, Nat.pow_succ, Nat.mul_two]

theorem rows_distinct (n : ℕ) : (rows n).Nodup := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    have each (b : Bool) : ((rows n).map (put b)).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      refine List.Pairwise.imp (fun {u v} h e => h ?_) ih
      funext i
      simpa [put] using congrFun e i.succ
    rw [rows, List.nodup_append]
    refine ⟨each false, each true, fun u hu v hv eq => ?_⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
    have := congrFun eq 0
    simp [put] at this

def block (x : Row n) : Clause ℕ :=
  List.ofFn fun i : Fin n => (i.val + 1, !(x i))

def side (f : Row n → Bool) (b : Bool) : CNF ℕ :=
  [(0,b)] :: ((rows n).filter (fun x => !(f x == b))).map block

theorem variables (f : Row n → Bool) (b : Bool) :
    ∀ C ∈ side f b, ∀ l ∈ C, l.1 < n+1 := by
  intro C hc l hl
  rcases List.mem_cons.mp hc with rfl|mem
  · have eq := List.mem_singleton.mp hl
    rw [eq]
    exact Nat.zero_lt_succ n
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  exact Nat.succ_lt_succ i.isLt

def lines : List (LinearClause ℕ) := [[], [([0], true)], [([0], false)]]

theorem three_lines (f : Row n → Bool) :
    ParityResolution.Refutation ((side f true ++ side f false).toLinear) lines := by
  have ax (b : Bool) : [([0], b)] ∈ (side f true ++ side f false).toLinear := by
    change Clause.toLinear [(0,b)] ∈ List.map Clause.toLinear _
    exact List.mem_map.mpr ⟨_, List.mem_append.mpr (by
      cases b
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl (List.mem_cons_self ..)), rfl⟩
  constructor
  · refine .cons (premises := [[([0], true)], [([0], false)]])
      (.cons (.cons .nil (.clause (ax false)) (by simp)) (.clause (ax true)) (by simp))
      (.implied ?_) (by simp)
    intro a u v
    simp [LinearClause.Holds, parity] at u v
    exact False.elim (Bool.false_ne_true (v.symm.trans u))
  · simp [lines]

theorem blocks {x y : Row n} {a : ℕ → Bool} (e : ∀ i : Fin n, a (i.val + 1) = x i) :
    (block y).Holds a ↔ x ≠ y := by
  constructor
  · rintro ⟨l,hl,h⟩ rfl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    have eq : x i = !(x i) := (e i).symm.trans h
    cases hi : x i <;> simp [hi] at eq
  · intro ne
    apply Classical.byContradiction
    intro no
    apply ne
    funext i
    have h : ¬ (a (i.val+1) = !(y i)) :=
      fun hit => no ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, hit⟩
    rw [e] at h
    cases ha : x i <;> cases hb : y i <;> simp [ha,hb] at *

theorem holds (f : Row n → Bool) (b p : Bool) (x : Row n) (a : ℕ → Bool)
    (e : ∀ i : Fin (n+1), a i.val = put p x i) :
    (side f b).Holds a ↔ p = b ∧ f x = b := by
  have zero : a 0 = p := by simpa [put] using e 0
  have tail : ∀ i : Fin n, a (i.val+1) = x i := fun i => by simpa [put] using e i.succ
  constructor
  · intro h
    have head := h _ (List.mem_cons_self ..)
    refine ⟨by simpa [Clause.Holds,zero] using head, ?_⟩
    apply Classical.byContradiction
    intro ne
    have mem : x ∈ (rows n).filter (fun y => !(f y == b)) :=
      List.mem_filter.mpr ⟨all_rows x, by simp [ne]⟩
    exact (blocks tail).mp (h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,mem,rfl⟩))) rfl
  · rintro ⟨rfl,eq⟩ C hc
    rcases List.mem_cons.mp hc with rfl|mem
    · simp [Clause.Holds,zero]
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    apply (blocks tail).mpr
    intro hxy
    have test := (List.mem_filter.mp hy).2
    simp [← hxy,eq] at test

theorem sat (f : Row n → Bool) (b p : Bool) (x : Row n) :
    SatisfiableAt (side f b) (put p x) ↔ p = b ∧ f x = b := by
  constructor
  · rintro ⟨a,e,h⟩
    exact (holds f b p x a e).mp h
  · intro h
    let a := fun i : ℕ => if hi : i < n+1 then put p x ⟨i,hi⟩ else false
    have e : ∀ i : Fin (n+1), a i.val = put p x i := by intro i; simp [a,i.isLt]
    exact ⟨a,e,(holds f b p x a e).mpr h⟩

def Valid (f : Row n → Bool) (g : Row (n+1) → Bool) : Prop :=
  ∀ x, (SatisfiableAt (side f true) x → g x = true) ∧
       (SatisfiableAt (side f false) x → g x = false)

theorem valid_iff (f : Row n → Bool) (g : Row (n+1) → Bool) :
    Valid f g ↔ ∀ x, g (put (f x) x) = f x := by
  constructor
  · intro valid x
    cases h : f x
    · exact (valid _).2 ((sat ..).mpr ⟨rfl,h⟩)
    · exact (valid _).1 ((sat ..).mpr ⟨rfl,h⟩)
  · intro h v
    let x : Row n := fun i => v i.succ
    have eq : put (v 0) x = v := by
      funext i
      cases i using Fin.cases <;> simp [put,x]
    rw [← eq]
    constructor
    · intro solvable
      obtain ⟨h₁,h₂⟩ := (sat ..).mp solvable
      simpa [h₁,h₂] using h x
    · intro solvable
      obtain ⟨h₁,h₂⟩ := (sat ..).mp solvable
      simpa [h₁,h₂] using h x

theorem guard_ok (f : Row n → Bool) : Valid f (fun x => x 0) := by
  rw [valid_iff]
  simp [put]

theorem common_answer (f : Row n → Bool) (x : Row n) (b : Bool) :
    (∀ p : Bool, ¬ SatisfiableAt (side f b) (put p x)) ↔ b = !(f x) := by
  simp only [sat]
  cases b <;> cases f x <;> simp

theorem fixed_tie (f : Row n → Bool) (g : Row (n+1) → Bool) (b : Bool)
    (valid : Valid f g) (tie : ∀ v, ¬ SatisfiableAt (side f true) v →
      ¬ SatisfiableAt (side f false) v → g v = b) (x : Row n) :
    g (put (!b) x) = f x := by
  have h := (valid_iff f g).mp valid x
  by_cases eq : f x = !b
  · rwa [eq] at h ⊢
  have e : f x = b := by cases a : f x <;> cases b <;> simp_all
  rw [e]
  apply tie <;> rw [sat,e] <;> cases b <;> simp

#print axioms all_rows
#print axioms rows_length
#print axioms rows_distinct
#print axioms variables
#print axioms three_lines
#print axioms blocks
#print axioms holds
#print axioms sat
#print axioms valid_iff
#print axioms guard_ok
#print axioms common_answer
#print axioms fixed_tie
end Guard175

namespace Guard175
variable {n : ℕ}

abbrev Candidate (n : ℕ) := Row (n+1) → Bool

def follows (g : Candidate n) (x : Row n) : Bool :=
  !(g (put false x)) && g (put true x)

def free (g : Candidate n) (xs : List (Row n)) : ℕ :=
  (xs.filter (follows g)).length

theorem constant_or_guard (f : Row n → Bool) (g : Candidate n) (valid : Valid f g)
    (x : Row n) (h : follows g x = false) (p : Bool) :
    g (put p x) = f x := by
  have correct := (valid_iff f g).mp valid x
  unfold follows at h
  cases eq : f x <;> cases p <;> simp [eq] at correct <;> simp_all

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

theorem words_length (k : ℕ) : (words k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem word_length {x : List Bool} {k : ℕ} (hx : x ∈ words k) : x.length = k := by
  induction k generalizing x with
  | zero => simp [words] at hx; simp [hx]
  | succ k ih =>
    rw [words, List.mem_append] at hx
    rcases hx with h | h <;> obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h <;> simp [ih hy]

theorem words_distinct (k : ℕ) : (words k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    have each (b : Bool) : ((words k).map (b :: ·)).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp (fun h eq => h (List.cons.inj eq).2) ih
    rw [words, List.nodup_append]
    refine ⟨each false, each true, fun u hu v hv eq => ?_⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
    simp at eq

theorem realize {α : Type} {xs : List α} (nd : xs.Nodup)
    (v : List Bool) (length : v.length = xs.length) :
    ∃ f : α → Bool, xs.map f = v := by
  classical
  induction xs generalizing v with
  | nil =>
    simp at length
    exact ⟨fun _ => false, length.symm⟩
  | cons x xs ih =>
    cases v with
    | nil => simp at length
    | cons a v =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      obtain ⟨f, rfl⟩ := ih tail v (by simpa using length)
      let f' := fun y => if y = x then a else f y
      have same : xs.map f' = xs.map f := by
        apply List.map_congr_left
        intro z hz
        have ne : z ≠ x := fun eq => fresh (eq ▸ hz)
        simp [f',ne]
      exact ⟨f', by rw [List.map_cons,same]; simp [f']⟩

/-- A circuit following the guard says nothing about the bit in that row.
    Elsewhere the bit must equal the answer on guard zero. -/
def compatible (g : Candidate n) : List (Row n) → List (List Bool)
  | [] => [[]]
  | x :: xs =>
    let rest := compatible g xs
    if follows g x then rest.map (false :: ·) ++ rest.map (true :: ·)
    else rest.map (g (put false x) :: ·)

theorem compatible_size (g : Candidate n) (xs : List (Row n)) :
    (compatible g xs).length = 2 ^ free g xs := by
  induction xs with
  | nil => simp [compatible,free]
  | cons x xs ih =>
    unfold free at ih ⊢
    cases h : follows g x <;> simp [compatible,h,ih,Nat.pow_succ,Nat.mul_two]

theorem covered (f : Row n → Bool) (g : Candidate n) (ok : Valid f g) (xs : List (Row n)) :
    xs.map f ∈ compatible g xs := by
  induction xs with
  | nil => simp [compatible]
  | cons x xs ih =>
    rw [compatible,List.map_cons]
    cases h : follows g x
    · simp only [Bool.false_eq_true, ite_false]
      exact List.mem_map.mpr ⟨xs.map f,ih,by rw [constant_or_guard f g ok x h]⟩
    · simp only [ite_true,List.mem_append]
      cases f x
      · exact Or.inl (List.mem_map.mpr ⟨xs.map f,ih,rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨xs.map f,ih,rfl⟩)

def selected (k : ℕ) (xs : List (Row n)) (g : Candidate n) : List (List Bool) :=
  if free g xs ≤ k then compatible g xs else []

theorem union_limit (k : ℕ) (xs : List (Row n)) (gs : List (Candidate n)) :
    (gs.flatMap (selected k xs)).length ≤ gs.length * 2^k := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply Nat.add_le_add ih
    unfold selected
    split
    · rw [compatible_size]
      exact Nat.pow_le_pow_right (by decide) (by assumption)
    · exact Nat.zero_le _

/-- A finite existence theorem. All circuits in the list are tested against
    one and the same function f, chosen after seeing the entire list. -/
theorem hard_table (gs : List (Candidate n)) {L : ℕ} (short : gs.length ≤ 2^L)
    (room : L < 2^n) :
    ∃ f : Row n → Bool, ∀ g ∈ gs, Valid f g → 2^n ≤ free g (rows n) + L := by
  let k := 2^n - L - 1
  have few : (gs.flatMap (selected k (rows n))).length < (words (rows n).length).length := by
    rw [words_length, rows_length]
    refine Nat.lt_of_le_of_lt (Nat.le_trans (union_limit ..) (Nat.mul_le_mul_right _ short)) ?_
    rw [← Nat.pow_add]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    dsimp [k]
    omega
  apply Classical.byContradiction
  intro no
  apply Nat.not_le.mpr few
  apply (words_distinct _).length_le_of_subset
  intro v hv
  obtain ⟨f, rfl⟩ := realize (rows_distinct n) v (word_length hv)
  apply Classical.byContradiction
  intro miss
  apply no
  refine ⟨f, fun g mem ok => ?_⟩
  have big : ¬ free g (rows n) ≤ k := by
    intro small
    have inList : (rows n).map f ∈ selected k (rows n) g := by
      rw [selected,ite_eq_left small]
      exact covered f g ok _
    exact miss (List.mem_flatMap.mpr ⟨g,mem,inList⟩)
  dsimp [k] at big
  omega

/-- One of the two answers is unsatisfiable for both guard values at every row,
    yet all candidates of the given description length follow the guard
    on all but at most L rows whenever they satisfy the interpolation relation. -/
theorem combined (gs : List (Candidate n)) {L : ℕ} (short : gs.length ≤ 2^L) (room : L < 2^n) :
    ∃ f : Row n → Bool,
      ProofSystems.ParityResolution.Refutation
        (ProofSystems.CNF.toLinear (side f true ++ side f false)) lines ∧
      Valid f (fun v => v 0) ∧
      (∀ x b, (∀ p, ¬ ParityInterpolation.SatisfiableAt (side f b) (put p x)) ↔ b = !(f x)) ∧
      ∀ g ∈ gs, Valid f g → 2^n ≤ free g (rows n) + L := by
  obtain ⟨f,hf⟩ := hard_table gs short room
  exact ⟨f, three_lines f, guard_ok f, common_answer f, hf⟩

#print axioms constant_or_guard
#print axioms words_length
#print axioms word_length
#print axioms words_distinct
#print axioms realize
#print axioms compatible_size
#print axioms covered
#print axioms union_limit
#print axioms hard_table
#print axioms combined
end Guard175
