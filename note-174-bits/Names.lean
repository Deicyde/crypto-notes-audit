import Shared.ProofSystems.CNF
import Shared.Complexity.PolyTime.Calculus.Matrix

/-!
# An input normal form for the proof-search theorem of note 174

The variable set is arbitrary. Only its tree coding and decidable equality are needed.
`numbered` preserves the clause list, its widths and all literal signs. The optional
`compact` step additionally collapses arbitrary repetitions of the empty clause.

The runtime of the normalizer is measured on the actual input tape. Bounds in the
number of occurrences alone apply to its output and to algorithms run on that output.
-/

noncomputable section

namespace DenseCNF.InputNames
open Complexity ProofSystems

variable {V : Type}

/-- The variables in occurrence order, with repetitions. -/
def names (F : CNF V) : List V := F.flatten.map Prod.fst

theorem names_length (F : CNF V) : (names F).length = F.size := by
  rw [names, List.length_map, List.length_flatten]
  rfl

/-- Make the domain genuinely dense, in order of last occurrences. -/
def dictionary [DecidableEq V] (F : CNF V) : List V := (names F).dedup

def numbered [DecidableEq V] (F : CNF V) : CNF ℕ :=
  F.map fun C => C.map fun l => ((dictionary F).idxOf l.1, l.2)

/-- This local rule is the proof from Shared.Complexity.PolyTime.Rules, lines 68–72.
The smaller import suffices. In particular, it compares the codes themselves. -/
@[ptime] theorem fast_dedup {α : Type} {e : α → Tree} {β : α → Type}
    [∀ a, Coded (β a)] [∀ a, DecidableEq (β a)] {l : ∀ a, List (β a)} (hl : PTime e l) :
    PTime e fun a => (l a).dedup :=
  .listRecursion (σ := fun _ s => s.dedup) (fun _ x s r => if x ∈ s then r else x :: r)
    (fun _ x s => by split_ifs with h <;> simp [h]) (.list hl.length.pbound (.mem hl))
    (fun _ s hs => have sub := (List.dedup_sublist s).trans hs.sublist; ⟨sub.length_le, fun _ h => sub.subset h⟩)
    hl .nil (by polytime)

variable [DecidableEq V]

theorem numbered_time [Coded V] : PolyTime (numbered (V := V)) := by
  polytime

theorem numbered_widths (F : CNF V) :
    (numbered F).map List.length = F.map List.length := by
  simp [numbered, Function.comp_def]

theorem numbered_signs (F : CNF V) :
    (numbered F).flatten.map Prod.snd = F.flatten.map Prod.snd := by
  simp [numbered, Function.comp_def]

theorem numbered_size (F : CNF V) : (numbered F).size = F.size :=
  congrArg List.sum (numbered_widths F)

theorem numbered_width (F : CNF V) (k : ℕ) :
    (numbered F).WidthAtMost k ↔ F.WidthAtMost k := by
  simp [CNF.WidthAtMost, numbered]

theorem renamed_names (F : CNF V) :
    names (numbered F) = (names F).map (dictionary F).idxOf := by
  simp [numbered, names, Function.comp_def]

theorem named (F : CNF V) {C : Clause V} {l : Literal V} (hC : C ∈ F) (hl : l ∈ C) :
    l.1 ∈ dictionary F :=
  List.mem_dedup.2 (List.mem_map_of_mem (List.mem_flatten_of_mem hC hl))

/-- Every index below the number of distinct names actually occurs. -/
theorem dense (F : CNF V) (i : ℕ) : i ∈ names (numbered F) ↔ i < (dictionary F).length := by
  rw [renamed_names]
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact List.idxOf_lt_length_of_mem (List.mem_dedup.2 hx)
  · intro hi
    have nd : (dictionary F).Nodup := List.nodup_dedup _
    exact List.mem_map.mpr ⟨(dictionary F)[i], List.mem_dedup.mp (List.getElem_mem hi),
      nd.idxOf_getElem i hi⟩

/-- Every satisfying assignment transfers in either direction. No default
element of V is needed, so the proof also covers the empty variable type. -/
theorem numbered_sat (F : CNF V) : (numbered F).Satisfiable ↔ F.Satisfiable := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun v => x ((dictionary F).idxOf v), fun C hC => ?_⟩
    obtain ⟨l,hl,ok⟩ := h _ (List.mem_map_of_mem hC)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact ⟨a,ha,ok⟩
  · rintro ⟨x,h⟩
    refine ⟨fun i => (dictionary F)[i]?.elim false x, fun D hD => ?_⟩
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hD
    obtain ⟨l,hl,ok⟩ := h _ hC
    refine ⟨_,List.mem_map_of_mem hl,?_⟩
    simpa only [List.getElem?_idxOf (named F hC hl), Option.elim_some] using ok

/-- Dropping empty clauses preserves every literal. -/
def nonemptyClauses (F : CNF V) : CNF V := F.filter fun C => !C.isEmpty

/-- Restore one empty clause precisely when the input had one. -/
def squash (F : CNF V) : CNF V :=
  if [] ∈ F then [] :: nonemptyClauses F else nonemptyClauses F

def compact (F : CNF V) : CNF ℕ := numbered (squash F)

theorem compact_time [Coded V] : PolyTime (compact (V := V)) := by
  have fast := numbered_time (V := V)
  polytime

theorem squash_mem (F : CNF V) (C : Clause V) : C ∈ squash F ↔ C ∈ F := by
  unfold squash nonemptyClauses
  split <;> cases C <;> simp_all

theorem compact_width (F : CNF V) (k : ℕ) : (compact F).WidthAtMost k ↔ F.WidthAtMost k := by
  rw [compact, numbered_width]
  simp only [CNF.WidthAtMost, squash_mem]

theorem compact_sat (F : CNF V) : (compact F).Satisfiable ↔ F.Satisfiable := by
  rw [compact, numbered_sat]
  simp only [CNF.Satisfiable, CNF.Holds, squash_mem]

omit [DecidableEq V] in
theorem nonempty_info (F : CNF V) :
    (nonemptyClauses F).size = F.size ∧ (nonemptyClauses F).length ≤ F.size := by
  unfold nonemptyClauses CNF.size
  induction F with
  | nil => simp
  | cons C F ih =>
    cases C <;> simp only [List.filter_cons,List.isEmpty_nil,List.isEmpty_cons,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,
      List.map_cons,List.length_nil,List.length_cons,List.sum_cons] <;> omega

theorem squash_info (F : CNF V) : (squash F).size = F.size ∧ (squash F).length ≤ F.size + 1 := by
  obtain ⟨eq,le⟩ := nonempty_info F
  unfold squash
  split
  · rw [List.length_cons]
    exact ⟨by simpa [CNF.size] using eq,Nat.succ_le_succ le⟩
  · exact ⟨eq,le.trans (Nat.le_succ _)⟩

theorem compact_size (F : CNF V) : (compact F).size = F.size :=
  (numbered_size _).trans (squash_info F).1

#print axioms numbered_time
#print axioms dense
#print axioms numbered_sat
#print axioms compact_time
#print axioms compact_size
#print axioms compact_width
#print axioms compact_sat
end DenseCNF.InputNames
end

/-! Exact bit cost of normalizing a CNF before applying the reduction. -/

noncomputable section
namespace DenseCNF.InputNames
open Complexity ProofSystems

variable {V : Type}

/-- Unary identifiers occupy two bits per increment. A literal together
with the list cell that holds it costs at most six additional bits. -/
theorem clause_cost (C : Clause ℕ) :
    (enc C).size + 2 * (C.filter fun l => !l.2).length =
      2 * (C.map Prod.fst).sum + 6 * C.length + 1 := by
  induction C with
  | nil => rfl
  | cons l C ih =>
    have cost : (enc l).size = 2*l.1 + 1 + (enc l.2).size + 1 := by
      change (enc l.1).size + (enc l.2).size + 1 = _
      rw [size_enc_nat]
    rw [size_enc_cons, cost, List.map_cons, List.sum_cons, List.length_cons]
    rcases l with ⟨x,(_|_)⟩
    · simp only [List.filter_cons, Bool.not_false, ite_true, List.length_cons,
        show (enc false).size = 1 by rfl]
      omega
    · simp only [List.filter_cons, Bool.not_true, Bool.false_eq_true, ite_false,
        show (enc true).size = 3 by rfl]
      omega

theorem cnf_cost (F : CNF ℕ) :
    codeLength F + 2 * (F.flatten.filter fun l => !l.2).length =
      2 * (names F).sum + 6 * F.size + 2 * F.length + 1 := by
  rw [codeLength_eq]
  unfold names CNF.size
  induction F with
  | nil => rfl
  | cons C F ih =>
    rw [size_enc_cons, List.flatten_cons, List.filter_append, List.length_append, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, List.length_cons]
    have := clause_cost C
    omega

/-- List of ranks against the last-occurrence dictionary. -/
def ranks [DecidableEq V] (xs : List V) : List ℕ := xs.map xs.dedup.idxOf

variable [DecidableEq V]

theorem fresh {x : V} {xs : List V} (h : x ∉ xs) :
    (ranks (x :: xs)).sum = (ranks xs).sum + xs.length := by
  have maps : xs.map (x :: xs.dedup).idxOf = (ranks xs).map Nat.succ := by
    rw [ranks, List.map_map]
    apply List.map_congr_left
    intro y hy
    exact List.idxOf_cons_ne _ (fun eq => h (eq.symm ▸ hy))
  have succ (l : List ℕ) : (l.map Nat.succ).sum = l.sum + l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, ih]
      omega
  unfold ranks at *
  rw [List.dedup_cons_of_notMem h, List.map_cons, List.idxOf_cons_self,
    List.sum_cons,zero_add,maps,succ,List.length_map]

/-- Doubling avoids a rounded triangular-number division. -/
theorem rank_cost (xs : List V) :
    2*(ranks xs).sum + xs.length ≤ xs.length^2 := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.length_cons, show (xs.length + 1)^2 = xs.length^2 + 2*xs.length + 1 by ring]
    by_cases h : x ∈ xs
    · have lt : xs.dedup.idxOf x < xs.length :=
        (List.idxOf_lt_length_of_mem (List.mem_dedup.mpr h)).trans_le
          (List.dedup_sublist xs).length_le
      have eq : (ranks (x :: xs)).sum = xs.dedup.idxOf x + (ranks xs).sum := by
        rw [ranks, List.dedup_cons_of_mem h, List.map_cons, List.sum_cons]
        rfl
      rw [eq]
      omega
    · rw [fresh h]
      omega

theorem rank_tight (xs : List V) (nd : xs.Nodup) :
    2*(ranks xs).sum + xs.length = xs.length^2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp nd
    rw [List.length_cons, show (xs.length + 1)^2 = xs.length^2 + 2*xs.length + 1 by ring, fresh hx]
    have := ih hxs
    omega

theorem numbered_bits (F : CNF V) :
    codeLength (numbered F) ≤ F.size^2 + 5*F.size + 2*F.length + 1 := by
  have enc := cnf_cost (numbered F)
  have len : (numbered F).length = F.length := List.length_map _
  have ranks_eq : names (numbered F) = ranks (names F) := renamed_names F
  rw [numbered_size, ranks_eq, len] at enc
  have h := rank_cost (names F)
  rw [names_length] at h
  omega

/-- After collapsing all empty clauses to at most one, no term involving
the original number of clauses or the original names is needed. -/
theorem compact_bits (F : CNF V) :
    codeLength (compact F) ≤ F.size^2 + 7*F.size + 3 := by
  have := numbered_bits (squash F)
  obtain ⟨eq,le⟩ := squash_info F
  rw [eq] at this
  unfold compact
  omega

/-- One empty clause and one positive unit clause per distinct variable
attain the compact bound exactly, at every literal count including zero. -/
def extremal (n : ℕ) : CNF ℕ := [] :: (List.range n).map (fun i => [(i,true)])

theorem extremal_shape (n : ℕ) :
    (extremal n).size = n ∧ (extremal n).length = n+1 ∧
    names (extremal n) = List.range n ∧ squash (extremal n) = extremal n := by
  have flat (l : List ℕ) :
      (l.map (fun i => [(i,true)])).flatten.map Prod.fst = l := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih]
  have keep (l : List ℕ) :
      nonemptyClauses (l.map (fun i => [(i,true)])) = l.map (fun i => [(i,true)]) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      unfold nonemptyClauses at *
      simp [ih]
  have vars : names (extremal n) = List.range n := by
    unfold names extremal
    rw [List.flatten_cons,List.nil_append,flat]
  refine ⟨by rw [← names_length, vars, List.length_range], by simp [extremal], vars, ?_⟩
  rw [squash, if_pos (show [] ∈ extremal n from List.mem_cons_self)]
  exact congrArg ([] :: ·) (keep (List.range n))

theorem compact_tight (n : ℕ) :
    (extremal n).size = n ∧ codeLength (compact (extremal n)) = n^2 + 7*n + 3 := by
  obtain ⟨size,len,vars,unchanged⟩ := extremal_shape n
  have pos : ((numbered (extremal n)).flatten.filter fun l => !l.2) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro l hl
    obtain ⟨D,hD,hl⟩ := List.mem_flatten.mp hl
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hD
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    rcases List.mem_cons.mp hC with rfl | h
    · contradiction
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      have he : v = (i,true) := List.mem_singleton.mp hv
      subst v
      simp
  have eq := cnf_cost (numbered (extremal n))
  have ren : names (numbered (extremal n)) = ranks (names (extremal n)) := renamed_names _
  have hs := rank_tight (List.range n) List.nodup_range
  rw [List.length_range] at hs
  rw [pos, List.length_nil, ren, vars, numbered_size, size,
    show (numbered (extremal n)).length = (extremal n).length by exact List.length_map _, len] at eq
  rw [compact,unchanged]
  exact ⟨size,by omega⟩

section Deadline
variable {V W : Type} [Coded V] [DecidableEq V] [Coded W]

/-- The preprocessing stage must pay for seeing the names. The second stage
can be timed solely from the literal count, even if the original tape included
arbitrarily many empty clauses. -/
theorem composed {r : CNF ℕ → CNF W} (hr : PolyTime r) :
    PolyTime (fun F : CNF V => r (compact F)) :=
  (hr.call compact_time.ptime).polyTime

/-- A single exponent works for every choice of input alphabet. -/
theorem downstream {r : CNF ℕ → CNF W} (hr : PolyTime r) :
    ∃ (M : TuringMachine) (e : ℕ), ∀ (U : Type) [DecidableEq U] (F : CNF U),
      M.Outputs (encode (compact F)) (encode (r (compact F))) ((F.size^2 + 7*F.size + 4)^e) ∧
      codeLength (r (compact F)) ≤ (F.size^2 + 7*F.size + 4)^e := by
  obtain ⟨M,e,run⟩ := hr
  refine ⟨M,e,fun U _ F => ?_⟩
  have bound : (codeLength (compact F) + 1)^e ≤ (F.size^2 + 7*F.size + 4)^e :=
    Nat.pow_le_pow_left (by have := compact_bits F; omega) _
  have h := (run (compact F)).mono bound
  exact ⟨h,h.length_le⟩

end Deadline

#print axioms composed
#print axioms downstream
#print axioms numbered_bits
#print axioms compact_bits
#print axioms compact_tight
end DenseCNF.InputNames
end

/-!
# Independence of the numerical labels

Renaming variables by any injection leaves the preprocessed formula
literally identical. The conclusion covers every subsequent deterministic
function, including a reduction that returns a very large formula.
-/
noncomputable section
namespace DenseCNF.InputNames
open Complexity ProofSystems

variable {U V : Type} [DecidableEq U] [DecidableEq V]

def relabel (f : V → U) (F : CNF V) : CNF U :=
  F.map fun C => C.map fun l => (f l.1, l.2)

theorem index_relabel {f : V → U} (hf : Function.Injective f) (x : V) (xs : List V) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons]
    by_cases h : y = x
    · subst y
      rw [List.idxOf_cons_self, List.idxOf_cons_self]
    · rw [List.idxOf_cons_ne _ (hf.ne h), List.idxOf_cons_ne _ h, ih]

theorem numbered_relabel {f : V → U} (hf : Function.Injective f) (F : CNF V) :
    numbered (relabel f F) = numbered F := by
  have vars : names (relabel f F) = (names F).map f := by
    simp [names,relabel,Function.comp_def]
  have dic : dictionary (relabel f F) = (dictionary F).map f := by
    rw [dictionary,vars,List.dedup_map_of_injective hf,dictionary]
  rw [numbered, dic, numbered]
  simp only [relabel,List.map_map,Function.comp_def,index_relabel hf]

theorem squash_relabel (f : V → U) (F : CNF V) :
    squash (relabel f F) = relabel f (squash F) := by
  have h : [] ∈ relabel f F ↔ [] ∈ F := by simp [relabel]
  have eq : nonemptyClauses (relabel f F) = relabel f (nonemptyClauses F) := by
    simp [nonemptyClauses, relabel, List.filter_map, Function.comp_def]
  rw [squash,squash,eq,if_congr h rfl rfl]
  split <;> rfl

theorem compact_relabel {f : V → U} (hf : Function.Injective f) (F : CNF V) :
    compact (relabel f F) = compact F := by
  rw [compact, squash_relabel, numbered_relabel hf, compact]

/-- One more than the literal count suffices as the number of
variables and as the capacity of the clause table. -/
theorem compact_layout (F : CNF V) :
    (compact F).length ≤ F.size + 1 ∧ ∀ C ∈ compact F, ∀ l ∈ C, l.1 < F.size := by
  constructor
  · rw [compact,numbered,List.length_map]
    exact (squash_info F).2
  · intro C hC l hl
    have hi : l.1 ∈ names (numbered (squash F)) :=
      List.mem_map_of_mem (List.mem_flatten_of_mem hC hl)
    have lt := (dense _ _).1 hi
    have bound : (dictionary (squash F)).length ≤ F.size := by
      have sub := (List.dedup_sublist (names (squash F))).length_le
      rw [names_length,(squash_info F).1] at sub
      exact sub
    exact lt.trans_le bound

theorem binary_time : PolyTime (compact (V := Binary ℕ)) := compact_time

theorem binary_same (F : CNF ℕ) : compact (relabel Binary.mk F) = compact F :=
  compact_relabel (fun _ _ h => Binary.mk.inj h) F

/-- The three-name family in the original audit, with the largest number
chosen to be 2³¹. The downstream formula is identical after replacing this
number by 2. These examples use the actual shared code length function. -/
def demo (i : ℕ) : CNF ℕ := [[(0,true),(1,true),(i,true)]]

def allSigns (i : ℕ) : CNF ℕ :=
  [false, true].flatMap fun a => [false, true].flatMap fun b =>
    [false, true].map fun c => [(0,a),(1,b),(i,c)]

theorem demo_actual :
    codeLength (relabel Binary.mk (demo (2^31))) = 93 ∧
    compact (relabel Binary.mk (demo (2^31))) = demo 2 ∧
    codeLength (compact (relabel Binary.mk (demo (2^31)))) = 27 := by
  rw [binary_same]
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem allSigns_actual :
    codeLength (relabel Binary.mk (allSigns (2^31))) = 713 ∧
    compact (relabel Binary.mk (allSigns (2^31))) = allSigns 2 ∧
    codeLength (compact (relabel Binary.mk (allSigns (2^31)))) = 185 := by
  rw [binary_same]
  decide +kernel

#print axioms compact_relabel
#print axioms compact_layout
#print axioms binary_time
#print axioms binary_same
#print axioms demo_actual
#print axioms allSigns_actual
end DenseCNF.InputNames
end

/-!
# An optimal worst-case unary bound

The witness from `compact_tight` forces the same cost for *every* renaming
that preserves distinctness of the variables it actually uses. The result
concerns renamings, with signs and clauses held fixed. A transformation that
solves or simplifies the formula falls outside this comparison.
-/
noncomputable section
namespace DenseCNF.InputNames
open Complexity ProofSystems

private theorem decreasing (xs : List ℕ) (nd : xs.Nodup) (ord : xs.Pairwise (· ≥ ·)) :
    xs.length^2 ≤ 2*xs.sum + xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨larger,ord⟩ := List.pairwise_cons.mp ord
    have le : xs.length ≤ x := by
      rw [← List.length_range (n := x)]
      apply nd.length_le_of_subset
      intro i hi
      apply List.mem_range.mpr
      have : i ≠ x := fun eq => fresh (eq ▸ hi)
      exact lt_of_le_of_ne (larger i hi) this
    have := ih nd ord
    rw [List.length_cons,List.sum_cons,
      show (xs.length+1)^2 = xs.length^2+2*xs.length+1 by ring]
    omega

theorem minimum_rank_sum (xs : List ℕ) (nd : xs.Nodup) :
    xs.length^2 ≤ 2*xs.sum + xs.length := by
  have perm := List.perm_insertionSort (· ≥ ·) xs
  rw [← perm.length_eq, ← perm.sum_eq]
  exact decreasing _ (perm.nodup_iff.2 nd) (List.pairwise_insertionSort _ _)

/-- No injective reassignment of the variables of this shape improves the
worst-case upper bound, even if the reassignment can depend on the formula. -/
theorem minimax (n : ℕ) (f : ℕ → ℕ)
    (distinct : ∀ i < n, ∀ j < n, f i = f j → i = j) :
    n^2 + 7*n + 3 ≤ codeLength (relabel f (extremal n)) := by
  have vars : names (relabel f (extremal n)) = (List.range n).map f := by
    have : names (relabel f (extremal n)) = (names (extremal n)).map f := by
      simp [names,relabel,Function.comp_def]
    rw [this,(extremal_shape n).2.2.1]
  have nd : ((List.range n).map f).Nodup := List.nodup_range.map_on
    fun i hi j hj => distinct i (List.mem_range.mp hi) j (List.mem_range.mp hj)
  have cost := minimum_rank_sum _ nd
  rw [List.length_map,List.length_range] at cost
  have len : (relabel f (extremal n)).length = n + 1 := by simp [relabel,extremal]
  have size : (relabel f (extremal n)).size = n := by
    rw [← names_length,vars,List.length_map,List.length_range]
  have positive : ((relabel f (extremal n)).flatten.filter fun l => !l.2) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro l hl
    obtain ⟨D,hD,hl⟩ := List.mem_flatten.mp hl
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hD
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    rcases List.mem_cons.mp hC with rfl | h
    · contradiction
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      have eq : v = (i,true) := List.mem_singleton.mp hv
      subst v
      simp
  have exact_cost := cnf_cost (relabel f (extremal n))
  rw [positive,List.length_nil,vars,size,len] at exact_cost
  omega

#print axioms minimum_rank_sum
#print axioms minimax
end DenseCNF.InputNames
end
