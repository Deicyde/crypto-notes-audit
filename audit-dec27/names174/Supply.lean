import Relabel

namespace Names174
open ProofSystems
variable {A B : Type}

/-- Positive copies at the end raise the occurrence count with one fixed variable. -/
def probe (a : A) (m : Nat) : CNF A :=
  [(a,false)] :: [(a,true)] :: List.replicate m [(a,true)]

theorem probe_spec (a : A) (m : Nat) :
    (probe a m).WidthAtMost 3 ∧ ¬(probe a m).Satisfiable ∧ (probe a m).size = m + 2 := by
  refine ⟨?_,?_,?_⟩
  · intro C hC
    simp [probe] at hC
    rcases hC with rfl | rfl | ⟨_,rfl⟩ <;> simp
  · rintro ⟨x,h⟩
    have no := h _ (.head _)
    have yes := h _ (.tail _ (.head _))
    simp [Clause.Holds] at no yes
    simp_all
  · have step : CNF.size (List.replicate m [(a,true)]) = m := by
      induction m with
      | zero => rfl
      | succ i ih =>
        rw [List.replicate_succ]
        unfold CNF.size at *
        simp only [List.map_cons,List.sum_cons, List.length_cons,List.length_nil,ih]
        omega
    unfold CNF.size at step
    simp only [probe,CNF.size,List.map_cons,List.sum_cons,List.length_cons,List.length_nil,step]
    omega

/-- Keep last occurrences, comparing just for equality. -/
def unique [DecidableEq A] : List A → List A
  | [] => []
  | x :: xs => if x ∈ xs then unique xs else x :: unique xs

theorem mem_unique [DecidableEq A] (x : A) (xs : List A) : x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
    by_cases h : y ∈ ys
    · simp [unique,h,ih]
      grind
    · simp [unique,h,ih]

theorem nodup_unique [DecidableEq A] (xs : List A) : (unique xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    by_cases h : x ∈ xs <;> simp [unique,h,ih,mem_unique]

variable [DecidableEq B]

def used (G : CNF B) := unique (vars G)

theorem small_refutation {G : CNF B} (unsat : ¬G.Satisfiable) :
    ∃ T, ParityResolution.Refutation G.toLinear T ∧ T.length < 2^((used G).length+1) := by
  obtain ⟨R,r,few⟩ := Resolution.exists_refutation_length_lt unsat (nodup_unique (vars G))
    (fun C hc l hl => (mem_unique _ _).mpr (List.mem_map_of_mem (List.mem_flatten_of_mem hc hl)))
  obtain ⟨T,t,len⟩ := r.toLinear
  exact ⟨T,t,by rwa [len,Nat.pow_succ,Nat.mul_comm,used]⟩

/-- This is the integer consequence of the real lower bound used below. -/
def Consequence (hard : Nat → Nat → Prop) : Prop :=
  ∀ d n s : Nat, d^100 ≤ n → hard n s → 2^d ≤ s

theorem needed {G : CNF B} {hard easy : Nat → Nat → Prop} {d : Nat} {F : CNF A}
    (gap : Consequence hard) (h : Contract F G easy hard)
    (no : ¬F.Satisfiable) (large : d^100 ≤ F.size) : d ≤ (used G).length := by
  obtain ⟨le,unsat,_,long⟩ := h
  obtain ⟨T,t,lt⟩ := small_refutation unsat
  have exp := Nat.lt_of_le_of_lt (gap d _ _ (Nat.le_trans large le) (long no T t)) lt
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp exp)

/-- The extraction is a concrete function of the output, independent of
any witness to hardness or a proof of unsatisfiability. -/
def extract (G : CNF B) (d : Nat) := (used G).take d

theorem extract_spec {reduce : CNF A → CNF B} {easy hard : Nat → Nat → Prop}
    (gap : Consequence hard)
    (h : ∀ F, F.WidthAtMost 3 → Contract F (reduce F) easy hard) (a : A) (d : Nat) :
    let G := reduce (probe a (d^100))
    (extract G d).Nodup ∧ (extract G d).length = d ∧ extract G d ⊆ vars G := by
  let G := reduce (probe a (d^100))
  obtain ⟨width,no,size⟩ := probe_spec a (d^100)
  have count : d ≤ (used G).length :=
    needed gap (h _ width) no (by rw [size]; exact Nat.le_add_right _ _)
  refine ⟨(nodup_unique (vars G)).sublist (List.take_sublist _ _),
    (List.length_take.trans (Nat.min_eq_left count)),?_⟩
  intro y hy
  exact (mem_unique _ _).mp (List.take_subset d (used G) hy)

end Names174
#print axioms Names174.probe_spec
#print axioms Names174.mem_unique
#print axioms Names174.nodup_unique
#print axioms ProofSystems.Resolution.exists_refutation_length_lt
#print axioms ProofSystems.Resolution.Refutation.toLinear
#print axioms Names174.small_refutation
#print axioms Names174.needed
#print axioms Names174.extract_spec
