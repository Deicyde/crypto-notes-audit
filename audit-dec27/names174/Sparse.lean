import Supply
import Tape

namespace Names174
open ProofSystems Complexity

theorem cons_bits {A : Type} [Coded A] (x : A) (l : List A) :
    codeLength (x :: l) = codeLength x + codeLength l + 1 :=
  congrArg (· + 1) List.length_append

theorem pair_bits {A B : Type} [Coded A] [Coded B] (a : A) (b : B) :
    codeLength (a,b) = codeLength a + codeLength b + 1 :=
  congrArg (· + 1) List.length_append

theorem nil_bits {A : Type} [Coded A] : codeLength ([] : List A) = 1 := rfl

theorem unary_bits (v : Nat) : codeLength v = 2*v + 1 := by
  induction v with
  | zero => rfl
  | succ v ih =>
    have step : codeLength (v+1) = codeLength v + 2 := by
      change (Tree.ofList (List.replicate (v+1) .nil)).word.length =
        (Tree.ofList (List.replicate v .nil)).word.length + 2
      rw [List.replicate_succ]
      rfl
    omega

theorem probe_bits (m : Nat) : codeLength (probe 0 m) = 8*m + 15 := by
  have cost : codeLength (List.replicate m [(0,true)]) = 8*m + 1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ,cons_bits,ih,show codeLength [(0,true)] = 7 from rfl]
      omega
  rw [probe,cons_bits,cons_bits [(0,true)],cost,show codeLength [(0,false)] = 5 from rfl,
      show codeLength [(0,true)] = 7 from rfl]
  omega

theorem part_bits {A : Type} [Coded A] {x : A} {l : List A} (mem : x ∈ l) :
    codeLength x ≤ codeLength l := by
  induction l with
  | nil => simp at mem
  | cons y l ih =>
    rw [cons_bits]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · have := ih h
      omega

theorem var_bits {F : CNF Nat} {v : Nat} (mem : v ∈ used F) : 2*v + 1 ≤ codeLength F := by
  obtain ⟨⟨x,b⟩,hl,rfl⟩ := List.mem_map.mp ((mem_unique v (vars F)).mp mem)
  obtain ⟨C,hc,hlit⟩ := List.mem_flatten.mp hl
  have le := Nat.le_trans (part_bits hlit) (part_bits hc)
  rw [pair_bits,unary_bits] at le
  change 2*x + 1 ≤ _
  omega

/-- Only the output predicate changes. The numbers are still unary naturals. -/
def Sparse (F : CNF Nat) := ∀ v ∈ vars F, ∃ i : Nat, v = 2^i

theorem power_bits {F : CNF Nat} (sparse : Sparse F) :
    2^(used F).length ≤ codeLength F := by
  let q := (used F).length
  by_cases empty : q = 0
  · change 2^q ≤ _
    rw [empty,Nat.pow_zero]
    cases F with
    | nil => exact Nat.le_refl 1
    | cons C Cs => rw [cons_bits]; omega
  apply Nat.le_of_not_lt
  intro small
  have sub : used F ⊆ (List.range (q-1)).map (fun i : Nat => 2^i) := by
    intro v hv
    obtain ⟨i,rfl⟩ := sparse _ ((mem_unique _ _).mp hv)
    have bound := var_bits hv
    have lt : 2^(i+1) < 2^q := by
      rw [Nat.pow_succ]
      change codeLength F < 2^q at small
      omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  have impossible := (nodup_unique (vars F)).length_le_of_subset sub
  rw [List.length_map,List.length_range] at impossible
  change q ≤ q-1 at impossible
  omega

theorem sparse_proof {F : CNF Nat} (sparse : Sparse F) (no : ¬F.Satisfiable) :
    ∃ R, ParityResolution.Refutation F.toLinear R ∧ R.length < 2 * codeLength F := by
  obtain ⟨R,r,lt⟩ := small_refutation no
  rw [Nat.pow_succ] at lt
  have := power_bits sparse
  exact ⟨R,r,by omega⟩

theorem cost_forced {reduce : CNF Nat → CNF Nat} {easy hard : Nat → Nat → Prop}
    (gap : Consequence hard)
    (h : ∀ F, F.WidthAtMost 3 → Contract F (reduce F) easy hard)
    (s : ∀ F, F.WidthAtMost 3 → Sparse (reduce F)) (d : Nat) :
    let F := probe 0 (d^100)
    codeLength F = 8*d^100+15 ∧ 2^d ≤ codeLength (reduce F) := by
  obtain ⟨width,no,size⟩ := probe_spec 0 (d^100)
  have count := needed (d := d) gap (h _ width) no (by rw [size]; omega)
  exact ⟨probe_bits _, Nat.le_trans (Nat.pow_le_pow_right (by decide) count) (power_bits (s _ width))⟩

end Names174

#print axioms Names174.cons_bits
#print axioms Names174.pair_bits
#print axioms Names174.nil_bits
#print axioms Names174.unary_bits
#print axioms Names174.probe_bits
#print axioms Names174.part_bits
#print axioms Names174.var_bits
#print axioms Names174.power_bits
#print axioms Names174.sparse_proof
#print axioms Names174.cost_forced
