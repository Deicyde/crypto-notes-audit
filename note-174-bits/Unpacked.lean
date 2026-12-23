import Names
import DenseCNF.ProofSearch.Reduction

/-!
# No change of output names repairs the unnormalized map

This uses the actual reduction and binary coding from the shared library.
Even agreement only on the output *literal count*, only for satisfiable
proper 3-CNFs, is too strong for a polynomial-time map on binary inputs.
The same impossibility holds on the unsatisfiable side alone.
-/
noncomputable section
namespace DenseCNF.Search
open Complexity ProofSystems DenseCNF.InputNames

/-- Change the input representation and leave the numerical names unchanged. -/
def unpacked (n₀ : ℕ) (F : CNF (Binary ℕ)) : CNF ℕ := reduce n₀ (relabel Binary.val F)

theorem unpacked_mk (n₀ : ℕ) (F : CNF ℕ) :
    unpacked n₀ (relabel Binary.mk F) = reduce n₀ F := by
  simp [unpacked,relabel,Function.comp_def]

theorem name_lower (n₀ r : ℕ) (F : CNF ℕ) (large : 2^r ∈ names F) :
    2^(8*r+10) ≤ (reduce n₀ F).size := by
  let n := depth n₀ F
  let l := addressLength n
  have big : 2^r ≤ n := by
    have sum := List.le_sum_of_mem large
    change 2^r ≤ n₀ + F.size + F.length + (names F).sum + 1
    omega
  have slots : 2^(2+r*3) ≤ 2^l := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left big 3)).trans (le_two_pow_addressLength n)
  have level : 2^(r+(2+r*3)) ≤ n * 2^l := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul big slots
  calc
    2^(8*r+10) = 2^6 * (2^(r+(2+r*3)))^2 := by
      rw [← Nat.pow_mul, ← Nat.pow_add, show 8*r+10 = 6+(r+(2+r*3))*2 by omega]
    _ ≤ 64 * (n * 2^l)^2 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left level 2)
    _ ≤ 64 * (n * 2^l)^2 * (l+6) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ _ := by rw [reduce,size_rename,size_formula]; exact Nat.le_add_right _ _

set_option exponentiation.threshold 300 in
theorem original_examples (n₀ : ℕ) :
    codeLength (relabel Binary.mk (demo (2^31))) = 93 ∧
    2^258 ≤ (unpacked n₀ (relabel Binary.mk (demo (2^31)))).size ∧
    codeLength (relabel Binary.mk (allSigns (2^31))) = 713 ∧
    2^258 ≤ (unpacked n₀ (relabel Binary.mk (allSigns (2^31)))).size := by
  rw [unpacked_mk,unpacked_mk]
  exact ⟨demo_actual.1,name_lower n₀ 31 _ (by decide +kernel),
    allSigns_actual.1,name_lower n₀ 31 _ (by decide +kernel)⟩

theorem literal_bits {V : Type} [Coded V] (F : CNF V) : F.size ≤ codeLength F := by
  rw [codeLength_eq]
  induction F with
  | nil => exact Nat.zero_le _
  | cons C F ih =>
    rw [size_enc_cons,show CNF.size (C::F) = C.length + CNF.size F by simp [CNF.size]]
    have := length_lt_size_enc C
    omega

private theorem sq (k : ℕ) (h : 4 ≤ k) : k*k ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h3 : k = 3
    · subst k; decide +kernel
    have hk : 4 ≤ k := by omega
    specialize ih hk
    have p := Nat.mul_le_mul_right k hk
    rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
    omega

def pattern (yes : Bool) (i : ℕ) : CNF ℕ := if yes then demo i else allSigns i

def raw (yes : Bool) (r : ℕ) : CNF (Binary ℕ) := relabel Binary.mk (pattern yes (2^r))

theorem signs_false (i : ℕ) : ¬(allSigns i).Satisfiable := by
  rintro ⟨x,h⟩
  have both (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  let C : Clause ℕ := [(0,!x 0),(1,!x 1),(i,!x i)]
  have mem : C ∈ allSigns i := by
    exact List.mem_flatMap.mpr ⟨_,both (!x 0),List.mem_flatMap.mpr
      ⟨_,both (!x 1),List.mem_map.mpr ⟨_,both (!x i),rfl⟩⟩⟩
  have := h C mem
  simp [C,Clause.Holds] at this

theorem raw_sat (yes : Bool) (r : ℕ) : (raw yes r).Satisfiable ↔ yes = true := by
  rw [raw, ← compact_sat, binary_same, compact_sat]
  cases yes
  · simp [pattern,signs_false]
  · exact ⟨fun _ => rfl,fun _ => ⟨fun _ => true,by simp [CNF.Holds,Clause.Holds,pattern,demo]⟩⟩

theorem raw_shape (yes : Bool) (r : ℕ) (hr : 1 ≤ r) :
    (raw yes r).size = (if yes then 3 else 24) ∧
    ∀ C ∈ raw yes r, C.length = 3 ∧ (C.map Prod.fst).Nodup := by
  have pos : 1 < 2^r := Nat.lt_of_le_of_lt hr Nat.lt_two_pow_self
  refine ⟨by cases yes <;> rfl, ?_⟩
  cases yes <;> simp [raw,pattern,demo,allSigns,relabel,
    show 0 ≠ 2^r by omega, show 1 ≠ 2^r by omega]

/-- All numeric blow-up disappears at the input of the second stage. -/
theorem raw_same (yes : Bool) (r : ℕ) (hr : 1 ≤ r) :
    compact (raw yes r) = pattern yes 2 := by
  have pos : 1 < 2^r := Nat.lt_of_le_of_lt hr Nat.lt_two_pow_self
  let f := Equiv.swap (2:ℕ) (2^r)
  have zero : f 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by omega)
  have one : f 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by omega)
  have two : f 2 = 2^r := Equiv.swap_apply_left _ _
  have eq : relabel f (pattern yes 2) = pattern yes (2^r) := by
    cases yes <;> simp [relabel,pattern,demo,allSigns,zero,one,two]
  rw [raw,binary_same,← eq,compact_relabel f.injective]
  cases yes <;> decide +kernel

theorem raw_lower (n₀ : ℕ) (yes : Bool) (r : ℕ) :
    2^(8*r+10) ≤ (unpacked n₀ (raw yes r)).size := by
  rw [raw,unpacked_mk]
  exact name_lower n₀ r _ (by cases yes <;> simp [pattern,names,demo,allSigns])

theorem raw_bits (yes : Bool) (r : ℕ) : codeLength (raw yes r) ≤ 32*r+241 := by
  have name : (enc (Binary.mk (2^r : ℕ))).size ≤ 4*(r+1)+1 := by
    let i : ℕ := 2^r
    change (enc ((List.range (i.log2+1)).map i.testBit)).size ≤ _
    have small : ∀ b ∈ (List.range (i.log2+1)).map i.testBit, (enc b).size ≤ 3 := by
      rintro (_|_) _ <;> decide +kernel
    apply (size_enc_list_le small).trans
    rw [List.length_map,List.length_range,show i.log2 = r by exact Nat.log2_two_pow]
    omega
  have pair (x : ℕ) (b : Bool) :
      (enc (Binary.mk x,b)).size = (enc (Binary.mk x)).size + (enc b).size + 1 := rfl
  have nil (V : Type) [Coded V] : (enc ([] : List V)).size = 1 := rfl
  have signed (b : Bool) : (enc b).size ≤ 3 := by cases b <;> decide +kernel
  have row (a b c : Bool) :
      (enc [(Binary.mk (0:ℕ),a),(Binary.mk (1:ℕ),b),(Binary.mk (2^r:ℕ),c)]).size ≤ 4*r+29 := by
    simp only [size_enc_cons,pair,nil,
      show (enc (Binary.mk (0:ℕ))).size = 3 by decide +kernel,
      show (enc (Binary.mk (1:ℕ))).size = 5 by decide +kernel]
    have := signed a
    have := signed b
    have := signed c
    omega
  have rows : ∀ C ∈ raw yes r, (enc C).size ≤ 4*r+29 := by
    intro C hC
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
    cases yes
    · change D ∈ allSigns (2^r) at hD
      obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hD
      obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
      exact row a b c
    · change D ∈ demo (2^r) at hD
      obtain rfl := List.mem_singleton.mp hD
      exact row true true true
  have count : (raw yes r).length ≤ 8 := by cases yes <;> simp [raw,pattern,demo,allSigns,relabel]
  rw [codeLength_eq]
  refine (size_enc_list_le rows).trans ((Nat.succ_le_succ (Nat.mul_le_mul_right _ count)).trans ?_)
  omega

theorem unbounded (n₀ : ℕ) (yes : Bool) (B : ℕ → ℕ) :
    ∃ r ≥ 1, B (raw yes r).size < (unpacked n₀ (raw yes r)).size := by
  let r := B (if yes then 3 else 24) + 1
  have pos : 1 ≤ r := Nat.succ_pos _
  refine ⟨r,pos,?_⟩
  rw [(raw_shape yes r pos).1]
  have le : B (if yes then 3 else 24) ≤ 8*r+10 := by unfold r; omega
  exact (Nat.lt_of_le_of_lt le Nat.lt_two_pow_self).trans_le (raw_lower n₀ yes r)

set_option maxHeartbeats 800000 in
theorem dominant (n₀ : ℕ) (yes : Bool) (c r₀ : ℕ) :
    ∃ r > r₀, (codeLength (raw yes r)+1)^c < (unpacked n₀ (raw yes r)).size := by
  let k := c+r₀+9
  have large : 9 ≤ k := by unfold k; omega
  have hc : c ≤ k := by unfold k; omega
  have pos : 0 < 2^k := Nat.two_pow_pos k
  refine ⟨2^k,Nat.lt_of_le_of_lt (show r₀ ≤ k by unfold k; omega) Nat.lt_two_pow_self,?_⟩
  have short : codeLength (raw yes (2^k))+1 ≤ 2^(k+9) := by
    have := raw_bits yes (2^k)
    rw [Nat.pow_add 2 k 9, show (2:ℕ)^9 = 512 by decide]
    omega
  have scale := Nat.mul_le_mul (show k+9 ≤ k+k by omega) hc
  rw [Nat.add_mul k k k] at scale
  have bound : (k+9)*c < 8*(2^k)+10 := by
    have := sq k (by omega)
    omega
  refine (Nat.pow_le_pow_left short c).trans_lt ?_
  rw [← Nat.pow_mul]
  exact (Nat.pow_lt_pow_right (by decide) bound).trans_le (raw_lower n₀ yes _)

/-- Even the complete output tape of *any* polynomial-time function,
together with the input tape, falls short by every fixed polynomial.
This includes compact output formats, and allows an arbitrary coded
result type. No assumption of correctness for the competing map is needed. -/
theorem separation {W : Type} [Coded W] (n₀ : ℕ) (yes : Bool)
    (r : CNF (Binary ℕ) → W) (fast : PolyTime r) (a b r₀ : ℕ) :
    ∃ j > r₀, (codeLength (raw yes j)+1)^a * (codeLength (r (raw yes j))+1)^b <
      (unpacked n₀ (raw yes j)).size := by
  obtain ⟨M,c,run⟩ := fast
  obtain ⟨j,hj,large⟩ := dominant n₀ yes (a+(c+1)*b) r₀
  refine ⟨j,hj,?_⟩
  let F := raw yes j
  have out : codeLength (r F) ≤ (codeLength F + 1)^c := (run F).length_le
  have aux : codeLength (r F) + 1 ≤ (codeLength F + 1)^(c+1) := by
    rw [Nat.pow_succ,Nat.mul_succ]
    have h : 0 < (codeLength F+1)^c * codeLength F :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (codeLength_pos _)
    omega
  rw [Nat.pow_add,Nat.pow_mul] at large
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aux _)).trans_lt large

/-- The impossibility holds on either side of the promise separately, even
if one is free to change every output variable, all signs, and all clause
boundaries. Only a lower bound on the number of output literals is used. -/
theorem no_branch_match {V : Type} [Coded V] (n₀ : ℕ) (yes : Bool) (r : CNF (Binary ℕ) → CNF V)
    (long : ∀ F : CNF (Binary ℕ), (F.Satisfiable ↔ yes = true) →
      (∀ C ∈ F, C.length = 3 ∧ (C.map Prod.fst).Nodup) →
      (unpacked n₀ F).size ≤ (r F).size) : ¬ PolyTime r := by
  rintro ⟨M,c,run⟩
  obtain ⟨j,hj,too_long⟩ := dominant n₀ yes c 0
  have out := long (raw yes j) (raw_sat yes j) (raw_shape yes j hj).2
  exact (Nat.not_lt_of_ge (out.trans ((literal_bits _).trans (run _).length_le))) too_long

theorem unpacked_slow (n₀ : ℕ) : ¬ PolyTime (unpacked n₀) :=
  no_branch_match n₀ true _ (fun _ _ _ => le_rfl)

theorem compact_fast (n₀ : ℕ) :
    PolyTime (fun F : CNF (Binary ℕ) => reduce n₀ (compact F)) :=
  composed (polyTime_reduce n₀)

#print axioms original_examples
#print axioms raw_sat
#print axioms raw_shape
#print axioms raw_same
#print axioms raw_bits
#print axioms unbounded
#print axioms dominant
#print axioms separation
#print axioms no_branch_match
#print axioms unpacked_slow
#print axioms compact_fast
end DenseCNF.Search
end
