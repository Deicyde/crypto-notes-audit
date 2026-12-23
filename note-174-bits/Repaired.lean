import Names
import BitGap
import DenseCNF.ProofSearch

/-!
# Transferring Theorem 11.7 to arbitrary coded names

One fixed second-stage machine and exponent work for every name type and
every input formula. Only the cost of reading and normalizing the original
tape is charged to its full encoded length. The second stage, including all
output bits, has a deadline depending solely on the number of literals.
-/

noncomputable section
namespace DenseCNF.InputNames
open Complexity ProofSystems

/-- Exact worst case for the original reduction's depth parameter after normalization.
The doubled expression only avoids natural number division. -/
theorem depth_upper {V : Type} [DecidableEq V] (n₀ : ℕ) (F : CNF V) :
    2 * Search.depth n₀ (compact F) ≤ 2*n₀ + F.size^2 + 3*F.size + 4 := by
  obtain ⟨eq,le⟩ := squash_info F
  have len : (compact F).length = (squash F).length := List.length_map _
  have ren : names (compact F) = ranks (names (squash F)) := renamed_names _
  have rank := rank_cost (names (squash F))
  rw [names_length,eq,← ren] at rank
  change 2 * (n₀ + (compact F).size + (compact F).length + (names (compact F)).sum + 1) ≤ _
  rw [len, compact_size]
  omega

theorem depth_tight (n₀ n : ℕ) :
    2 * Search.depth n₀ (compact (extremal n)) = 2*n₀ + n^2 + 3*n + 4 := by
  obtain ⟨size,len,vars,unchanged⟩ := extremal_shape n
  have cl : (compact (extremal n)).length = n+1 := by
    rw [compact, unchanged, numbered, List.length_map, len]
  have ren : names (compact (extremal n)) = ranks (List.range n) := by
    rw [compact,unchanged,renamed_names]
    unfold dictionary ranks
    rw [vars]
  have rank := rank_tight (List.range n) List.nodup_range
  rw [List.length_range] at rank
  change 2 * (n₀ + (compact (extremal n)).size + (compact (extremal n)).length +
      (names (compact (extremal n))).sum + 1) = _
  rw [compact_size,size,cl,ren]
  omega

/-- Specializing U to `Binary ℕ` gives the actual shared binary tape format.
The parameter C and the literal-count deadline exponent e are independent of U. -/
theorem proof_search_for_coded_names :
    ∃ (r : CNF ℕ → CNF ℕ) (C : ℝ) (M : TuringMachine) (e : ℕ),
      ∀ (U : Type) [Coded U] [DecidableEq U],
        PolyTime (fun F : CNF U => r (compact F)) ∧
        ∀ F : CNF U, F.WidthAtMost 3 →
          let Φ := r (compact F)
          let n : ℝ := Φ.size
          M.Outputs (encode (compact F)) (encode Φ) ((F.size^2 + 7*F.size + 4)^e) ∧
          codeLength Φ ≤ (F.size^2 + 7*F.size + 4)^e ∧
          F.size ≤ n ∧ ¬Φ.Satisfiable ∧
          (F.Satisfiable → HasResolutionRefutation Φ (C*n)) ∧
          (¬F.Satisfiable → NeedsSize Φ.toLinear (2 ^ n ^ (1/100 : ℝ))) := by
  obtain ⟨r,C,hr,spec⟩ := DenseCNF.proof_search
  obtain ⟨M,e,works⟩ := downstream hr
  refine ⟨r,C,M,e,fun U _ _ => ⟨composed hr,fun F width => ?_⟩⟩
  obtain ⟨ends,short⟩ := works U F
  have gap := spec (compact F) ((compact_width F 3).2 width)
  rw [compact_size,compact_sat] at gap
  exact ⟨ends,short,gap⟩

#print axioms depth_upper
#print axioms depth_tight
#print axioms proof_search_for_coded_names

end DenseCNF.InputNames
end

/-!
# A variant whose depth is linear in input literals

The original construction adds every numerical name to the depth. We can
instead use one plus the literal count, in addition to the same fixed
threshold. Nothing about the gadget, table, numbering, or proof system changes.
-/
noncomputable section
namespace DenseCNF.Search
open Complexity ProofSystems DenseCNF.InputNames

abbrev linearDepth (n₀ : ℕ) (F : CNF ℕ) := n₀ + F.size + 1

/-- A total map. Its correctness proof uses the preprocessed input. -/
def linearAt (n₀ : ℕ) (F : CNF ℕ) : CNF ℕ :=
  rename number (formula (table (linearDepth n₀ F) (addressLength (linearDepth n₀ F)) F))

theorem time_linearAt (n₀ : ℕ) : PolyTime (linearAt n₀) := by
  have few : PBound enc fun F : CNF ℕ => 2 ^ addressLength (linearDepth n₀ F) :=
    PBound.of_le (PTime.pbound (n := fun F => 8 * linearDepth n₀ F ^ 3) (by polytime))
      fun _ => two_pow_addressLength_le _
  have addresses : Listed enc fun F : CNF ℕ => Address (addressLength (linearDepth n₀ F)) :=
    .words (by polytime) few
  polytime

theorem depth_linear {U : Type} [DecidableEq U] (n₀ : ℕ) (F : CNF U) :
    linearDepth n₀ (compact F) = n₀ + F.size + 1 := by
  rw [linearDepth, compact_size]

/-- The two explicit bounds sandwich the output length between constant
multiples of n⁸ times (addressLength n + 6), with n = n₀ + L + 1. -/
theorem linear_search :
    ∃ n₀ : ℕ, ∀ (U : Type) [Coded U] [DecidableEq U],
      PolyTime (fun F : CNF U => linearAt n₀ (compact F)) ∧
      ∀ F : CNF U, F.WidthAtMost 3 →
        let Φ := linearAt n₀ (compact F)
        let n := linearDepth n₀ (compact F)
        let l := addressLength n
        F.size ≤ Φ.size ∧
        64 * (n * 2 ^ l) ^ 2 * (l + 6) ≤ Φ.size ∧
        Φ.size ≤ (64*n^2+12) * (8*n^3)^2 * (l+6) ∧
        ¬Φ.Satisfiable ∧
        (F.Satisfiable → HasResolutionRefutation Φ (112 * Φ.size)) ∧
        (¬F.Satisfiable → NeedsSize Φ.toLinear (2 ^ (Φ.size : ℝ) ^ (1/100 : ℝ))) := by
  obtain ⟨n₀,large⟩ := exists_large_depth
  refine ⟨n₀,fun U _ _ => ⟨composed (time_linearAt n₀),fun F width => ?_⟩⟩
  let n := linearDepth n₀ (compact F)
  have eq : n = n₀ + F.size + 1 := depth_linear n₀ F
  obtain ⟨few_leaves,exponent⟩ := large n (by omega)
  have room := le_two_pow_addressLength n
  obtain ⟨length,labels⟩ := compact_layout F
  have vars : ∀ C ∈ compact F, ∀ l ∈ C, l.1 < n :=
    fun C hC l hl => (labels C hC l hl).trans_le (by omega)
  have fits : (compact F).length ≤ 2 ^ addressLength n := by
    have := Nat.le_self_pow three_ne_zero n
    omega
  have narrow := (compact_width F 3).2 width
  simp only [linearAt, size_rename, ← compact_sat F, satisfiable_iff_table fits vars]
  refine ⟨?longer, ?lower, ?upper, ?unsatisfiable, fun ⟨a,solution⟩ => ?easy,
    fun no_solution => ?hard⟩
  case longer =>
    calc F.size ≤ n := by omega
      _ ≤ n * 2 ^ addressLength n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      _ ≤ (n * 2 ^ addressLength n) ^ 2 := Nat.le_self_pow two_ne_zero _
      _ ≤ _ := le_size_formula
  case lower =>
    rw [size_formula]
    exact Nat.le_add_right _ _
  case upper =>
    refine (size_formula_le (length_table_le narrow)).trans ?_
    gcongr
    exact two_pow_addressLength_le _
  case unsatisfiable => exact mt (satisfiable_of_rename _) (formula_unsatisfiable few_leaves)
  case easy => exact hasResolutionRefutation_rename _ (short_refutation a (Nat.succ_pos _) solution)
  case hard =>
    refine needsSize_rename _ number_injective ((no_short_refutation (by simpa using no_solution) room).mono ?_)
    grw [size_formula_le (length_table_le narrow), two_pow_addressLength_le]
    · exact Real.rpow_le_rpow_of_exponent_le one_le_two exponent
    all_goals norm_num

#print axioms time_linearAt
#print axioms depth_linear
#print axioms linear_search
end DenseCNF.Search
end

/-!
# Comparing output sizes on ordinary satisfiable 3-CNFs

Both algorithms first run exactly the same normalization. Thus the separation
here is independent of the original variable names and uses no empty clauses.
-/
noncomputable section
namespace DenseCNF.Search
open ProofSystems DenseCNF.InputNames

variable {U : Type} [DecidableEq U]

theorem squash_names (F : CNF U) : names (squash F) = names F := by
  have eq : (nonemptyClauses F).flatten = F.flatten := by
    unfold nonemptyClauses
    induction F with
    | nil => rfl
    | cons C F ih => cases C <;> simp [ih]
  unfold names squash
  split <;> simp [eq]

/-- The old depth is quadratic when each name occurs exactly once. -/
theorem depth_ratio (n₀ k : ℕ) (F : CNF U) (nd : (names F).Nodup)
    (many : 8*k + n₀ + 1 ≤ F.size) :
    2*k*linearDepth n₀ (compact F) ≤ depth n₀ (compact F) := by
  have ren : names (compact F) = ranks (names (squash F)) := renamed_names _
  rw [squash_names] at ren
  have rank := rank_tight _ nd
  rw [names_length,← ren] at rank
  have big : 8*k*F.size ≤ F.size^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have small := Nat.mul_le_mul_left (2*k) (show n₀+F.size+1 ≤ 2*F.size by omega)
  rw [show 2*k*(2*F.size) = 4*k*F.size by ring] at small
  rw [show 8*k*F.size = 2*(4*k*F.size) by ring] at big
  rw [depth_linear]
  change _ ≤ n₀ + (compact F).size + (compact F).length + (names (compact F)).sum + 1
  rw [compact_size]
  omega

private theorem scale_sizes {k m n : ℕ} [NeZero m] (hk : 1 ≤ k) (hn : 2*k*m ≤ n) :
    k^8 * ((64*m^2+12) * (2^addressLength m)^2 * (addressLength m+6)) ≤
      64*(n*2^addressLength n)^2*(addressLength n+6) := by
  have mp : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have mn := (Nat.le_mul_of_pos_left m (show 0 < 2*k by omega)).trans hn
  have logs : addressLength m ≤ addressLength n := by
    unfold addressLength
    exact Nat.add_le_add_right (Nat.log_mono_right (by gcongr)) _
  have addresses : k^3 * 2^addressLength m ≤ 2^addressLength n := by
    calc
      _ ≤ k^3 * (8*m^3) := Nat.mul_le_mul_left _ (two_pow_addressLength_le m)
      _ ≤ 4 * (2*k*m)^3 := by ring_nf; omega
      _ ≤ 4 * n^3 := by gcongr
      _ ≤ _ := le_two_pow_addressLength n
  have coeff : k^2 * (64*m^2+12) ≤ 64*n^2 := by
    calc
      _ ≤ k^2 * (64*m^2 + 12*m^2) := by
        have : 1 ≤ m^2 := Nat.one_le_pow _ _ mp
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ 64 * (2*k*m)^2 := by ring_nf; omega
      _ ≤ _ := by gcongr
  calc
    _ = k^2*(64*m^2+12) * (k^3 * 2^addressLength m)^2 * (addressLength m+6) := by ring
    _ ≤ 64*n^2 * (2^addressLength n)^2 * (addressLength n+6) :=
        Nat.mul_le_mul (Nat.mul_le_mul coeff (Nat.pow_le_pow_left addresses _)) (Nat.add_le_add_right logs _)
    _ = _ := by ring

/-- For every threshold, name type, and desired factor k⁸. -/
theorem output_ratio (n₀ k : ℕ) (hk : 1 ≤ k) (F : CNF U)
    (hw : F.WidthAtMost 3) (nd : (names F).Nodup) (many : 8*k + n₀ + 1 ≤ F.size) :
    k^8 * (linearAt n₀ (compact F)).size ≤ (reduce n₀ (compact F)).size := by
  let m := linearDepth n₀ (compact F)
  have upper := size_formula_le (F := table m (addressLength m) (compact F))
    (length_table_le ((compact_width F 3).2 hw))
  rw [linearAt,reduce,size_rename,size_rename]
  refine (Nat.mul_le_mul_left _ upper).trans ((scale_sizes hk (depth_ratio n₀ k F nd many)).trans ?_)
  rw [size_formula]
  exact Nat.le_add_right _ _

/-- Positive disjoint clauses on consecutive triples. -/
def triples (t : ℕ) : CNF ℕ :=
  (List.range t).map fun i => [(3*i,true),(3*i+1,true),(3*i+2,true)]

theorem triple_names (t : ℕ) : names (triples t) = List.range (3*t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold triples names at *
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_append, ih]
    rw [Nat.mul_succ, List.range_succ, List.range_succ, List.range_succ]
    simp

theorem triples_ratio (n₀ k t : ℕ) (hk : 1 ≤ k) (many : 8*k + n₀ + 1 ≤ 3*t) :
    (triples t).Satisfiable ∧
    (∀ C ∈ triples t, C.length = 3 ∧ (C.map Prod.fst).Nodup) ∧
    (triples t).size = 3*t ∧
    k^8 * (linearAt n₀ (compact (triples t))).size ≤ (reduce n₀ (compact (triples t))).size := by
  have proper : ∀ C ∈ triples t, C.length = 3 ∧ (C.map Prod.fst).Nodup := by
    simp [triples]
  have len : (triples t).size = 3*t := by rw [← names_length,triple_names,List.length_range]
  have nd : (names (triples t)).Nodup := by rw [triple_names]; exact List.nodup_range
  refine ⟨⟨fun _ => true,?_⟩,proper,len,output_ratio n₀ k hk _
    (fun C hC => (proper C hC).1.le) nd (by rwa [len])⟩
  simp [CNF.Holds,Clause.Holds,triples]

#print axioms output_ratio
#print axioms triples_ratio
end DenseCNF.Search
end

/-!
# Both the input and the output in bits

The formula on the original tape can use any coded type of names. The
second stage sees an input whose size is bounded just by literal count.
The approximation guarantee is measured against the final tape length.
-/
noncomputable section
namespace DenseCNF.Search.BitGap
open Complexity ProofSystems DenseCNF.InputNames

variable {V : Type} [Coded V]

/-- A single machine and exponent suffice for the second stage. The first
stage and its composite run in polynomial time on each actual input coding. -/
def BothTapes (c : ℝ) (r : CNF ℕ → CNF V) : Prop :=
  ∃ (M : TuringMachine) (e : ℕ),
    ∀ (U : Type) [Coded U] [DecidableEq U],
      PolyTime (fun F : CNF U => r (compact F)) ∧
      ∀ F : CNF U, F.WidthAtMost 3 →
        let Φ := r (compact F)
        M.Outputs (encode (compact F)) (encode Φ) ((F.size^2 + 7*F.size + 4)^e) ∧
        codeLength Φ ≤ (F.size^2 + 7*F.size + 4)^e ∧
        F.size ≤ Φ.size ∧ Separates Φ F.Satisfiable c

theorem both {c : ℝ} {r : CNF ℕ → CNF V} (h : From3CNF c r) : BothTapes c r := by
  obtain ⟨M,e,works⟩ := downstream h.1
  refine ⟨M,e,fun U _ _ => ⟨composed h.1,fun F width => ?_⟩⟩
  obtain ⟨ends,short⟩ := works U F
  have gap := h.2 (compact F) ((compact_width F 3).2 width)
  rw [compact_size,compact_sat] at gap
  exact ⟨ends,short,gap⟩

/-- In particular, the inputs may use the ordinary binary names `Binary ℕ`. -/
theorem both_unary_output (c : ℝ) (hc : 0 < c) (tiny : c < 1/130) :
    ∃ n₀ : ℕ, BothTapes c (reduce n₀) := by
  obtain ⟨n₀,red⟩ := unary_tape c hc tiny
  exact ⟨n₀,both red⟩

theorem both_binary_output (c : ℝ) (hc : 0 < c) (tiny : c < 1/80) :
    ∃ n₀ : ℕ, BothTapes c (fun F => rename Binary.mk (reduce n₀ F)) := by
  obtain ⟨n₀,red⟩ := binary_tape c hc tiny
  exact ⟨n₀,both red⟩

/-- The enlarged tables give the same stronger range on arbitrary input tapes. -/
theorem both_extended_unary (c : ℝ) (hc : 0 < c) (tiny : c < 1/30) :
    ∃ d n₀ : ℕ, 3 ≤ d ∧ BothTapes c (withDegree d n₀) := by
  obtain ⟨d,hd,less⟩ := arbitrary_degree c hc 4 3 (by push_cast; linarith)
  obtain ⟨n₀,red⟩ := unary_degree d hd c hc (by push_cast at less; exact less)
  exact ⟨d,n₀,hd,both red⟩

theorem both_extended_binary (c : ℝ) (hc : 0 < c) (tiny : c < 1/20) :
    ∃ d n₀ : ℕ, 3 ≤ d ∧ BothTapes c (fun F => rename Binary.mk (withDegree d n₀ F)) := by
  obtain ⟨d,hd,less⟩ := arbitrary_degree c hc 2 2 (by push_cast; linarith)
  obtain ⟨n₀,red⟩ := binary_degree d hd c hc (by push_cast at less; exact less)
  exact ⟨d,n₀,hd,both red⟩

/-- The preprocessed reduction can also be used inside the NP reduction. -/
theorem both_hardness {c : ℝ} {r : CNF ℕ → CNF V} (h : BothTapes c r) : BitHard V c := by
  obtain ⟨_,_,works⟩ := h
  obtain ⟨fast,spec⟩ := works ℕ
  exact hardness (r := fun F => r (compact F)) ⟨fast,fun F hw => (spec F hw).2.2⟩

#print axioms both_unary_output
#print axioms both_binary_output
#print axioms both_extended_unary
#print axioms both_extended_binary
#print axioms both_hardness
end DenseCNF.Search.BitGap
end
