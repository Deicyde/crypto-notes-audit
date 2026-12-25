import Names
import DenseCNF.ProofSearch
import ParityInterpolation.Refutations.Equations

/-!
# Bit budgets versus line budgets in automation

An arbitrary parity line may have unboundedly many symbols. For proof search
we only need the existence of a short serialization with the *same* line
count. The formulas below use any injective input naming scheme, including
one with an empty name type. The same machine works after the clock change.

The shortening step uses the original affine-basis lemma from note 175.
It leaves all actual axioms unchanged. No assumption about how efficiently
one can find the shortest proof or compute a basis enters the argument.
-/

noncomputable section
namespace DenseCNF.Search.LineTime
open Complexity ProofSystems

variable {V : Type}

private def names (F : CNF V) := F.flatten.map Prod.fst
private def pack [DecidableEq V] (D : List V) (C : LinearClause V) : LinearClause ℕ :=
  C.map fun e => (e.1.map (D.idxOf ·),e.2)
private def restore (D : List V) (C : LinearClause ℕ) : LinearClause V :=
  C.map fun e => (e.1.filterMap (fun i => D[i]?),e.2)
private def extend (D : List V) (x : V → Bool) (i : ℕ) := D[i]?.elim false x

private theorem restore_holds (D : List V) (C : LinearClause ℕ) (x : V → Bool) :
    (restore D C).Holds x ↔ C.Holds (extend D x) := by
  have value (vs : List ℕ) :
      parity x (vs.filterMap (fun i => D[i]?)) = parity (extend D x) vs := by
    induction vs with
    | nil => rfl
    | cons i vs ih => cases h : D[i]? <;> simp [h,parity,extend,ih]
  simp only [restore,LinearClause.Holds,List.mem_map,exists_exists_and_eq_and,value]

private theorem pack_holds [DecidableEq V] (D : List V) (C : LinearClause V) (x : ℕ → Bool) :
    (pack D C).Holds x ↔ C.Holds (x ∘ (D.idxOf ·)) := by
  simp only [pack,LinearClause.Holds,List.mem_map,exists_exists_and_eq_and,parity_map]

private theorem pack_range [DecidableEq V] (D : List V) (C : LinearClause V) :
    ∀ i ∈ (pack D C).flatMap Prod.fst, i < D.length + 1 := by
  rw [List.forall_mem_flatMap]
  exact List.forall_mem_map.mpr fun _ _ => List.forall_mem_map.mpr fun _ _ =>
    Nat.lt_succ_of_le List.idxOf_le_length

private theorem name_mem {F : CNF V} {C : Clause V} (h : C ∈ F) {l : Literal V} (hl : l ∈ C) :
    l.1 ∈ names F := List.mem_map_of_mem (List.mem_flatten_of_mem h hl)

private theorem restore_axiom [DecidableEq V] {F : CNF V} {C : Clause V} (h : C ∈ F) :
    restore (names F) (pack (names F) C.toLinear) = C.toLinear := by
  simp only [restore,pack,Clause.toLinear,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro l hl
  simp [List.getElem?_idxOf (name_mem h hl)]

variable [Coded V]

private theorem list_cost {A : Type} [Coded A] {l : List A} {K : ℕ}
    (small : ∀ a ∈ l, codeLength a ≤ K) : codeLength l ≤ l.length * (K+1) + 1 := by
  simp only [codeLength_eq] at *
  exact size_enc_list_le small

private theorem part_cost {A : Type} [Coded A] {l : List A} {a : A}
    (h : a ∈ l) : codeLength a ≤ codeLength l := by
  simp only [codeLength_eq]
  exact size_enc_le_of_mem h

private theorem pair_cost {A B : Type} [Coded A] [Coded B] (a : A) (b : B) :
    codeLength (a,b) = codeLength a + codeLength b + 1 :=
  congrArg (·+1) List.length_append

private theorem count_cost (F : CNF V) : (names F).length ≤ codeLength F := by
  unfold names
  rw [List.length_map]
  induction F with
  | nil => exact Nat.zero_le _
  | cons C F ih =>
    rw [List.flatten_cons,List.length_append,codeLength_cons]
    have h : C.length ≤ codeLength C := codeLength_eq C ▸ (length_lt_size_enc C).le
    omega

private theorem name_cost {F : CNF V} {v : V} (h : v ∈ names F) : codeLength v ≤ codeLength F := by
  obtain ⟨⟨u,b⟩,hu,rfl⟩ := List.mem_map.mp h
  obtain ⟨C,hC,mem⟩ := List.mem_flatten.mp hu
  have cost := (part_cost mem).trans (part_cost hC)
  rw [pair_cost] at cost
  exact le_trans (Nat.le_add_right _ _) ((Nat.le_succ _).trans cost)

def bound (B : ℕ) := (B+2) * ((B+1)*(B+1)+6) + 1

private theorem clause_bound {F : CNF V} {C : LinearClause V}
    (nr : C.length ≤ codeLength F + 2)
    (rows : ∀ e ∈ C, e.1.length ≤ codeLength F + 1 ∧ ∀ v ∈ e.1, v ∈ names F) :
    codeLength C ≤ bound (codeLength F) := by
  let B := codeLength F
  have equation : ∀ e ∈ C, codeLength e ≤ (B+1)*(B+1)+5 := by
    rintro ⟨vs,b⟩ h
    obtain ⟨few,inside⟩ := rows (vs,b) h
    have cost : codeLength vs ≤ (B+1)*(B+1)+1 :=
      (list_cost (fun v hv => name_cost (inside v hv))).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ few) _)
    have tiny : codeLength b ≤ 3 := by cases b <;> decide +kernel
    rw [pair_cost]
    omega
  exact (list_cost equation).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ nr) _)

private theorem short_line [DecidableEq V] (F : CNF V) (C : LinearClause V) :
    ∃ C' : LinearClause V, (C ∈ F.toLinear → C' = C) ∧ (C = [] → C' = []) ∧
      codeLength C' ≤ bound (codeLength F) ∧
      ∀ x, C'.Holds x ↔ C.Holds (extend (names F) x ∘ ((names F).idxOf ·)) := by
  classical
  by_cases ax : C ∈ F.toLinear
  · obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ax
    refine ⟨A.toLinear,fun _ => rfl,id,clause_bound ?_ ?_,fun x => ?_⟩
    · have le : A.length ≤ codeLength A := codeLength_eq A ▸ (length_lt_size_enc A).le
      rw [Clause.toLinear,List.length_map]
      exact (le.trans (part_cost hA)).trans (Nat.le_add_right _ _)
    · exact List.forall_mem_map.mpr fun l hl =>
        ⟨Nat.succ_le_succ (Nat.zero_le _),fun v hv => by
          obtain rfl := List.mem_singleton.mp hv
          exact name_mem hA hl⟩
    · have yes := (restore_holds (names F) (pack (names F) A.toLinear) x).trans
        (pack_holds (names F) A.toLinear _)
      rwa [restore_axiom hA] at yes
  · obtain ⟨D,few,terms,empty,_,same⟩ :=
      ParityInterpolation.exists_short_clause (pack (names F) C) (pack_range (names F) C)
    have lt := count_cost F
    refine ⟨restore (names F) D,fun h => (ax h).elim,?_,clause_bound ?_ ?_,fun x => ?_⟩
    · intro e
      rw [empty (by rw [e]; rfl)]
      rfl
    · rw [restore,List.length_map]
      omega
    · refine List.forall_mem_map.mpr fun e he => ⟨?_,?_⟩
      · exact (List.length_filterMap_le ..).trans ((terms e he).trans (Nat.succ_le_succ lt))
      · intro v hv
        obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hv
        exact List.mem_of_getElem? hi
    · exact (restore_holds _ _ _).trans ((same _).trans (pack_holds _ _ _))

/-- Every proof admits a serialization in the original alphabet, with
exactly as many lines and polynomially many bits. -/
theorem compress {F : CNF V} {R : List (LinearClause V)} (h : ParityResolution.Refutation F.toLinear R) :
    ∃ T, ParityResolution.Refutation F.toLinear T ∧ T.length = R.length ∧
      codeLength T ≤ R.length * (bound (codeLength F)+1) + 1 := by
  classical
  choose trim fixed empty bits holds using short_line F
  refine ⟨R.map trim,⟨h.1.map trim (fun ps C rule => ⟨_,?_,.refl _⟩),
    List.mem_map.mpr ⟨[],h.2,empty [] rfl⟩⟩,List.length_map trim,?_⟩
  · cases rule with
    | clause given => exact .clause ((fixed _ given).symm ▸ given)
    | implied follows =>
      exact .implied fun x a b => (holds _ x).2 (follows _ ((holds _ x).1 a) ((holds _ x).1 b))
  · have all : ∀ C ∈ R.map trim, codeLength C ≤ bound (codeLength F) :=
      List.forall_mem_map.mpr fun C _ => bits C
    simpa only [List.length_map] using list_cost all

/-- Charge the same raw input bits as note 174, but just the number of
lines in the comparison refutation. The machine receives the formula alone. -/
def OnLines (V : Type) [Coded V] : Prop :=
  ∃ (M : TuringMachine) (c : ℕ), ∀ (F : CNF V) R, ParityResolution.Refutation F.toLinear R →
    ∃ found, ParityResolution.Refutation F.toLinear found ∧
      M.Outputs (encode F) (encode found) (poly c (codeLength F + R.length))

private theorem clock (B S : ℕ) (two : 2 ≤ B+S) :
    B + (S * (bound B+1) + 1) ≤ (B+S)^9 := by
  have mono : B + (S * (bound B+1) + 1) ≤ (B+S) + ((B+S) * (bound (B+S)+1) + 1) := by
    unfold bound
    gcongr <;> omega
  apply mono.trans
  generalize B+S = z at two ⊢
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le two
  rw [hk]
  unfold bound
  ring_nf
  omega

/-- The equivalence is unconditional and does not invoke P = NP. -/
theorem same_automation : DenseCNF.Automatable ↔ OnLines ℕ := by
  constructor
  · rintro ⟨M,c,run⟩
    refine ⟨M,9*c,fun F R proof => ?_⟩
    obtain ⟨T,refutes,_,cost⟩ := compress proof
    obtain ⟨W,ok,outputs⟩ := run _ _ refutes
    refine ⟨W,ok,outputs.mono ?_⟩
    have one : 1 ≤ codeLength F := codeLength_pos _
    have pos : 0 < R.length := List.length_pos_of_mem proof.2
    unfold poly
    rw [pow_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_left
      ((Nat.add_le_add_left cost _).trans (clock _ _ (by omega))) _) (by omega)
  · rintro ⟨M,c,run⟩
    refine ⟨M,c,fun F R proof => ?_⟩
    obtain ⟨W,ok,outputs⟩ := run _ _ proof
    have le : R.length ≤ codeLength R := codeLength_eq R ▸ (length_lt_size_enc R).le
    exact ⟨W,ok,outputs.mono (by unfold poly; gcongr)⟩

theorem line_automation_collapse : OnLines ℕ → P = NP :=
  fun h => DenseCNF.not_automatable (same_automation.mpr h)

#print axioms compress
#print axioms same_automation
#print axioms line_automation_collapse
end DenseCNF.Search.LineTime

namespace DenseCNF.Search.LineTime
open Complexity ProofSystems DenseCNF.InputNames

/-- Transport a parity proof along a variable map if every translated axiom
appears in the target formula. The number of lines stays exactly the same. -/
private theorem transport {F G : CNF ℕ} (f : ℕ → ℕ) (sub : rename f F ⊆ G)
    {R : List (LinearClause ℕ)} (h : ParityResolution.Refutation F.toLinear R) :
    ∃ T, ParityResolution.Refutation G.toLinear T ∧ T.length = R.length := by
  let r (C : LinearClause ℕ) : LinearClause ℕ := C.map fun e => (e.1.map f,e.2)
  have holds (C x) : (r C).Holds x ↔ C.Holds (x ∘ f) := by
    simp only [r,LinearClause.Holds,List.mem_map,exists_exists_and_eq_and,parity_map]
  refine ⟨R.map r,⟨h.1.map r (fun ps C step => ⟨_,?_,.refl _⟩),
    List.mem_map.mpr ⟨[],h.2,rfl⟩⟩,List.length_map r⟩
  cases step with
  | clause given =>
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp given
    exact .clause (List.mem_map.mpr ⟨_,sub (List.mem_map_of_mem hA),by simp [r,Clause.toLinear]⟩)
  | implied follows => exact .implied fun x => by simpa only [holds] using follows (x ∘ f)

/-- Exact equality of the attainable line counts. A proof returned for the
compact input may also be translated back to the original formula. -/
theorem compact_lines (F : CNF ℕ) (k : ℕ) :
    (∃ R, ParityResolution.Refutation F.toLinear R ∧ R.length = k) ↔
    (∃ R, ParityResolution.Refutation (compact F).toLinear R ∧ R.length = k) := by
  let D := dictionary (squash F)
  let f (i : ℕ) := D.idxOf i
  have packed : compact F = rename f (squash F) := rfl
  constructor
  · rintro ⟨R,r,rfl⟩
    apply transport f _ r
    rw [packed]
    exact List.map_subset _ (show F ⊆ squash F from fun C h => (squash_mem F C).mpr h)
  · rintro ⟨R,r,rfl⟩
    let g (i : ℕ) := D[i]?.getD 0
    apply transport g _ r
    rw [packed,rename_rename f (g := g) (fun C hC l hl => by
      have mem : l.1 ∈ D := named (squash F) hC hl
      simp [g,f,List.getElem?_idxOf mem])]
    exact fun C h => (squash_mem F C).mp h

/-- Both input and output are for the normalized formula. The formula itself
is supplied on the tape, without the original names or a comparison proof. -/
def Normalized : Prop :=
  ∃ (M : TuringMachine) (c : ℕ), ∀ (F : CNF ℕ) R,
    ParityResolution.Refutation (compact F).toLinear R →
      ∃ found, ParityResolution.Refutation (compact F).toLinear found ∧
        M.Outputs (encode (compact F)) (encode found) (poly c ((compact F).size + R.length))

private theorem normalize_clock (L S B c : ℕ) (small : B ≤ L^2 + 7*L + 3) :
    poly c (B+S) ≤ poly (11^c + 6*c) (L+S) := by
  unfold poly
  by_cases few : L+S ≤ 1
  · have l : L = 0 ∨ L = 1 := by omega
    have le : B + S ≤ 11 := by rcases l with rfl | h <;> simp_all <;> omega
    have := Nat.pow_le_pow_left le c
    omega
  · have upper : B+S ≤ (L+S)^6 := by
      refine le_trans (b := (L+S)^2 + 7*(L+S) + 3 + (L+S)) ?_ ?_
      · exact (Nat.add_le_add_right small S).trans (by gcongr <;> omega)
      · generalize L+S = z at few ⊢
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ z by omega)
        rw [hk]
        ring_nf
        omega
    refine Nat.add_le_add ?_ ((show c ≤ 6*c by omega).trans (Nat.le_add_left _ _))
    rw [pow_add,pow_mul]
    exact (Nat.pow_le_pow_left upper c).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

theorem normalized_of_automatable (h : DenseCNF.Automatable) : Normalized := by
  obtain ⟨M,c,run⟩ := same_automation.mp h
  refine ⟨M,11^c+6*c,fun F R proof => ?_⟩
  obtain ⟨W,ok,outputs⟩ := run _ _ proof
  refine ⟨W,ok,outputs.mono ?_⟩
  rw [compact_size]
  exact normalize_clock _ _ _ _ (compact_bits F)

/-- A machine for just the normalized inputs, with a budget in occurrences
and lines, already gives a decision algorithm for every language in NP. -/
theorem normalized_collapse : Normalized → P = NP := by
  rintro ⟨M,c,finds⟩
  refine P_subset.antisymm fun L hL => mem_P_iff.2 ?_
  obtain ⟨Φ,C,fast,spec⟩ := exists_gap_reduction DenseCNF.proof_search hL
  let budget p := poly c ((Φ p).size + C*(Φ p).size)
  have fast_budget : PolyTime budget := by unfold budget; polytime
  obtain ⟨d,polynomial⟩ := fast_budget.ptime.pbound
  obtain ⟨N₀,too_short⟩ : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((N+1)^d : ℕ) < (2:ℝ) ^ (N:ℝ) ^ (1/100:ℝ) := by growth
  have decides (x) : x ∈ L ↔
      (M.result (encode (compact (Φ (x,N₀)))) (budget (x,N₀))).isSome := by
    obtain ⟨gap,large,longer⟩ := spec x N₀
    simp only [Option.isSome_iff_exists,TuringMachine.result_eq_some]
    refine ⟨fun hx => ?_,fun ⟨y,halts⟩ => by_contra fun hx => ?_⟩
    · obtain ⟨R,valid,size⟩ := gap.short hx
      obtain ⟨R',valid',same⟩ := valid.toLinear
      obtain ⟨T,proof,length⟩ := (compact_lines _ _).mp ⟨R',valid',same⟩
      obtain ⟨W,_,out⟩ := finds _ T proof
      exact ⟨_,out.mono (by rw [compact_size,length]; unfold budget poly; gcongr)⟩
    · obtain ⟨R,r⟩ := ParityResolution.refutable_iff.mpr gap.unsatisfiable
      obtain ⟨T,proof,_⟩ := (compact_lines _ _).mp ⟨R,r,rfl⟩
      obtain ⟨found,valid,out⟩ := finds _ T proof
      obtain rfl := halts.unique out
      obtain ⟨W,original,len⟩ := (compact_lines _ _).mpr ⟨found,valid,rfl⟩
      have written := calc
        W.length = found.length := len
        _ ≤ codeLength found := codeLength_eq found ▸ (length_lt_size_enc found).le
        _ ≤ budget (x,N₀) := halts.length_le
        _ ≤ ((Φ (x,N₀)).size+1)^d := by grw [polynomial,← codeLength_eq,longer]
      exact (too_short _ large).not_ge ((gap.long hx W original).trans (Nat.cast_le.mpr written))
  rw [show L = {x | _} from Set.ext decides]
  clear_value budget
  have norm := compact_time (V := ℕ)
  polytime

/-- The only premise is precisely the independently proved converse in
DenseCNF.ProofSearch.Converse. Neither implication above imports that file. -/
theorem normalized_iff (converse : DenseCNF.AutomatableOtherwise) : Normalized ↔ P = NP :=
  ⟨normalized_collapse,fun eq => normalized_of_automatable (converse eq)⟩

#print axioms compact_lines
#print axioms normalized_of_automatable
#print axioms normalized_collapse
#print axioms normalized_iff

end DenseCNF.Search.LineTime
end
