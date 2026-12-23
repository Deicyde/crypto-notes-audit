import SizeDepth.LowerBound.Instance
import SizeDepth.LowerBound.Referee

/-!
# Shape of the unconverted table construction in note 160

These statements concern the particular prefix and the clauses made by
`forbid` in the proofs of `IsLocal.exists_instance` and `IsLocal.exists_clauses`.
Those theorems quantify existentially over printers. They do not require
other witnesses to use these constructors.
-/

noncomputable section
namespace SizeDepth.Strict.Original
open Complexity ProofSystems Reduction

variable (I : Type) [Finite I] [Coded I]

/-- The last column is an entire block of existential moves. -/
theorem last_block (N : ℕ) :
    (column I N 3).length = N * Nat.card I ∧
    ∀ p ∈ column I N 3, p.1 = false := by
  constructor
  · have aux (l : List ℕ) :
        (spellOut (fun j (b : I) => variableOf j ((3 : Fin 4), b)) (allOf I)
          (l.map fun j => (isUniversal 3 j, j))).length = l.length * Nat.card I := by
      induction l with
      | nil => simp [spellOut]
      | cons j l ih =>
        simp only [spellOut, List.map_cons, List.flatMap_cons, List.length_append,
          List.length_map, length_allOf, List.length_cons, Nat.succ_mul] at ih ⊢
        rw [ih, Nat.add_comm]
    simpa only [column,List.length_range] using aux (List.range N)
  · simp [column, spellOut, List.forall_mem_flatMap, List.forall_mem_map, isUniversal]

theorem quantifiers_not_alternating_of_size {N : ℕ} (h : 2 ≤ N * Nat.card I) :
    ¬ (quantifiers I N).IsChain (fun p q => p.1 ≠ q.1) := by
  intro chain
  simp only [quantifiers,List.flatMap_cons,List.flatMap_nil,List.append_nil] at chain
  have tail := chain.right_of_append.right_of_append.right_of_append
  obtain ⟨len, all⟩ := last_block I N
  have enough : 0 + 1 < (column I N 3).length := len.symm ▸ h
  exact tail.getElem 0 enough ((all _ (List.getElem_mem (by omega))).trans
    (all _ (List.getElem_mem enough)).symm)

theorem quantifiers_not_alternating [Nonempty I] {N : ℕ} (h : 2 ≤ N) :
    ¬ (quantifiers I N).IsChain (fun p q => p.1 ≠ q.1) :=
  quantifiers_not_alternating_of_size I (h.trans (Nat.le_mul_of_pos_right _ Nat.card_pos))

/-- A bit pattern for each of three (possibly coincident) rows. -/
abbrev Pattern (J : Type) :=
  (Fin 4 × J → Bool) × (Fin 4 × J → Bool) × (Fin 4 × J → Bool)

theorem forbid_length {patterns : List (Pattern I)} {rows : Triple}
    {C : Clause (Binary ℕ)} (h : C ∈ forbid patterns rows) :
    C.length = 12 * Nat.card I := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
  simp only [List.length_append,differs,List.length_map,length_allOf,Nat.card_prod,Nat.card_fin]
  omega

theorem forbid_distinct {patterns : List (Pattern I)} {rows : Triple}
    {C : Clause (Binary ℕ)} (h : C ∈ forbid patterns rows) :
    4 * Nat.card I ≤ (C.map Prod.fst).toFinset.card := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
  have inj : Function.Injective (variableOf (I := Fin 4 × I) rows.1.val) := by
    intro b c eq
    exact (variableOf_inj.mp eq).2
  have cnt : ((allOf (Fin 4 × I)).map (variableOf rows.1.val)).toFinset.card = 4 * Nat.card I := by
    rw [List.toFinset_card_of_nodup (nodup_allOf.map inj),List.length_map,length_allOf,
      Nat.card_prod,Nat.card_fin]
  rw [← cnt]
  apply Finset.card_le_card
  intro v hv
  simp only [List.mem_toFinset,List.map_append,List.mem_append,differs,List.map_map,
    Function.comp_def] at hv ⊢
  exact Or.inl (Or.inl hv)

/-- Track only the provenance of each clause. The two ways the upstream
proof combines clauses are concatenation and a flat map over row triples
or over the printed pieces. -/
def Raw (m : CNF (Binary ℕ)) : Prop :=
  ∀ C ∈ m, ∃ (ps : List (Pattern I)) (rows : Triple), C ∈ forbid ps rows

theorem raw_forbid (ps : List (Pattern I)) (rows : Triple) : Raw I (forbid ps rows) :=
  fun _ h => ⟨ps,rows,h⟩

theorem raw_append {m n : CNF (Binary ℕ)} (a : Raw I m) (b : Raw I n) : Raw I (m ++ n) :=
  List.forall_mem_append.mpr ⟨a,b⟩

theorem raw_flatMap {α : Type} (l : List α) (f : α → CNF (Binary ℕ)) (h : ∀ a ∈ l, Raw I (f a)) :
    Raw I (l.flatMap f) := List.forall_mem_flatMap.mpr h

theorem width_three_iff_empty [Nonempty I] {m : CNF (Binary ℕ)} (hm : Raw I m) :
    (∀ C ∈ m, C.length ≤ 3) ↔ m = [] := by
  constructor
  · intro hw
    cases m with
    | nil => rfl
    | cons C m =>
      obtain ⟨_,_,h⟩ := hm C List.mem_cons_self
      have := forbid_length I h
      have := hw C List.mem_cons_self
      have : 0 < Nat.card I := Nat.card_pos
      omega
  · rintro rfl
    simp

private theorem all_true {m : CNF (Binary ℕ)} (h : ∀ a, m.Holds a)
    (q : List (Bool × Binary ℕ)) (a : Binary ℕ → Bool) : QuantifiedFormula.Holds m q a := by
  induction q generalizing a with
  | nil => exact h a
  | cons p q ih =>
    rcases p with ⟨_ | _,v⟩
    · exact ⟨false,ih _⟩
    · exact fun _ => ih _

/-- For every false closed output in this format there is a wide clause
that can actually be falsified, even if no individual rule is singled out. -/
theorem false_output {q : List (Bool × Binary ℕ)} {m : CNF (Binary ℕ)} (hm : Raw I m)
    (hc : QuantifiedFormula.IsClosed (q,m)) (no : encode (q,m) ∉ QBF) :
    ∃ C ∈ m, C.length = 12 * Nat.card I ∧ 4 * Nat.card I ≤ (C.map Prod.fst).toFinset.card ∧
      ∃ a, ¬ C.Holds a := by
  have fail : ¬ ∀ a, m.Holds a := by
    intro h
    exact no ⟨(q,m),⟨hc,all_true h q _⟩,rfl⟩
  unfold CNF.Holds at fail
  push Not at fail
  obtain ⟨a,C,hC,f⟩ := fail
  obtain ⟨ps,rows,mem⟩ := hm C hC
  exact ⟨C,hC,forbid_length I mem,forbid_distinct I mem,a,f⟩

#print axioms last_block
#print axioms quantifiers_not_alternating_of_size
#print axioms quantifiers_not_alternating
#print axioms forbid_length
#print axioms forbid_distinct
#print axioms raw_forbid
#print axioms raw_append
#print axioms raw_flatMap
#print axioms width_three_iff_empty
#print axioms false_output

/-! ## The actual referee alphabet and a concrete clause -/

/-- The witness for the bit-index type in `IsLocal.exists_instance` when
applied to `PlainMachine.isLocal_referee`. -/
abbrev Alphabet (Q τ : Type) := Bool × View Q τ × Bool × (Option τ → Digit)

variable {Q τ : Type} [Finite Q] [Finite τ]

theorem alphabet_card :
    Nat.card (Alphabet Q τ) = 8 * Nat.card Q * 3 ^ Nat.card τ * 36 ^ (Nat.card τ + 1) := by
  let digits : Digit ≃ Bool × Move × Bool × Option Bool :=
    ⟨fun d => (d.bit,d.carry,d.zeros,d.held), fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let views : View Q τ ≃ Q × (τ → Option Bool) × Bool :=
    ⟨fun v => (v.state,v.read,v.choice), fun p => ⟨p.1,p.2.1,p.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hB : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  have hM : Nat.card Move = 3 := by rw [Nat.card_eq_fintype_card]; decide
  have hD : Nat.card Digit = 36 := by
    rw [Nat.card_congr digits]
    simp only [Nat.card_prod,Finite.card_option,hM,hB]
  simp only [Alphabet,Nat.card_prod,Nat.card_congr views,Nat.card_fun,Finite.card_option,hD,hB]
  ring

theorem alphabet_min (M : PlainMachine Q τ) : 31104 ≤ Nat.card (Alphabet Q τ) := by
  have hQ : 1 ≤ Nat.card Q := Nat.card_pos_iff.mpr ⟨⟨M.start⟩,inferInstance⟩
  have hτ : 1 ≤ Nat.card τ := Nat.card_pos_iff.mpr ⟨⟨M.input⟩,inferInstance⟩
  rw [alphabet_card]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hQ) (Nat.pow_le_pow_right (by decide : 0 < 3) hτ))
    (Nat.pow_le_pow_right (by decide : 0 < 36) (Nat.add_le_add_right hτ 1))

theorem referee_prefix (M : PlainMachine Q τ) [Coded (Alphabet Q τ)] (r : ℕ) :
    ¬ (quantifiers (Alphabet Q τ) ((r+1)*(Nat.log 2 r+4))).IsChain (fun p q => p.1 ≠ q.1) := by
  apply quantifiers_not_alternating_of_size
  exact ((by decide : 2 ≤ 31104).trans (alphabet_min M)).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos r) (by omega : 0 < Nat.log 2 r + 4)))

theorem referee_clause (M : PlainMachine Q τ) [Coded (Alphabet Q τ)]
    {ps : List (Pattern (Alphabet Q τ))} {rows : Triple} {C : Clause (Binary ℕ)}
    (h : C ∈ forbid ps rows) :
    373248 ≤ C.length ∧ 124416 ≤ (C.map Prod.fst).toFinset.card := by
  have := alphabet_min M
  have := forbid_length _ h
  have := forbid_distinct _ h
  omega

/-- This is the `name` rule's list of forbidden patterns, after expanding
the two column projections in the row decoder in `IsLocal.exists_instance`.
The rule ignores both the input symbol and the third row. -/
def namePatterns (letter : (I → Bool) → Alphabet Q τ) : List (Pattern I) := by
  classical
  exact (allOf (Pattern I)).filter fun p =>
    ¬ ∀ t, ((letter (fun i => p.1 (3,i))).2.2.2 t).bit =
      (letter (fun i => p.2.1 (2,i))).2.2.1

/-- At k=0 the test k<1 succeeds. The `name` rule uses L=log₂(r)+2
triples of rows, the first of them (0,0,0). -/
def namePiece (letter : (I → Bool) → Alphabet Q τ) (r : ℕ) : CNF (Binary ℕ) :=
  ((List.range (Nat.log 2 r + 1 + 1)).map fun i =>
    ((⟨(r+1)*i⟩,⟨i⟩,⟨0⟩) : Triple)).flatMap fun w => forbid (namePatterns I letter) w

theorem namePiece_raw (letter : (I → Bool) → Alphabet Q τ) (r : ℕ) :
    Raw I (namePiece I letter r) :=
  raw_flatMap I _ _ fun _ _ => raw_forbid I _ _

private theorem bad_name (letter : (I → Bool) → Alphabet Q τ)
    (onto : Function.Surjective letter) :
    ∃ y : Fin 4 × I → Bool, ∀ z, (y,y,z) ∈ namePatterns I letter := by
  classical
  obtain ⟨b,v,c,d⟩ := letter (fun _ => false)
  obtain ⟨w,hw⟩ := onto (b,v,!(d none).bit,d)
  let y : Fin 4 × I → Bool := fun p => w p.2
  refine ⟨y,fun z => ?_⟩
  simp only [namePatterns,List.mem_filter,mem_allOf,true_and,decide_eq_true_eq]
  intro matched
  have test := matched none
  change ((letter w).2.2.2 none).bit = (letter w).2.2.1 at test
  rw [hw] at test
  simp at test

private def rowClause (y : Fin 4 × I → Bool) : Clause (Binary ℕ) :=
  differs 0 y ++ differs 0 y ++ differs 0 y

private theorem no_row (y : Fin 4 × I → Bool) (a : Binary ℕ → Bool) :
    ¬ (rowClause I y).Holds a ↔ y = fun b => a (variableOf 0 b) := by
  have e : (rowClause I y).Holds a ↔ (differs 0 y).Holds a := by
    simp only [rowClause,Clause.Holds,List.mem_append,or_self]
  rw [e,holds_differs,not_ne_iff]

private theorem row_fails (y : Fin 4 × I → Bool) : ∃ a, ¬ (rowClause I y).Holds a := by
  classical
  let a : Binary ℕ → Bool := fun v => decide (∃ b, variableOf 0 b = v ∧ y b = true)
  have extendsRow (b : Fin 4 × I) : a (variableOf 0 b) = y b := by simp [a,-Prod.exists]
  exact ⟨a,(no_row I y a).mpr (funext fun b => (extendsRow b).symm)⟩

private theorem row_printed (letter : (I → Bool) → Alphabet Q τ) (r : ℕ)
    (y : Fin 4 × I → Bool) (bad : (y,y,y) ∈ namePatterns I letter) :
    rowClause I y ∈ namePiece I letter r := by
  let rows : Triple := (⟨0⟩,⟨0⟩,⟨0⟩)
  have emitted : rowClause I y ∈ forbid (namePatterns I letter) rows :=
    List.mem_map.mpr ⟨(y,y,y),bad,rfl⟩
  refine List.mem_flatMap.mpr ⟨rows,List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),?_⟩,emitted⟩
  simp [rows]

/-- Choose one row with a cell name disagreeing with its defence at
`none`. Repeating it three times ensures that the clause has no pair of
opposite literals. The extension of this row to an assignment falsifies
the clause. This argument works whether or not the machine accepts. -/
theorem namePiece_nontrivial (letter : (I → Bool) → Alphabet Q τ)
    (onto : Function.Surjective letter) (r : ℕ) :
    ∃ C ∈ namePiece I letter r, C.length = 12 * Nat.card I ∧
      4 * Nat.card I ≤ (C.map Prod.fst).toFinset.card ∧ ∃ a, ¬ C.Holds a := by
  classical
  obtain ⟨y,bad⟩ := bad_name I letter onto
  have mem := row_printed I letter r y (bad y)
  obtain ⟨_,_,emitted⟩ := namePiece_raw I letter r _ mem
  exact ⟨_,mem,forbid_length I emitted,forbid_distinct I emitted,row_fails I y⟩

theorem referee_name (M : PlainMachine Q τ) [Coded (Alphabet Q τ)]
    (letter : (Alphabet Q τ → Bool) → Alphabet Q τ) (onto : Function.Surjective letter) (r : ℕ) :
    ∃ C ∈ namePiece (Alphabet Q τ) letter r, 373248 ≤ C.length ∧
      124416 ≤ (C.map Prod.fst).toFinset.card ∧ ∃ a, ¬ C.Holds a := by
  obtain ⟨C,hC,len,names,fails⟩ := namePiece_nontrivial _ letter onto r
  have := alphabet_min M
  exact ⟨C,hC,by omega,by omega,fails⟩

#print axioms alphabet_card
#print axioms alphabet_min
#print axioms referee_prefix
#print axioms referee_clause
#print axioms namePiece_raw
#print axioms namePiece_nontrivial
#print axioms referee_name

/-- Keeping the first two patterns fixed, every possible third row is
listed. Count clauses with multiplicity as the upstream lists do. -/
theorem namePiece_many (letter : (I → Bool) → Alphabet Q τ)
    (onto : Function.Surjective letter) (r : ℕ) :
    2 ^ (4 * Nat.card I) ≤ (namePiece I letter r).length := by
  classical
  obtain ⟨y,bad⟩ := bad_name I letter onto
  let addRows : (Fin 4 × I → Bool) → Pattern I := fun z => (y,y,z)
  have inj : Function.Injective addRows := fun _ _ h => congrArg (fun p => p.2.2) h
  have many : ((allOf (Fin 4 × I → Bool)).toFinset.image addRows).card ≤
      (namePatterns I letter).toFinset.card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (bad z)
  have hB : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  rw [Finset.card_image_of_injective _ inj,List.toFinset_card_of_nodup nodup_allOf,
    length_allOf,Nat.card_fun,hB,Nat.card_prod,Nat.card_fin] at many
  refine many.trans ((List.toFinset_card_le _).trans ?_)
  unfold namePiece
  rw [List.range_succ_eq_map,List.map_cons,List.flatMap_cons,List.length_append]
  simp only [forbid,List.length_map]
  exact Nat.le_add_right _ _

set_option exponentiation.threshold 125000 in
theorem referee_many (M : PlainMachine Q τ) [Coded (Alphabet Q τ)]
    (letter : (Alphabet Q τ → Bool) → Alphabet Q τ) (onto : Function.Surjective letter) (r : ℕ) :
    2 ^ 124416 ≤ (namePiece (Alphabet Q τ) letter r).length :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (show 124416 ≤ 4 * Nat.card (Alphabet Q τ) from
    Nat.mul_le_mul_left 4 (alphabet_min M))).trans
    (namePiece_many _ letter onto r)

#print axioms namePiece_many
#print axioms referee_many

/-- Count the distinct Boolean functions represented by individual
clauses, dropping tautologies. This forgets clause order, repeated
literals, repeated clauses, and any other equivalence of single clauses. -/
def meanings (m : CNF (Binary ℕ)) : Finset ((Binary ℕ → Bool) → Prop) := by
  classical
  exact (m.toFinset.image Clause.Holds).filter fun P => ∃ a, ¬ P a

/-- The first two columns of the repeated row are free. Their different
settings give inequivalent clauses, each falsified exactly when all
bits of row zero match the chosen pattern. -/
theorem namePiece_meanings (letter : (I → Bool) → Alphabet Q τ)
    (onto : Function.Surjective letter) (r : ℕ) :
    2 ^ (2 * Nat.card I) ≤ (meanings (namePiece I letter r)).card := by
  classical
  obtain ⟨y,bad⟩ := bad_name I letter onto
  let vary : (Fin 2 × I → Bool) → (Fin 4 × I → Bool) := fun f p =>
    if h : p.1.val < 2 then f (⟨p.1.val,h⟩,p.2) else y p
  have vinj : Function.Injective vary := by
    intro f g eq
    funext p
    obtain ⟨j,i⟩ := p
    have h := congrFun eq (⟨j.val,Nat.lt_trans j.isLt (by decide : 2 < 4)⟩,i)
    simpa only [vary,dif_pos j.isLt] using h
  have varies (f : Fin 2 × I → Bool) :
      (vary f,vary f,vary f) ∈ namePatterns I letter := by
    have base := bad y
    simp only [namePatterns,List.mem_filter,mem_allOf,true_and,decide_eq_true_eq] at base ⊢
    simpa [vary] using base
  let test : (Fin 2 × I → Bool) → ((Binary ℕ → Bool) → Prop) :=
    fun f => (rowClause I (vary f)).Holds
  have inj : Function.Injective test := by
    intro f g eq
    obtain ⟨a,h⟩ := row_fails I (vary f)
    have h' : ¬ (rowClause I (vary g)).Holds a := by
      change ¬ test g a
      rw [← eq]
      exact h
    exact vinj (((no_row I _ _).mp h).trans ((no_row I _ _).mp h').symm)
  have many : ((allOf (Fin 2 × I → Bool)).toFinset.image test).card ≤
      (meanings (namePiece I letter r)).card := by
    apply Finset.card_le_card
    intro P hP
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hP
    refine Finset.mem_filter.mpr ⟨?_,row_fails I (vary f)⟩
    exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr (row_printed I letter r _ (varies f)),rfl⟩
  have hB : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  rw [Finset.card_image_of_injective _ inj,List.toFinset_card_of_nodup nodup_allOf,
    length_allOf,Nat.card_fun,hB,Nat.card_prod,Nat.card_fin] at many
  exact many

set_option exponentiation.threshold 62500 in
theorem referee_meanings (M : PlainMachine Q τ) [Coded (Alphabet Q τ)]
    (letter : (Alphabet Q τ → Bool) → Alphabet Q τ) (onto : Function.Surjective letter) (r : ℕ) :
    2 ^ 62208 ≤ (meanings (namePiece (Alphabet Q τ) letter r)).card :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (show 62208 ≤ 2 * Nat.card (Alphabet Q τ) from
    Nat.mul_le_mul_left 2 (alphabet_min M))).trans
    (namePiece_meanings _ letter onto r)

#print axioms namePiece_meanings
#print axioms referee_meanings

/-- The proof in `IsLocal.exists_instance` takes the inverse, on its
range, of the map sending each letter to its singleton indicator. -/
def oneHot (M : PlainMachine Q τ) : (Alphabet Q τ → Bool) → Alphabet Q τ := by
  classical
  letI : Nonempty (View Q τ) := ⟨M.start,fun _ => none,false⟩
  exact Function.invFun (fun r r' : Alphabet Q τ => decide (r = r'))

theorem oneHot_onto (M : PlainMachine Q τ) : Function.Surjective (oneHot M) := by
  classical
  letI : Nonempty (View Q τ) := ⟨M.start,fun _ => none,false⟩
  exact Function.invFun_surjective (f := fun r r' : Alphabet Q τ => decide (r = r'))
    fun r r' h => by simpa using congrFun h r'

set_option exponentiation.threshold 125000 in
/-- Specialize to the bit type, encoding and decoder chosen in the Lean
proof. Here m is only the name rule's contribution at index zero. This does not constrain alternative encodings of the same game. -/
theorem original_shapes (M : PlainMachine Q τ) (r : ℕ) :
    letI : Coded (Alphabet Q τ) := .ofFinite _
    let N := (r+1)*(Nat.log 2 r+4)
    let m := namePiece (Alphabet Q τ) (oneHot M) r
    (¬ (quantifiers (Alphabet Q τ) N).IsChain (fun p q => p.1 ≠ q.1)) ∧
      (∀ C ∈ m, 373248 ≤ C.length ∧ 124416 ≤ (C.map Prod.fst).toFinset.card) ∧
      2 ^ 124416 ≤ m.length ∧ 2 ^ 62208 ≤ (meanings m).card := by
  letI : Coded (Alphabet Q τ) := .ofFinite _
  have onto := oneHot_onto M
  refine ⟨referee_prefix M r, ?_,referee_many M _ onto r,referee_meanings M _ onto r⟩
  intro C hC
  obtain ⟨_,_,emitted⟩ := namePiece_raw (Alphabet Q τ) (oneHot M) r C hC
  exact referee_clause M emitted

#print axioms oneHot_onto
#print axioms original_shapes

/-! ## Limits of pointwise replacements on the existing variables -/

/-- At a falsifying assignment, every clause that fails must mention
every coordinate whose isolated change could make the CNF true. -/
theorem sensitive {A : Type} [Finite A] {m : CNF (Binary ℕ)} {a : Binary ℕ → Bool}
    (no : ¬ m.Holds a) (key : A → Binary ℕ) (inj : Function.Injective key)
    (flip : ∀ t, ∃ a', m.Holds a' ∧ ∀ v, v ≠ key t → a' v = a v) :
    ∃ C ∈ m, Nat.card A ≤ (C.map Prod.fst).toFinset.card := by
  classical
  letI := Fintype.ofFinite A
  unfold CNF.Holds at no
  push Not at no
  obtain ⟨C,hC,fail⟩ := no
  have sub : Finset.univ.image key ⊆ (C.map Prod.fst).toFinset := by
    intro v hv
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨u,sat,off⟩ := flip t
    obtain ⟨l,hl,ok⟩ := sat C hC
    have eq : l.1 = key t := by
      by_contra ne
      exact fail ⟨l,hl,(off _ ne).symm.trans ok⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,eq⟩)
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,← Nat.card_eq_fintype_card] at count
  exact ⟨C,hC,count⟩

/-- A pointwise CNF replacement of one falsifiable clause needs at least
as many distinct variables in one of its clauses. -/
theorem equivalent_clause {C : Clause (Binary ℕ)} {m : CNF (Binary ℕ)} {a : Binary ℕ → Bool}
    (no : ¬ C.Holds a) (eq : ∀ u, m.Holds u ↔ C.Holds u) :
    ∃ D ∈ m, (C.map Prod.fst).toFinset.card ≤ (D.map Prod.fst).toFinset.card := by
  let S := (C.map Prod.fst).toFinset
  have turn (v : S) : ∃ a', m.Holds a' ∧ ∀ w, w ≠ v.val → a' w = a w := by
    obtain ⟨l,h,hl⟩ := List.mem_map.mp (List.mem_toFinset.mp v.property)
    refine ⟨Function.update a v.val l.2,(eq _).mpr ⟨l,h,?_⟩,fun _ ne => Function.update_of_ne ne _ _⟩
    change l.1 = v.val at hl
    rw [hl,Function.update_self]
  have h := sensitive (mt (eq a).mp no) (fun v : S => v.val) Subtype.val_injective turn
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,S] using h

theorem namePiece_spec (I : Type) [Finite I] [Coded I]
    (letter : (I → Bool) → Alphabet Q τ) (r : ℕ) (a : Binary ℕ → Bool) :
    (namePiece I letter r).Holds a ↔ ∀ i < Nat.log 2 r + 1 + 1, ∀ t,
      ((letter (fun b => a (variableOf ((r+1)*i) ((3 : Fin 4),b)))).2.2.2 t).bit =
        (letter (fun b => a (variableOf i ((2 : Fin 4),b)))).2.2.1 := by
  classical
  have flat (l : List Triple) (f : Triple → CNF (Binary ℕ)) :
      CNF.Holds (l.flatMap f) a ↔ ∀ w ∈ l, (f w).Holds a := List.forall_mem_flatMap
  simp only [namePiece,flat,List.forall_mem_map,List.mem_range,holds_forbid,namePatterns,
    List.mem_filter,mem_allOf,true_and,decide_eq_true_eq,not_not]

/-- If the name in row zero alone can toggle acceptance, then changing
one of many individual bits of an all-zero column can repair a rejected
assignment. Half the alphabet encodes the opposite name. -/
theorem wide_toggle (M : PlainMachine Q τ) (witness : ℕ → Alphabet Q τ)
    {m : CNF (Binary ℕ)}
    (law : ∀ a : Binary ℕ → Bool, (∀ (c : Fin 4) j, ¬ (j = 0 ∧ c = 2) →
      oneHot M (columnBits a c j) = witness j) →
      (m.Holds a ↔ (oneHot M (columnBits a 2 0)).2.2.1 = !(oneHot M fun _ => false).2.2.1)) :
    ∃ C ∈ m, 15552 ≤ (C.map Prod.fst).toFinset.card := by
  classical
  let G := Alphabet Q τ
  let A := Bool × View Q τ × (Option τ → Digit)
  let basis : G → G → Bool := fun s u => decide (s = u)
  have decode (s : G) : oneHot M (basis s) = s := by
    letI : Nonempty (View Q τ) := ⟨M.start,fun _ => none,false⟩
    exact Function.leftInverse_invFun (f := basis)
      (fun a b eq => by simpa [basis] using congrFun eq b) s
  let zero : G → Bool := fun _ => false
  let b := !(oneHot M zero).2.2.1
  let slot : A → G := fun t => (t.1,t.2.1,b,t.2.2)
  let key : A → Binary ℕ := fun t => variableOf 0 ((2 : Fin 4),slot t)
  have inj : Function.Injective key := by
    rintro ⟨u,v,w⟩ ⟨u',v',w'⟩ h
    have e : slot (u,v,w) = slot (u',v',w') := congrArg Prod.snd (variableOf_inj.mp h).2
    exact congrArg (fun z : G => (z.1,z.2.1,z.2.2.2)) e
  let fill (u : G → Bool) (v : Binary ℕ) := decide (∃ (j : ℕ) (c : Fin 4) (s : G),
    variableOf j (c,s) = v ∧ (if j = 0 ∧ c = 2 then u s else basis (witness j) s) = true)
  have readBit (u : G → Bool) (j : ℕ) (c : Fin 4) (s : G) :
      fill u (variableOf j (c,s)) = if j = 0 ∧ c = 2 then u s else basis (witness j) s := by
    simp [fill,-Prod.exists]
  have eval (u : G → Bool) : m.Holds (fill u) ↔ (oneHot M u).2.2.1 = b := by
    have same (c : Fin 4) (j : ℕ) (h : ¬ (j = 0 ∧ c = 2)) :
        oneHot M (columnBits (fill u) c j) = witness j := by
      have hb : columnBits (I := G) (fill u) c j = basis (witness j) := by
        funext s
        exact (readBit u j c s).trans (if_neg h)
      rw [hb,decode]
    have change0 : columnBits (I := G) (fill u) 2 0 = u := by
      funext s
      exact (readBit u 0 2 s).trans (if_pos ⟨rfl,rfl⟩)
    rw [law _ same,change0]
  have no : ¬ m.Holds (fill zero) := by
    intro holds
    have bad := (eval zero).mp holds
    simp [b] at bad
  have flip (t : A) : ∃ a', m.Holds a' ∧ ∀ v, v ≠ key t → a' v = fill zero v := by
    refine ⟨fill (basis (slot t)),(eval _).mpr ?_,?_⟩
    · rw [decode] <;> rfl
    · intro v hv
      apply Bool.eq_iff_iff.mpr
      simp only [fill,decide_eq_true_eq]
      refine exists_congr fun j => exists_congr fun c => exists_congr fun s =>
        and_congr_right fun h => ?_
      by_cases hc : j = 0 ∧ c = 2
      · obtain ⟨rfl,rfl⟩ := hc
        have ne : slot t ≠ s := by
          intro e
          exact hv (h.symm.trans (by rw [← e]))
        simp [basis,ne,zero]
      · simp [hc]
  obtain ⟨C,hC,large⟩ := sensitive no key inj flip
  have half : Nat.card (Alphabet Q τ) = 2 * Nat.card A := by
    have hB : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
    simp only [Alphabet,A,Nat.card_prod,hB]
    ring
  have := alphabet_min M
  exact ⟨C,hC,by omega⟩

/-- Re-encoding this entire name-rule component pointwise still
requires a wide clause. The machine may have no accepting path. -/
theorem namePiece_equivalent (M : PlainMachine Q τ) [Coded (Alphabet Q τ)] (r : ℕ)
    {m : CNF (Binary ℕ)}
    (equiv : ∀ a, m.Holds a ↔ (namePiece (Alphabet Q τ) (oneHot M) r).Holds a) :
    ∃ C ∈ m, 15552 ≤ (C.map Prod.fst).toFinset.card := by
  let b := !(oneHot M fun _ => false).2.2.1
  let witness : Alphabet Q τ := (false,⟨M.start,fun _ => none,false⟩,b,fun _ => ⟨b,.stay,false,none⟩)
  apply wide_toggle M (fun _ => witness)
  intro a unchanged
  rw [equiv,namePiece_spec]
  have same3 (i : ℕ) (t : Option τ) :
      ((oneHot M (columnBits a 3 ((r+1)*i))).2.2.2 t).bit = b := by
    rw [unchanged 3 _ (by simp)] <;> rfl
  constructor
  · intro h
    exact (h 0 (by omega) none).symm.trans (same3 0 none)
  · intro good i _ t
    refine (same3 i t).trans ?_
    by_cases hi : i = 0
    · subst i; exact good.symm
    exact (congrArg (fun z : Alphabet Q τ => z.2.2.1) (unchanged 2 i (by simp [hi]))).symm

#print axioms namePiece_equivalent

/-- The exact pointwise table predicate fed to the local-rule compiler,
before any variables are quantified. -/
def tableGame (M : PlainMachine Q τ) [DecidableEq τ] (x : List Bool) (r : ℕ)
    (a : Binary ℕ → Bool) : Prop :=
  let row := fun (c : Fin 4) j => oneHot M (columnBits a c j)
  M.Obeys (fun j => (row 0 j).1) r (fun j => (row 1 j).2.1) ∧
    M.Defends x (Nat.log 2 r + 1 + 1) r (fun j => (row 1 j).2.1)
      (fun j => (row 2 j).2.2.1) (fun j => (row 3 j).2.2.2)

/-- For an input with one accepting path, no CNF of width three can
agree pointwise with the entire referee on the one-hot table variables.
Equivalence of quantified games or the use of existential auxiliaries
does not require such pointwise agreement. -/
theorem table_equivalent (M : PlainMachine Q τ) [DecidableEq τ] (x : List Bool) (r : ℕ)
    (long : x.length ≤ r) (moves : ℕ → Bool) (ok : M.accepting (M.path x moves r).state)
    {m : CNF (Binary ℕ)} (eq : ∀ a, m.Holds a ↔ tableGame M x r a) :
    ∃ C ∈ m, 15552 ≤ (C.map Prod.fst).toFinset.card := by
  let b := !(oneHot M fun _ => false).2.2.1
  obtain ⟨hist,all⟩ := (M.accepting_iff_defends (x := x) moves long
    (Nat.lt_pow_succ_log_self Nat.one_lt_two r).le).mp ok
  obtain ⟨d,obeys,defends⟩ := all (fun _ => b)
  let witness (j : ℕ) : Alphabet Q τ := (moves j,hist j,b,d j)
  apply wide_toggle M witness
  intro a unchanged
  let row := fun (c : Fin 4) j => oneHot M (columnBits a c j)
  have same0 : (fun j => (row 0 j).1) = moves := by
    funext j
    exact congrArg Prod.fst (unchanged 0 j (by simp))
  have same1 : (fun j => (row 1 j).2.1) = hist := by
    funext j
    exact congrArg (fun z => z.2.1) (unchanged 1 j (by simp))
  have same3 : (fun j => (row 3 j).2.2.2) = d := by
    funext j
    exact congrArg (fun z => z.2.2.2) (unchanged 3 j (by simp))
  rw [eq]
  change (M.Obeys (fun j => (row 0 j).1) r (fun j => (row 1 j).2.1) ∧
    M.Defends x (Nat.log 2 r + 1 + 1) r (fun j => (row 1 j).2.1)
      (fun j => (row 2 j).2.2.1) (fun j => (row 3 j).2.2.2)) ↔ (row 2 0).2.2.1 = b
  rw [same0,same1,same3]
  constructor
  · intro h
    have d0 := (defends.1 none).1 0 (by omega)
    have e0 := (h.2.1 none).1 0 (by omega)
    exact e0.symm.trans d0
  · intro good
    have names : (fun j => (row 2 j).2.2.1) = fun _ => b := by
      funext j
      by_cases hj : j = 0
      · subst j; exact good
      exact congrArg (fun z => z.2.2.1) (unchanged 2 j (by simp [hj]))
    rw [names]
    exact ⟨obeys,defends⟩

#print axioms sensitive
#print axioms equivalent_clause
#print axioms namePiece_spec
#print axioms wide_toggle
#print axioms table_equivalent
end SizeDepth.Strict.Original
