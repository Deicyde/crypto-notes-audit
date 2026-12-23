import DenseCNF.ProofSearch
import Shared.Complexity.PolyTime.Binary.Digits

/-!
# Approximation hardness for the actual encodings of note 174

Start with the paper’s reduction and unary input. We give two versions
of the output, using either its original variable numbering
or the built-in binary representation of the very same numbers. Count
every bit of the output formula and every bit of the refutation. The gap
is measured against the *output* length in bits. A further strengthening
changes the degree of the polynomial table. The cubic instance is
definitionally the original Lean reduction.
-/

noncomputable section

namespace DenseCNF.Search.BitGap
open ProofSystems Complexity

variable {V : Type} [Coded V]

theorem pair_size {W : Type} [Coded W] (a : V) (b : W) :
    codeLength (a,b) = codeLength a + codeLength b + 1 :=
  congrArg (· + 1) List.length_append

theorem nil_size : codeLength ([] : List V) = 1 := rfl

theorem bool_size (b : Bool) : codeLength b ≤ 3 := by
  cases b <;> decide +kernel

/-- A list token, a pair token, a name and a Boolean cost at least four bits. -/
theorem clause_minimum (C : Clause V) : 4*C.length+1 ≤ codeLength C := by
  induction C with
  | nil => exact le_rfl
  | cons l C ih =>
    obtain ⟨v,b⟩ := l
    rw [List.length_cons,codeLength_cons,pair_size]
    have := codeLength_pos v
    have := codeLength_pos b
    omega

theorem formula_minimum (F : CNF V) : 4*F.size+1 ≤ codeLength F := by
  induction F with
  | nil => exact le_rfl
  | cons C F ih =>
    have := clause_minimum C
    rw [codeLength_cons]
    rw [show CNF.size (C :: F) = C.length + CNF.size F by simp [CNF.size]]
    omega

theorem flat_short (F : CNF V) : codeLength F.flatten ≤ codeLength F := by
  induction F with
  | nil => exact le_rfl
  | cons C F ih =>
    rw [List.flatten_cons,codeLength_cons]
    have add : codeLength (C ++ F.flatten) + 1 = codeLength C + codeLength F.flatten := by
      simp only [codeLength_eq, size_enc_append]
    omega

/-- The singleton list around a variable in a parity equation costs two bits. -/
theorem linear_clause (C : Clause V) :
    codeLength C.toLinear = codeLength C + 2*C.length := by
  induction C with
  | nil => rfl
  | cons l C ih =>
    obtain ⟨v,b⟩ := l
    change codeLength (([v],b) :: Clause.toLinear C) = _
    rw [codeLength_cons,codeLength_cons,pair_size,pair_size,codeLength_cons,nil_size,
      List.length_cons,ih]
    omega

theorem linear_formula (F : CNF V) :
    codeLength F.toLinear = codeLength F + 2*F.size := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    change codeLength (Clause.toLinear C :: CNF.toLinear F) = _
    rw [codeLength_cons,codeLength_cons,linear_clause,ih,
      show CNF.size (C :: F) = C.length + CNF.size F by simp [CNF.size]]
    omega

/-- The linear upper bound in Theorem 11.7 implies a uniform quadratic
bit bound for the refutation provided by the writing lemma. -/
theorem budget (F : CNF V) :
    bitsFor F (112*F.size) ≤ 42*(codeLength F)^2 := by
  have minsize := formula_minimum F
  have yes : 2*(codeLength (Clause.toLinear F.flatten)+1) ≤ 3*codeLength F+2 := by
    rw [linear_clause, List.length_flatten]
    have := flat_short F
    unfold CNF.size at minsize
    omega
  have tail : 2*codeLength F.toLinear ≤ 3*codeLength F := by
    rw [linear_formula]
    omega
  have drop := Nat.mul_le_mul_left (112*F.size) yes
  have first := Nat.mul_le_mul_right (3*codeLength F+2) (show 112*F.size+28 ≤ 28*codeLength F by omega)
  unfold bitsFor
  nlinarith only [tail, drop, first, Nat.zero_le (codeLength F)]

theorem easy_bits {F : CNF V} (short : HasResolutionRefutation F (112 * F.size)) :
    ∃ lines, ParityResolution.Refutation F.toLinear lines ∧ codeLength lines ≤ 42*(codeLength F)^2 := by
  obtain ⟨R,refutes,size⟩ := short
  obtain ⟨lines,lit,bits⟩ := exists_few_bits (S := 112*F.size) refutes (by exact_mod_cast size)
  exact ⟨lines,lit,bits.trans (budget F)⟩

theorem clause_upper (C : Clause V) (K : ℕ) (names : ∀ l ∈ C, codeLength l.1 ≤ K) :
    codeLength C ≤ C.length * (K+5)+1 := by
  rw [codeLength_eq]
  apply size_enc_list_le (k := K+4)
  rintro ⟨v,b⟩ h
  rw [← codeLength_eq,pair_size]
  have small : codeLength v ≤ K := names (v,b) h
  have := bool_size b
  omega

theorem formula_upper (F : CNF V) (K : ℕ) (nonempty : ∀ C ∈ F, 0 < C.length)
    (names : ∀ C ∈ F, ∀ l ∈ C, codeLength l.1 ≤ K) :
    codeLength F ≤ F.size * (K+7) + 1 := by
  induction F with
  | nil => simp [nil_size,CNF.size]
  | cons C F ih =>
    have positive := nonempty C List.mem_cons_self
    have bound := clause_upper C K (names C List.mem_cons_self)
    replace ih := ih (fun _ h => nonempty _ (List.mem_cons_of_mem _ h))
      (fun _ h => names _ (List.mem_cons_of_mem _ h))
    rw [codeLength_cons,show CNF.size (C :: F) = C.length + CNF.size F by simp [CNF.size]]
    nlinarith

/-- Number of bits in a leaf address. At d = 3 this is definitionally
the addressLength used by the reduction in note 174. -/
def addr (d n : ℕ) := Nat.log 2 (4 * n ^ d) + 1

theorem table_room (d n : ℕ) : 4*n^d ≤ 2 ^ addr d n :=
  (Nat.lt_pow_succ_log_self one_lt_two _).le

theorem table_ceiling (d n : ℕ) [NeZero n] : 2^addr d n ≤ 8*n^d := by
  have := Nat.pow_log_le_self 2 (x := 4*n^d) (by simp [NeZero.ne n])
  rw [addr, Nat.pow_succ]
  omega

def withDegree (d n₀ : ℕ) (F : CNF ℕ) : CNF ℕ :=
  rename number (formula (table (depth n₀ F) (addr d (depth n₀ F)) F))

theorem cubic (n₀ : ℕ) : withDegree 3 n₀ = reduce n₀ := rfl

theorem polyTime_withDegree (d n₀ : ℕ) : PolyTime (withDegree d n₀) := by
  have few : PBound enc fun F : CNF ℕ => 2 ^ addr d (depth n₀ F) :=
    PBound.of_le (PTime.pbound (n := fun F => 8 * depth n₀ F ^ d) (by polytime))
      fun _ => table_ceiling d _
  have addresses : Listed enc fun F : CNF ℕ => Address (addr d (depth n₀ F)) :=
    .words (by polytime) few
  polytime

/-- An upper bound on the number of distinct identifiers, including
even the unused cells of the last level. -/
def universeSize (d n : ℕ) := (n+1) * (8*n^d) * (2+4*(n+2*addr d n))

theorem index_bound {α : Type} [Coded α] [Finite α] (a : α) : number a < Nat.card α := by
  classical
  rw [← length_allOf]
  exact List.idxOf_lt_length_of_mem (mem_allOf a)

theorem small_number {d n : ℕ} [NeZero n] (v : Var n (addr d n)) :
    number v < universeSize d n := by
  have first := index_bound v
  rw [Nat.card_eq_fintype_card] at first
  refine first.trans_le ?_
  simp [Var,Node,Address,GadgetBit,Copy,Cell,universeSize,Fintype.card_fun]
  exact table_ceiling d n

def upper (d : ℕ) (M : ℕ → ℕ) (n : ℕ) :=
  (64*n^2+12) * (8*n^d)^2 * (addr d n+6) * (M n + 7) + 1

theorem bitbound {d n : ℕ} [NeZero n] (F : Address (addr d n) → Clause (Fin n))
    (width : ∀ q, (F q).length ≤ 3) (name : ℕ → V) (M : ℕ → ℕ)
    (bound : ∀ i < universeSize d n, codeLength (name i) ≤ M n) :
    codeLength (rename name (rename number (formula F))) ≤ upper d M n := by
  refine (formula_upper _ (M n) ?_ ?_).trans ?_
  · simp only [rename,List.forall_mem_map,List.length_map]
    rw [forall_mem_formula]
    constructor <;> intros <;> simp
  · simp only [rename,List.forall_mem_map]
    exact fun _ _ l _ => bound _ (small_number l.1)
  · rw [size_rename,size_rename]
    unfold upper
    have := table_ceiling d n
    grw [size_formula_le width, this]

def unary (d n : ℕ) := 2 * universeSize d n + 1
def binary (d n : ℕ) := 4 * (Nat.log 2 (universeSize d n)+1) + 1

theorem unary_bound (d n i : ℕ) (hi : i < universeSize d n) : codeLength (id i) ≤ unary d n := by
  rw [id_eq,codeLength_eq,size_enc_nat]
  unfold unary
  omega

theorem binary_bound (d n i : ℕ) (hi : i < universeSize d n) :
    codeLength (Binary.mk i) ≤ binary d n := by
  rw [codeLength_eq]
  change (enc ((List.range (i.log2+1)).map i.testBit)).size ≤ binary d n
  have small : ∀ b ∈ (List.range (i.log2+1)).map i.testBit, (enc b).size ≤ 3 :=
    fun b _ => (codeLength_eq b) ▸ bool_size b
  apply (size_enc_list_le small).trans
  rw [List.length_map,List.length_range,Nat.log2_eq_log_two]
  have := Nat.log_mono_right (b := 2) hi.le
  unfold binary
  omega

/-! ## The limits of changing units in the intermediate inequality -/

/-- Giving distinct natural numbers to k objects costs at least k² unary
bits in total. This also holds if the numbers are chosen optimally. -/
theorem distinct_names {α : Type} (s : Finset α) {f : α → ℕ} (hinj : Function.Injective f) :
    s.card^2 ≤ ∑ x ∈ s, (2*f x+1) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with empty | ne
    · simp [empty]
    obtain ⟨a,ha,maximal⟩ := s.exists_max_image f ne
    have size : s.card ≤ (Finset.range (f a+1)).card :=
      Finset.card_le_card_of_injOn f (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (maximal x hx)))
        hinj.injOn
    rw [Finset.card_range] at size
    have smaller := ih (s.erase a) (Finset.erase_ssubset ha)
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.card_erase_add_one ha]
    have diff := Finset.card_erase_add_one ha
    nlinarith

theorem literal_cost {C : Clause ℕ} {v : ℕ} {b : Bool} (mem : (v,b) ∈ C) :
    2*v+1 ≤ codeLength C := by
  induction C with
  | nil => simp at mem
  | cons l C ih =>
    rw [codeLength_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · rw [pair_size, codeLength_eq v, size_enc_nat]
      omega
    · have := ih h
      omega

theorem all_clauses {α : Type} [Fintype α] [Coded α] (Q : α → Clause ℕ) (tail : CNF ℕ) :
    (∑ y : α, codeLength (Q y)) ≤ codeLength (((allOf α).map Q) ++ tail) := by
  classical
  have eq : (allOf α).toFinset = Finset.univ := by ext; simp
  rw [← eq, List.sum_toFinset _ nodup_allOf]
  generalize allOf α = ys
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons, List.map_cons, List.cons_append, List.sum_cons, codeLength_cons]
    omega

/-- Select one copy and one sign in each pointer clause. The source
string cell is distinct for every triple (level, address, bit). Each
of these cells is written once per possible destination address. -/
theorem unary_floor {n ℓ : ℕ} (F : Address ℓ → Clause (Fin n)) :
    n^4*(2^ℓ)^3 ≤ codeLength (rename number (formula F)) := by
  classical
  let X := Fin n × Address ℓ × Fin n
  let Y := Fin n × Address ℓ × Address ℓ × Copy × Copy × Bool × Fin n × Bool
  let label (x : X) := number (stringBit (x.1.castSucc,x.2.1) default x.2.2)
  have apart : Function.Injective label := by
    rintro ⟨i,v,k⟩ ⟨j,w,l⟩ h
    change number (stringBit (i.castSucc,v) default k) = number (stringBit (j.castSucc,w) default l) at h
    obtain ⟨rfl,rfl,rfl⟩ : i = j ∧ v = w ∧ k = l := by
      simpa [stringBit,and_assoc] using number_injective h
    rfl
  let pack (p : X × Address ℓ) : Y :=
    (p.1.1,p.1.2.1,p.2,default,default,false,p.1.2.2,false)
  have unique : Function.Injective pack := by
    rintro ⟨⟨i,v,k⟩,a⟩ ⟨⟨j,w,l⟩,b⟩
    intro h
    exact congrArg (fun y : Y => (((y.1,y.2.1,y.2.2.2.2.2.2.1),y.2.2.1) : X × Address ℓ)) h
  let Q (y : Y) : Clause ℕ :=
    (pointerClause y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
      y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2).map fun l => (number l.1,l.2)
  have debit (p : X × Address ℓ) : 2*label p.1+1 ≤ codeLength (Q (pack p)) := by
    rcases p with ⟨⟨i,v,k⟩,w⟩
    apply literal_cost (b := !false)
    have h : (stringBit (i.castSucc,v) default k,!false) ∈
        pointerClause i v w default default false k false := by simp [pointerClause]
    exact List.mem_map_of_mem (f := fun l : Literal (Var n ℓ) => (number l.1,l.2)) h
  let sub := Finset.univ.map (⟨pack,unique⟩ : X × Address ℓ ↪ Y)
  simp only [rename,formula,List.map_append,List.map_map]
  refine le_trans ?_ (all_clauses Q _)
  calc
    n^4*(2^ℓ)^3 = (Finset.univ : Finset X).card^2 * 2^ℓ := by
      simp [X,Address,Fintype.card_fun]
      ring
    _ ≤ (∑ x : X, (2*label x+1)) * 2^ℓ := Nat.mul_le_mul_right _ (distinct_names _ apart)
    _ = ∑ p : X × Address ℓ, (2*label p.1+1) := by
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      simp [Address,Fintype.card_fun,Nat.mul_comm]
    _ ≤ ∑ p : X × Address ℓ, codeLength (Q (pack p)) := Finset.sum_le_sum (fun p _ => debit p)
    _ = ∑ y ∈ sub, codeLength (Q y) := by unfold sub; rw [Finset.sum_map] <;> rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ sub) fun _ _ _ => Nat.zero_le _

/-- The output-size exponent in the unary analysis is tight up to
logarithmic factors, even for a tiny input formula padded to depth n. -/
theorem encoded_lower (d n₀ : ℕ) (F : CNF ℕ) :
    64*(depth n₀ F)^(4+3*d) ≤ codeLength (withDegree d n₀ F) := by
  let n := depth n₀ F
  calc
    64*n^(4+3*d) = n^4*(4*n^d)^3 := by
      rw [pow_add, Nat.mul_comm 3 d, pow_mul]
      ring
    _ ≤ n^4*(2^addr d n)^3 := by gcongr; exact table_room d n
    _ ≤ _ := unary_floor _

theorem literal_lower (d n₀ : ℕ) (F : CNF ℕ) :
    (depth n₀ F)^(2+2*d) ≤ (withDegree d n₀ F).size := by
  let n := depth n₀ F
  have room := table_room d n
  unfold withDegree
  rw [size_rename]
  calc
    n^(2+2*d) = (n*n^d)^2 := by rw [pow_add, Nat.mul_comm 2 d, pow_mul, mul_pow]
    _ ≤ (n*2^addr d n)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left n (show n^d ≤ 2^addr d n by omega)) 2
    _ ≤ _ := le_size_formula

/-- This compares two numbers. It is not an upper bound on refutation
length. The certificate used by the paper is too small to reach an
encoded-length exponent at or above this cutoff through monotonicity. -/
theorem ceiling_comparison (d n k B : ℕ) (hd : 3 ≤ d) (n1 : 1 ≤ n) (hB : n^k ≤ B)
    (c : ℝ) (hc : 0 < c) (wide : ((d:ℝ)-2)/10 ≤ (k:ℝ)*c) :
    let ℓ := addr d n
    (2:ℝ) ^ (((n^d : ℕ) * (1/4) / (2+4*(n+2*ℓ))^2 : ℝ) ^ (1/10 : ℝ) / 5) <
      (2:ℝ) ^ (B : ℝ)^c := by
  let ℓ := addr d n
  have hn : (1:ℝ) ≤ n := by exact_mod_cast n1
  have npos : (0:ℝ) < n := by linarith
  let K : ℝ := 2+4*(n+2*ℓ)
  have big : (n:ℝ) ≤ K := by unfold K; linarith [Nat.cast_nonneg (α:=ℝ) ℓ]
  have kpos := npos.trans_le big
  have top : ((n^d : ℕ) * (1/4) / K^2 : ℝ) ≤ (n:ℝ)^(d-2) := by
    rw [Nat.cast_pow, div_le_iff₀ (by positivity : 0 < K^2)]
    calc
      (n:ℝ)^d*(1/4) ≤ (n:ℝ)^d := by linarith [show 0 ≤ (n:ℝ)^d by positivity]
      _ = (n:ℝ)^(d-2)*(n:ℝ)^2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ _ := by gcongr
  have bot : (n:ℝ)^k ≤ B := by exact_mod_cast hB
  apply Real.rpow_lt_rpow_of_exponent_lt one_lt_two
  calc
    _ ≤ ((n:ℝ)^(d-2))^(1/10:ℝ)/5 := by
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) top (by norm_num)) (by norm_num)
    _ < ((n:ℝ)^(d-2))^(1/10:ℝ) := by
      linarith [show 0 < ((n:ℝ)^(d-2))^(1/10:ℝ) by positivity]
    _ = (n:ℝ)^(((d:ℝ)-2)/10) := by
      rw [← Real.rpow_natCast_mul (by positivity), Nat.cast_sub (by omega : 2 ≤ d)]
      congr 1; push_cast; ring
    _ ≤ (n:ℝ)^((k:ℝ)*c) := Real.rpow_le_rpow_of_exponent_le hn wide
    _ = ((n:ℝ)^k)^c := by rw [← Real.rpow_natCast_mul (by positivity)]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) bot hc.le

theorem certificate_limit (d n₀ : ℕ) (F : CNF ℕ) (hd : 3 ≤ d)
    (c : ℝ) (hc : 0 < c) (wide : ((d:ℝ)-2)/10 ≤ (4+3*(d:ℝ))*c) :
    let n := depth n₀ F
    let ℓ := addr d n
    (2:ℝ) ^ (((n^d : ℕ) * (1/4) / (2+4*(n+2*ℓ))^2 : ℝ) ^ (1/10 : ℝ) / 5) <
      (2:ℝ) ^ (codeLength (withDegree d n₀ F) : ℝ)^c := by
  have bound := encoded_lower d n₀ F
  exact ceiling_comparison d (depth n₀ F) (4+3*d) _ hd (Nat.succ_pos _) (by omega)
    c hc (by push_cast; exact wide)

/-- The same method gives the other endpoint for the literal count and
for the binary encoding. The certificate falls short at equality too. -/
theorem binary_limit (d n₀ : ℕ) (F : CNF ℕ) (hd : 3 ≤ d)
    (c : ℝ) (hc : 0 < c) (wide : ((d:ℝ)-2)/10 ≤ (2+2*(d:ℝ))*c) :
    let n := depth n₀ F
    let ℓ := addr d n
    let S := (2:ℝ) ^ (((n^d : ℕ) * (1/4) / (2+4*(n+2*ℓ))^2 : ℝ) ^ (1/10 : ℝ) / 5)
    S < (2:ℝ) ^ ((withDegree d n₀ F).size : ℝ)^c ∧
      S < (2:ℝ) ^ (codeLength (rename Binary.mk (withDegree d n₀ F)) : ℝ)^c := by
  have bound := literal_lower d n₀ F
  have bits := formula_minimum (rename Binary.mk (withDegree d n₀ F))
  rw [size_rename] at bits
  constructor
  · exact ceiling_comparison d (depth n₀ F) (2+2*d) _ hd (Nat.succ_pos _) bound
      c hc (by push_cast; exact wide)
  · exact ceiling_comparison d (depth n₀ F) (2+2*d) _ hd (Nat.succ_pos _) (by omega)
      c hc (by push_cast; exact wide)

/-- In particular, replacing the paper's literal count by the unary tape
length in the last comparison of Theorem 11.7 fails for every n₀ and F. -/
theorem cubic_certificate (n₀ : ℕ) (F : CNF ℕ) :
    let n := depth n₀ F
    let ℓ := addressLength n
    (2:ℝ) ^ (((n^3 : ℕ) * (1/4) / (2+4*(n+2*ℓ))^2 : ℝ) ^ (1/10 : ℝ) / 5) <
      (2:ℝ) ^ (codeLength (reduce n₀ F) : ℝ)^(1/100:ℝ) :=
  certificate_limit 3 n₀ F le_rfl (1/100) (by norm_num) (by norm_num)

/-! ## Explicit approximation gaps in bits -/

/-- The no-case bound is stronger than a bit bound. It already applies
to the *number of lines*, even if a line is counted at unit cost. -/
def scale (c : ℝ) (B : ℕ) : ℝ := (42*B^2 : ℕ) * (2 : ℝ) ^ (B : ℝ) ^ c

def Separates (F : CNF V) (easy : Prop) (c : ℝ) : Prop :=
  ¬ F.Satisfiable ∧
  (∃ lines, ParityResolution.Refutation F.toLinear lines) ∧
  (easy → HasResolutionRefutation F (112 * F.size)) ∧
  (easy → ∃ lines, ParityResolution.Refutation F.toLinear lines ∧
      codeLength lines ≤ 42*(codeLength F)^2) ∧
  (¬easy → ∀ lines, ParityResolution.Refutation F.toLinear lines →
    scale c (codeLength F) < lines.length ∧ scale c (codeLength F) < codeLength lines)

def Large (d : ℕ) (M : ℕ → ℕ) (c : ℝ) :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, addr d n < n ∧ scale c (upper d M n) <
    (2:ℝ) ^ (((n^d : ℕ) * (1/4) / (2+4*(n+2*addr d n))^2 : ℝ) ^ (1/10 : ℝ) / 5)

set_option maxHeartbeats 3200000 in
theorem large_unary (d : ℕ) (hd : 3 ≤ d) (c : ℝ) (hc : 0 < c)
    (tiny : (4+3*(d:ℝ))*c < ((d:ℝ)-2)/10) : Large d (unary d) c := by
  have positive : (2:ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  unfold Large scale upper unary universeSize addr
  growth

set_option maxHeartbeats 3200000 in
theorem large_binary (d : ℕ) (hd : 3 ≤ d) (c : ℝ) (hc : 0 < c)
    (tiny : (2+2*(d:ℝ))*c < ((d:ℝ)-2)/10) : Large d (binary d) c := by
  have positive : (2:ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  unfold Large scale upper binary universeSize addr
  growth

theorem scale_mono {c : ℝ} (hc : 0 < c) {B D : ℕ} (le : B ≤ D) : scale c B ≤ scale c D := by
  unfold scale
  gcongr <;> norm_num

/-- Transfer the original lower and upper bounds, now allowing any fixed
polynomial table degree and either representation of the variable names. -/
theorem transfer {d : ℕ} (hd : 3 ≤ d) {c : ℝ} (hc : 0 < c) (name : ℕ → V) (inj : Function.Injective name)
    (M : ℕ → ℕ) (bound : ∀ n i, i < universeSize d n → codeLength (name i) ≤ M n)
    (large : Large d M c) :
    ∃ n₀ : ℕ, ∀ F : CNF ℕ, F.WidthAtMost 3 →
      F.size ≤ (rename name (withDegree d n₀ F)).size ∧ Separates (rename name (withDegree d n₀ F)) F.Satisfiable c := by
  obtain ⟨n₀,large⟩ := large
  refine ⟨n₀,fun F width => ?_⟩
  let n := depth n₀ F
  let G := table n (addr d n) F
  obtain ⟨few,exp⟩ := large n (by unfold n depth; omega)
  have room := table_room d n
  have fits : F.length ≤ 2^addr d n := by
    have : F.length ≤ n := by unfold n depth; omega
    have := Nat.le_self_pow (show d ≠ 0 by omega) n
    omega
  let R := rename name (rename number (formula G))
  have enough : F.size ≤ R.size := by
    unfold R
    rw [size_rename, size_rename]
    calc F.size ≤ n := by unfold n depth; omega
         _ ≤ n*2^addr d n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
         _ ≤ (n*2^addr d n)^2 := Nat.le_self_pow two_ne_zero _
         _ ≤ _ := le_size_formula
  have unsat : ¬R.Satisfiable :=
    mt (satisfiable_of_rename _) (mt (satisfiable_of_rename _) (formula_unsatisfiable few))
  have sol : F.Satisfiable ↔ ∃ a, ∀ q, (G q).Holds a := satisfiable_iff_table fits (lt_depth n₀ F)
  have cheap : F.Satisfiable → HasResolutionRefutation R (112 * R.size) := by
    intro yes
    obtain ⟨a,ok⟩ := sol.1 yes
    unfold R
    rw [size_rename,size_rename]
    exact hasResolutionRefutation_rename _ (hasResolutionRefutation_rename _ (short_refutation a (Nat.succ_pos _) ok))
  refine ⟨enough,unsat,ParityResolution.refutable_iff.2 unsat,cheap,fun yes => easy_bits (cheap yes),
    fun no => ?_⟩
  · have impossible : ∀ a, ∃ q, ¬(G q).Holds a := by simpa using mt sol.2 no
    have lower := needsSize_rename name inj (needsSize_rename number number_injective
      (no_short_refutation impossible room))
    have bits := bitbound G (length_table_le width) name M (bound n)
    intro lines refutes
    have strict : scale c (codeLength R) < lines.length :=
      (scale_mono hc bits).trans_lt (exp.trans_le (lower lines refutes))
    have write : lines.length ≤ codeLength lines := codeLength_eq lines ▸ (length_lt_size_enc lines).le
    exact ⟨strict,strict.trans_le (Nat.cast_le.2 write)⟩

def From3CNF (c : ℝ) (r : CNF ℕ → CNF V) :=
  PolyTime r ∧ ∀ F : CNF ℕ, F.WidthAtMost 3 → F.size ≤ (r F).size ∧ Separates (r F) F.Satisfiable c

theorem unary_degree (d : ℕ) (hd : 3 ≤ d) (c : ℝ) (hc : 0 < c)
    (tiny : (4+3*(d:ℝ))*c < ((d:ℝ)-2)/10) :
    ∃ n₀ : ℕ, From3CNF c (withDegree d n₀) := by
  obtain ⟨n₀,spec⟩ := transfer hd hc id Function.injective_id (unary d) (unary_bound d)
    (large_unary d hd c hc tiny)
  have identity (F : CNF ℕ) : rename id F = F := by simp [rename]
  simp only [identity] at spec
  exact ⟨n₀,polyTime_withDegree d n₀,spec⟩

theorem binary_degree (d : ℕ) (hd : 3 ≤ d) (c : ℝ) (hc : 0 < c)
    (tiny : (2+2*(d:ℝ))*c < ((d:ℝ)-2)/10) :
    ∃ n₀ : ℕ, From3CNF c (fun F => rename Binary.mk (withDegree d n₀ F)) := by
  obtain ⟨n₀,spec⟩ := transfer hd hc Binary.mk (fun _ _ h => Binary.mk.inj h)
    (binary d) (binary_bound d) (large_binary d hd c hc tiny)
  have fast := polyTime_withDegree d n₀
  exact ⟨n₀,by polytime,spec⟩

theorem unary_tape (c : ℝ) (hc : 0 < c) (tiny : c < 1/130) :
    ∃ n₀ : ℕ, From3CNF c (reduce n₀) :=
  unary_degree 3 le_rfl c hc (by push_cast; linarith)

theorem binary_tape (c : ℝ) (hc : 0 < c) (tiny : c < 1/80) :
    ∃ n₀ : ℕ, From3CNF c (fun F => rename Binary.mk (reduce n₀ F)) :=
  binary_degree 3 le_rfl c hc (by push_cast; linarith)

theorem bigger_table :
    ∃ n₀ : ℕ, From3CNF (1/100) (withDegree 4 n₀) :=
  unary_degree 4 (by decide) _ (by norm_num) (by norm_num)

/-- The original literal-count statement with the stronger range c < 1/80.
The binary renaming is undone for this corollary, so the output and the
refutation syntax here are precisely those of note 174. -/
theorem strengthened_literal (c : ℝ) (hc : 0 < c) (tiny : c < 1/80) :
    ∃ n₀ : ℕ, PolyTime (reduce n₀) ∧ ∀ F : CNF ℕ, F.WidthAtMost 3 →
      let Φ := reduce n₀ F
      F.size ≤ Φ.size ∧ ¬Φ.Satisfiable ∧
      (F.Satisfiable → HasResolutionRefutation Φ (112 * Φ.size)) ∧
      (¬F.Satisfiable → NeedsSize Φ.toLinear (2 ^ (Φ.size : ℝ)^c)) := by
  obtain ⟨n₀,_,spec⟩ := binary_tape c hc tiny
  refine ⟨n₀,polyTime_reduce n₀,fun F width => ?_⟩
  let R := reduce n₀ F
  let E := rename Binary.mk R
  have undo : rename Binary.val E = R := rename_rename Binary.mk (fun _ _ _ _ => rfl)
  obtain ⟨longer,unsat,_,cheap,_,hard⟩ := spec F width
  have size : E.size = R.size := size_rename Binary.mk
  refine ⟨longer.trans_eq size,fun sat => ?_,fun yes => ?_,fun no => ?_⟩
  · apply unsat
    exact satisfiable_of_rename Binary.val (by rwa [undo])
  · have got := hasResolutionRefutation_rename Binary.val (cheap yes)
    change HasResolutionRefutation (rename Binary.val E) (112 * (E.size : ℝ)) at got
    rwa [undo,size] at got
  · apply needsSize_of_rename Binary.mk
    intro lines refutes
    have lo := formula_minimum E
    have pos := codeLength_pos E
    have le : (R.size : ℝ) ≤ codeLength E := by exact_mod_cast (show R.size ≤ codeLength E by omega)
    have one : (1:ℝ) ≤ ((42*(codeLength E)^2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 42*(codeLength E)^2 from Nat.succ_le_of_lt (by positivity))
    refine le_trans ?_ (hard no lines refutes).1.le
    exact le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (Real.rpow_le_rpow (Nat.cast_nonneg _) le hc.le))
      (le_mul_of_one_le_left (by positivity) one)

/-- The threshold is computed in polynomial time from the actual reduction.
Every instance has a parity refutation, including the no cases. -/
def BitHard (V : Type) [Coded V] (c : ℝ) : Prop :=
  ∀ L ∈ NP, ∃ r : List Bool → CNF V, PolyTime r ∧
    (PolyTime fun x => 42*(codeLength (r x))^2) ∧ ∀ x : List Bool,
    x.length ≤ codeLength (r x) ∧ Separates (r x) (x ∈ L) c

theorem hardness {c : ℝ} {r : CNF ℕ → CNF V} (red : From3CNF c r) : BitHard V c := by
  obtain ⟨fast,spec⟩ := red
  intro L hL
  obtain ⟨F,fastF,width,cook⟩ := (mem_iff_pIn.1 hL).exists_cnf
  replace fastF := fastF.polyTime
  let f (x : List Bool) := pad (F x) x.length
  let g (x : List Bool) := r (f x)
  have quick : PolyTime g := by unfold g f; polytime
  refine ⟨g,quick,by polytime,fun x => ?_⟩
  have enough : x.length ≤ (f x).size := by simp [f,pad,CNF.size]; omega
  obtain ⟨longer,gap⟩ := spec (f x)
    (List.forall_mem_append.2 ⟨fun C hC => (width x C hC).1.le, by simp⟩)
  have iff : (f x).Satisfiable ↔ x ∈ L := satisfiable_pad.trans (cook x).symm
  rw [iff] at gap
  have bit := formula_minimum (r (f x))
  exact ⟨by unfold g; omega,gap⟩

theorem unary_hard (c : ℝ) (hc : 0 < c) (tiny : c < 1/130) : BitHard ℕ c :=
  let ⟨_,r⟩ := unary_tape c hc tiny
  hardness r

theorem binary_hard (c : ℝ) (hc : 0 < c) (tiny : c < 1/80) : BitHard (Binary ℕ) c :=
  let ⟨_,r⟩ := binary_tape c hc tiny
  hardness r

/-- With the same construction, increasing the fixed degree brings the exponent
arbitrarily close to 1/30 in unary or 1/20 in binary. -/
theorem arbitrary_degree (c : ℝ) (hc : 0 < c) (a b : ℕ) (h : 10*(b:ℝ)*c < 1) :
    ∃ d : ℕ, 3 ≤ d ∧ ((a:ℝ)+(b:ℝ)*d)*c < ((d:ℝ)-2)/10 := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((10*(a:ℝ)*c+2)/(1-10*b*c))
  let d := m + 3
  have pos : (0:ℝ) < 1-10*b*c := by linarith
  have hd : (m:ℝ) ≤ d := by exact_mod_cast (show m ≤ d by omega)
  have := (div_lt_iff₀ pos).mp (hm.trans_le hd)
  exact ⟨d,by omega,by nlinarith only [this]⟩

theorem extended_unary (c : ℝ) (hc : 0 < c) (tiny : c < 1/30) : BitHard ℕ c := by
  obtain ⟨d,hd,less⟩ := arbitrary_degree c hc 4 3 (by push_cast; linarith)
  obtain ⟨_,red⟩ := unary_degree d hd c hc (by push_cast at less; exact less)
  exact hardness red

theorem extended_binary (c : ℝ) (hc : 0 < c) (tiny : c < 1/20) : BitHard (Binary ℕ) c := by
  obtain ⟨d,hd,less⟩ := arbitrary_degree c hc 2 2 (by push_cast; linarith)
  obtain ⟨_,red⟩ := binary_degree d hd c hc (by push_cast at less; exact less)
  exact hardness red

/-- The original theorem with its original statement and degree 3. -/
theorem recover_proof_search : DenseCNF.ProofSearch := by
  obtain ⟨n₀,fast,spec⟩ := strengthened_literal (1/100) (by norm_num) (by norm_num)
  refine ⟨reduce n₀,112,fast,fun F width => ?_⟩
  obtain ⟨le,unsat,short,long⟩ := spec F width
  exact ⟨Nat.cast_le.2 le,unsat,short,long⟩

/-- The original approximation specification, witnessed by c = 1/31 and
the polynomial-time threshold 42 B², B being the formula's encoded length. -/
theorem recover_hardness : DenseCNF.HardToApproximate := by
  refine ⟨1/31,by norm_num,fun L hL => ?_⟩
  obtain ⟨r,fast,threshold,spec⟩ := extended_unary (1/31) (by norm_num) (by norm_num) L hL
  refine ⟨fun x => (r x,42*(codeLength (r x))^2),by polytime,fun x => ?_⟩
  obtain ⟨_,unsat,_,_,short,long⟩ := spec x
  refine ⟨unsat,fun yes => ?_,fun no lines proof => ?_⟩
  · obtain ⟨lines,proof,bits⟩ := short yes
    have le : lines.length ≤ codeLength lines := codeLength_eq lines ▸ (length_lt_size_enc lines).le
    exact ⟨lines,proof,le.trans bits⟩
  · have minsize := formula_minimum (r x)
    have le : (r x).size ≤ codeLength (r x) := by omega
    refine lt_of_le_of_lt ?_ (long no lines proof).1
    unfold scale
    gcongr <;> norm_num

#print axioms literal_lower
#print axioms binary_limit
#print axioms encoded_lower
#print axioms certificate_limit
#print axioms cubic_certificate
#print axioms recover_proof_search
#print axioms recover_hardness
#print axioms cubic
#print axioms bigger_table
#print axioms extended_unary
#print axioms extended_binary
#print axioms budget
#print axioms bitbound
#print axioms large_unary
#print axioms large_binary
#print axioms transfer
#print axioms unary_tape
#print axioms binary_tape
#print axioms strengthened_literal
#print axioms unary_hard
#print axioms binary_hard
end DenseCNF.Search.BitGap
end
