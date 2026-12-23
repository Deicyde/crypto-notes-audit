import BitGap

/-!
# Note 174. Charge for the whole output pair

Let B be the formula's encoded length, let S = 42 B², and let P be the
encoded length of (formula, S). This file measures the approximation factor
against P. Each language in NP reduces to an actual pair written in polynomial
time. Both the variable encoding and the threshold encoding matter.
-/

noncomputable section
namespace DenseCNF.Search.PairCost
open Complexity ProofSystems BitGap

variable {V A : Type} [Coded V] [Coded A]

def threshold (B : ℕ) : ℕ := 42 * B^2

def pack (write : ℕ → A) (F : CNF V) : CNF V × A :=
  (F, write (threshold (codeLength F)))

/-- The unary natural number s uses exactly 2s+1 bits. The pair costs
one more bit in addition to those of its components. -/
theorem unary_exact (F : CNF V) :
    codeLength (pack id F) = codeLength F + 84*(codeLength F)^2 + 2 := by
  rw [pack, pair_size, id_eq, codeLength_eq (threshold _), size_enc_nat]
  unfold threshold
  ring

/-- Digits in the shared encoding are tagged list entries. Each zero
costs two bits, each one costs four, and one bit terminates the list. -/
theorem digit_list (ds : List Bool) :
    codeLength ds = 2*ds.length + 2*ds.count true + 1 := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    rw [codeLength_cons, List.length_cons, ih]
    cases b
    · rw [show codeLength false = 1 by rfl, List.count_cons_of_ne (by decide)]
      omega
    · rw [show codeLength true = 3 by rfl, List.count_cons_self]
      omega

def digits (s : ℕ) := (List.range (s.log2+1)).map s.testBit

theorem binary_exact (F : CNF V) :
    let B := codeLength F
    let s := threshold B
    codeLength (pack Binary.mk F) =
      B + 2*(Nat.log 2 s+1) + 2*(digits s).count true + 2 := by
  dsimp only
  rw [pack, pair_size]
  have cost (s : ℕ) : codeLength (Binary.mk s) = codeLength (digits s) := rfl
  rw [cost, digit_list]
  have len (s : ℕ) : (digits s).length = Nat.log 2 s + 1 := by
    simp [digits,Nat.log2_eq_log_two]
  rw [len]
  omega

theorem binary_upper (F : CNF V) :
    let B := codeLength F
    codeLength (pack Binary.mk F) ≤ B + 4*(Nat.log 2 (threshold B)+1) + 2 := by
  dsimp only
  rw [binary_exact]
  have bound := List.count_le_length (a := true) (l := digits (threshold (codeLength F)))
  have len (s : ℕ) : (digits s).length = Nat.log 2 s + 1 := by
    simp [digits,Nat.log2_eq_log_two]
  rw [len] at bound
  omega

theorem formula_lt_pair (write : ℕ → A) (F : CNF V) :
    codeLength F < codeLength (pack write F) := by
  rw [pack,pair_size]
  omega

/-- This is the exact arithmetic obstruction to keeping the old exponent
by mere comparison. The inequality is about the two scales, independently
of how long the shortest refutation actually is. -/
theorem unary_obstruction (F : CNF V) {c e : ℝ} (hc : 0 < c) (he : e ≤ 2*c) :
    (codeLength F : ℝ)^e < (codeLength (pack id F) : ℝ)^c := by
  have one : (1:ℝ) ≤ codeLength F := by exact_mod_cast codeLength_pos F
  have big : (codeLength F)^2 < codeLength (pack id F) := by rw [unary_exact]; omega
  calc
    _ ≤ (codeLength F : ℝ)^(2*c) := Real.rpow_le_rpow_of_exponent_le one he
    _ = ((codeLength F : ℝ)^2)^c := by
      rw [← Real.rpow_natCast_mul (by positivity)]
      norm_num
    _ < _ := Real.rpow_lt_rpow (by positivity) (by exact_mod_cast big) hc

theorem binary_obstruction (F : CNF V) {c e : ℝ} (hc : 0 < c) (he : e ≤ c) :
    (codeLength F : ℝ)^e < (codeLength (pack Binary.mk F) : ℝ)^c := by
  have one : (1:ℝ) ≤ codeLength F := by exact_mod_cast codeLength_pos F
  exact (Real.rpow_le_rpow_of_exponent_le one he).trans_lt
    (Real.rpow_lt_rpow (by positivity) (Nat.cast_lt.mpr (formula_lt_pair Binary.mk F)) hc)

/-- A full pair is a gap instance. The threshold is decoded from its second
component. Both proof bits and proof lines are bounded in the hard case. -/
def PairGap (read : A → ℕ) (p : CNF V × A) (easy : Prop) (c : ℝ) : Prop :=
  let F := p.1
  let s := read p.2
  let gap := (s : ℝ) * (2 : ℝ) ^ (codeLength p : ℝ)^c
  s = threshold (codeLength F) ∧
  ¬F.Satisfiable ∧
  (∃ lines, ParityResolution.Refutation F.toLinear lines) ∧
  (easy → HasResolutionRefutation F (112 * F.size)) ∧
  (easy → ∃ lines, ParityResolution.Refutation F.toLinear lines ∧ codeLength lines ≤ s) ∧
  (¬easy → ∀ lines, ParityResolution.Refutation F.toLinear lines →
    gap < lines.length ∧ gap < codeLength lines)

/-- The actual reduction outputs the pair, with all inputs covered. -/
def PairHard (V : Type) [Coded V] (read : A → ℕ) (c : ℝ) : Prop :=
  ∀ L ∈ NP, ∃ r : List Bool → CNF V × A, PolyTime r ∧ ∀ x : List Bool,
    x.length ≤ codeLength (r x).1 ∧ codeLength (r x).1 < codeLength (r x) ∧
    PairGap read (r x) (x ∈ L) c

theorem convert {F : CNF V} {easy : Prop} {e c : ℝ}
    (write : ℕ → A) (read : A → ℕ) (undo : ∀ s, read (write s) = s)
    (spec : Separates F easy e)
    (cost : (codeLength (pack write F) : ℝ)^c ≤ (codeLength F : ℝ)^e) :
    PairGap read (pack write F) easy c := by
  obtain ⟨unsat,refutable,short,bits,long⟩ := spec
  have value : read (pack write F).2 = threshold (codeLength F) := undo _
  unfold PairGap
  dsimp only
  rw [value]
  refine ⟨rfl,unsat,refutable,short,bits,fun no lines proof => ?_⟩
  have compare : (threshold (codeLength F) : ℝ) * (2 : ℝ) ^ (codeLength (pack write F) : ℝ)^c ≤
      scale e (codeLength F) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two cost) (Nat.cast_nonneg _)
  have lower := long no lines proof
  exact ⟨compare.trans_lt lower.1,compare.trans_lt lower.2⟩

/-- Prefix the source by N zero bits, and first reduce the language which
drops those N bits. This forces B ≥ N even on the empty source string. -/
theorem transfer {e c : ℝ} (hard : BitHard V e)
    (write : ℕ → A) (read : A → ℕ) (undo : ∀ s, read (write s) = s) (fast : PolyTime write)
    (eventual : ∃ N : ℕ, ∀ F : CNF V, N ≤ codeLength F →
      (codeLength (pack write F) : ℝ)^c ≤ (codeLength F : ℝ)^e) :
    PairHard V read c := by
  obtain ⟨N,eventual⟩ := eventual
  intro L hL
  let K : Lang := {y | y.drop N ∈ L}
  have hK : K ∈ NP :=
    mem_iff_pIn.2 (PIn.of_mem (f := fun y : List Bool => y.drop N) hL (by ptime))
  obtain ⟨r,quick,fee,spec⟩ := hard K hK
  let padded (x : List Bool) := List.replicate N false ++ x
  refine ⟨fun x => pack write (r (padded x)),?_,fun x => ?_⟩
  · unfold pack threshold padded
    polytime
  · have eq : padded x ∈ K ↔ x ∈ L := by
      change (List.replicate N false ++ x).drop N ∈ L ↔ _
      rw [List.drop_left' List.length_replicate]
    obtain ⟨size,gap⟩ := spec (padded x)
    rw [eq] at gap
    rw [show (padded x).length = N + x.length by simp [padded]] at size
    exact ⟨le_of_add_le_right size,formula_lt_pair write _,convert write read undo gap
      (eventual _ (le_of_add_le_left size))⟩

theorem unary_threshold {e c : ℝ} (hard : BitHard V e) (hc : 0 < c) (less : 2*c < e) :
    PairHard V (id : ℕ → ℕ) c := by
  obtain ⟨N,large⟩ : ∃ N : ℕ, ∀ B ≥ N,
      ((B + 84*B^2 + 2 : ℕ) : ℝ)^c ≤ (B : ℝ)^e := by growth
  apply transfer hard id id (fun _ => rfl) (by polytime)
  refine ⟨N,fun F big => ?_⟩
  rw [unary_exact]
  exact large _ big

theorem binary_threshold {e c : ℝ} (hard : BitHard V e) (hc : 0 < c) (less : c < e) :
    PairHard V (Binary.val : Binary ℕ → ℕ) c := by
  obtain ⟨N,large⟩ : ∃ N : ℕ, ∀ B ≥ N,
      ((B + 4*(Nat.log 2 (42*B^2)+1) + 2 : ℕ) : ℝ)^c ≤ (B : ℝ)^e := by growth
  apply transfer hard Binary.mk Binary.val (fun _ => rfl) (by polytime)
  refine ⟨N,fun F big => ?_⟩
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (binary_upper F)) hc.le).trans
    (large _ big)

/-- Each interval is open. The exponent limit is preserved for binary
thresholds and divided by two for unary thresholds. -/
def Ranges (V : Type) [Coded V] (limit : ℝ) : Prop :=
  (∀ c : ℝ, 0 < c → c < limit → PairHard V (Binary.val : Binary ℕ → ℕ) c) ∧
  (∀ c : ℝ, 0 < c → c < limit/2 → PairHard V (id : ℕ → ℕ) c)

theorem ranges {limit : ℝ} (hard : ∀ e : ℝ, 0 < e → e < limit → BitHard V e) :
    Ranges V limit := by
  constructor
  · intro c hc small
    obtain ⟨e,ce,el⟩ := exists_between small
    exact binary_threshold (hard e (hc.trans ce) el) hc ce
  · intro c hc small
    obtain ⟨e,ce,el⟩ := exists_between (by linarith : 2*c < limit)
    exact unary_threshold (hard e (by linarith) el) hc ce

theorem cubic_unary_names : Ranges ℕ (1/130) := ranges unary_hard
theorem cubic_binary_names : Ranges (Binary ℕ) (1/80) := ranges binary_hard
theorem extended_unary_names : Ranges ℕ (1/30) := ranges extended_unary
theorem extended_binary_names : Ranges (Binary ℕ) (1/20) := ranges extended_binary

#print axioms unary_exact
#print axioms binary_exact
#print axioms binary_upper
#print axioms unary_obstruction
#print axioms binary_obstruction
#print axioms convert
#print axioms transfer
#print axioms unary_threshold
#print axioms binary_threshold
#print axioms ranges
#print axioms cubic_unary_names
#print axioms cubic_binary_names
#print axioms extended_unary_names
#print axioms extended_binary_names

end DenseCNF.Search.PairCost
end
