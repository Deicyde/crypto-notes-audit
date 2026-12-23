import RamLinearTime.Background.Growth
import RamLinearTime.Background.Polynomial

/-!
The smallest possible verifier width for a fixed, nonconstant computation.
For d ≥ 3 the minimum multiplier is 2 before the repair and d afterwards.
-/
namespace RamLinearTime.ThirdCell

open Complexity.WordRAM

def source : Machine := ⟨[.const 0 2, .input 0 0, .print 0], 0⟩

/-- Check n > 2 and x[2] = 1. At length two the value read from slot 4
can be a certificate or test word and is suppressed by the length check. -/
def verifier (f : ℕ) : Machine :=
  ⟨[.input 0 0, .const 1 2, .op .less 0 1 0, .const 2 4, .input 2 2, .const 3 1,
    .op .xor 2 2 3, .op .less 2 2 3, .op .mul 0 0 2, .print 0], f⟩

def yes : Input := ⟨[0,0,1], by decide, by simp⟩
def no : Input := ⟨[0,0,0], by decide, by simp⟩

/-- Indexed by certificate length so the necessity proof also covers C=0. -/
def Body (M V : Machine) (K : ℕ) (x : Input) (t m : ℕ) : Prop :=
    let w := V.wordLength x.entries
    let Says (y : List ℕ) (u answer : ℕ) := V.program.Outputs w ([x.length, t] ++ x.entries ++ y ++ [u]) [] [answer] (K * m)
    (∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, Says y u 1 ∨ Says y u 0) ∧
    (M.Outputs x.entries [1] t ↔ ∃ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, Says y u 1)

theorem same_run (p : Program) (w : ℕ) (front a b : List ℕ)
    (big : 2 ^ w ≤ front.length) (eq : a.length = b.length) (r : List ℕ) (s : ℕ) :
    p.run w (front ++ a) r s = p.run w (front ++ b) r s := by
  have len : (front ++ a).length = (front ++ b).length := by simp [eq]
  have cell (i : BitVec w) : (front ++ a).getD i.toNat 0 = (front ++ b).getD i.toNat 0 := by
    have hi := Nat.lt_of_lt_of_le i.isLt big
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [Program.run, ih]
    split
    · rename_i instr h
      cases instr <;> simp only [Instr.exec, cell, len]
    · rfl

theorem size_le_scale (x : List ℕ) : x.length ≤ scale x := by
  unfold scale
  generalize x.length = n
  induction x with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem raw_width (x : Input) : x.length < 2 ^ source.wordLength x.entries :=
  Nat.lt_of_le_of_lt (size_le_scale _) (by
    change scale x.entries < 2 ^ (1 * ((scale x.entries).log2 + 1))
    rw [Nat.one_mul]
    exact Nat.lt_log2_self)

theorem third_small (x : Input) : x.entries.getD 2 0 < x.length := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : 2 < x.entries.length
  · rw [List.getElem?_eq_getElem h]
    exact x.small _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) x.two_le

theorem source_stopped (x : Input) (k : ℕ) (w : ℕ) :
    source.program.run w x.entries [] (k+3) = source.program.run w x.entries [] 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_add, Program.run, ih]
    rfl

theorem source_iff (x : Input) (t : ℕ) (ht : x.length ≤ t) :
    source.Outputs x.entries [1] t ↔ x.entries.getD 2 0 = 1 := by
  have n : 2 ≤ x.length := x.two_le
  by_cases late : 3 ≤ t
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' late
    let w := source.wordLength x.entries
    have addr : (BitVec.ofNat w 2).toNat = 2 :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt n (raw_width x))
    have small := Nat.lt_trans (third_small x) (raw_width x)
    unfold Machine.Outputs Program.Outputs
    rw [source_stopped x k]
    change (3 ≤ 3 ∧ [(BitVec.ofNat w (x.entries.getD (BitVec.ofNat w 2).toNat 0)).toNat] = [1]) ↔ _
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    simp
  · have eq : t = 2 := by omega
    have short : x.entries.length ≤ 2 := by change x.length ≤ 2; omega
    subst t
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none short]
    change (3 ≤ 2 ∧ _ = _) ↔ (0 : ℕ) = 1
    simp

/-- The first four array positions force equal runs. The differing third
word of x is at position 4, just outside the range 0 through 3. -/
theorem need_width (V : Machine) (K t m : ℕ) (late : 3 ≤ t)
    (hyes : Body source V K yes t m) (hno : Body source V K no t m) :
    1 ≤ V.factor := by
  by_cases narrow : V.factor = 0
  · have accept : source.Outputs yes.entries [1] t := (source_iff yes t late).2 rfl
    have reject : ¬source.Outputs no.entries [1] t := by
      rw [source_iff no t late]
      decide
    apply False.elim
    apply reject
    apply hno.2.mpr
    obtain ⟨y, hy, hpass⟩ := hyes.2.mp accept
    have wy : V.wordLength yes.entries = 2 := by rw [Machine.wordLength, narrow]; rfl
    have wn : V.wordLength no.entries = 2 := by rw [Machine.wordLength, narrow]; rfl
    rw [wy] at hy hpass
    rw [wn]
    refine ⟨y, hy, ?_⟩
    intro u hu
    have good := hpass u hu
    change V.program.Outputs 2 ([3,t,0,0] ++ (1 :: (y ++ [u]))) [] [1] (K*m) at good
    change V.program.Outputs 2 ([3,t,0,0] ++ (0 :: (y ++ [u]))) [] [1] (K*m)
    unfold Program.Outputs at good ⊢
    rw [same_run V.program 2 [3,t,0,0] (0 :: (y ++ [u])) (1 :: (y ++ [u])) (Nat.le_refl _) rfl]
    exact good
  · omega

theorem wide {f : ℕ} (hf : 1 ≤ f) (x : Input) :
    x.length < 2 ^ (verifier f).wordLength x.entries ∧ 4 < 2 ^ (verifier f).wordLength x.entries := by
  have cap : x.length < 2 ^ ((scale x.entries).log2 + 1) :=
    Nat.lt_of_le_of_lt (size_le_scale _) Nat.lt_log2_self
  have two : 2 ≤ x.length := x.two_le
  have wle : 2 ^ (2 * ((scale x.entries).log2 + 1)) ≤ 2 ^ (verifier f).wordLength x.entries :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (show 2 ≤ f + 1 by omega))
  refine And.imp (fun h => Nat.lt_of_lt_of_le h wle) (fun h => Nat.lt_of_lt_of_le h wle) ?_
  rw [Nat.mul_comm, Nat.pow_mul]
  exact ⟨Nat.lt_of_lt_of_le cap (Nat.le_self_pow (by decide) _),
    Nat.lt_of_lt_of_le (by decide : 4 < 3 ^ 2) (Nat.pow_le_pow_left (by omega) 2)⟩

theorem stopped (f : ℕ) (z : List ℕ) (k w : ℕ) :
    (verifier f).program.run w z [] (k+10) = (verifier f).program.run w z [] 10 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_add, Program.run, ih]
    rfl

def read (w : ℕ) (z : List ℕ) (i : BitVec w) := BitVec.ofNat w (z.getD i.toNat 0)

def answer (w : ℕ) (z : List ℕ) :=
  let bit := Op.less.eval (BitVec.ofNat w 2) (read w z 0)
  let mask := read w z (BitVec.ofNat w 4) ^^^ BitVec.ofNat w 1
  (bit * Op.less.eval mask (BitVec.ofNat w 1)).toNat

theorem actual (f w : ℕ) (z : List ℕ) (T : ℕ) (ten : 10 ≤ T) :
    (verifier f).program.Outputs w z [] [answer w z] T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ten
  unfold Program.Outputs
  rw [stopped]
  exact ⟨Nat.le_refl 10, rfl⟩

theorem small_mask {w : ℕ} (a : BitVec w) (big : 1 < 2 ^ w) :
    (a ^^^ BitVec.ofNat w 1) < BitVec.ofNat w 1 ↔ a.toNat = 1 := by
  have one : (BitVec.ofNat w 1).toNat = 1 := Nat.mod_eq_of_lt big
  rw [BitVec.lt_def, one, Nat.lt_one_iff, ← BitVec.toNat_zero (w := w), BitVec.toNat_inj,
    BitVec.xor_eq_zero_iff, BitVec.toNat_eq, one]

theorem value {f : ℕ} (hf : 1 ≤ f) (x : Input) (t u : ℕ) (y : List ℕ) :
    answer ((verifier f).wordLength x.entries) ([x.length,t] ++ x.entries ++ y ++ [u]) =
      if x.entries.getD 2 0 = 1 then 1 else 0 := by
  let w := (verifier f).wordLength x.entries
  let z := [x.length,t] ++ x.entries ++ y ++ [u]
  have big : 4 < 2 ^ w := (wide hf x).2
  have cap : x.length < 2 ^ w := (wide hf x).1
  have one : 1 < 2 ^ w := by omega
  have b1 : (1 : BitVec w).toNat = 1 := Nat.mod_eq_of_lt one
  have h2 : (BitVec.ofNat w 2).toNat = 2 := Nat.mod_eq_of_lt (by omega)
  have h4 : (BitVec.ofNat w 4).toNat = 4 := Nat.mod_eq_of_lt big
  have h0 : (read w z 0).toNat = x.length := Nat.mod_eq_of_lt cap
  have first : BitVec.ofNat w 2 < read w z 0 ↔ 2 < x.length := by
    rw [BitVec.lt_def, h2, h0]
  change answer w z = _
  unfold answer
  simp only [Op.eval, first, small_mask _ one]
  by_cases plenty : 2 < x.length
  · have hh : (read w z (BitVec.ofNat w 4)).toNat = x.entries.getD 2 0 := by
      unfold read
      rw [h4]
      change (BitVec.ofNat w (((x.entries ++ y) ++ [u]).getD 2 0)).toNat = _
      have inner : 2 < x.entries.length := plenty
      have outer : 2 < (x.entries ++ y).length := by rw [List.length_append]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left outer, List.getElem?_append_left inner,
        ← List.getD_eq_getElem?_getD]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (third_small x) cap)
    rw [ite_eq_left plenty, hh]
    split
    · exact (congrArg BitVec.toNat (BitVec.one_mul (1 : BitVec w))).trans b1
    · exact (congrArg BitVec.toNat (BitVec.one_mul (0 : BitVec w))).trans (BitVec.toNat_zero)
  · have few : x.entries.length ≤ 2 := Nat.le_of_not_gt plenty
    rw [ite_eq_right plenty, List.getD_eq_getElem?_getD, List.getElem?_eq_none few]
    simp

theorem verifies {f : ℕ} (hf : 1 ≤ f) (x : Input) (t m : ℕ) (ht : x.length ≤ t) (hm : 1 ≤ m) :
    Body source (verifier f) 10 x t m := by
  let w := (verifier f).wordLength x.entries
  have out (y : List ℕ) (u : ℕ) :
      (verifier f).program.Outputs w ([x.length,t] ++ x.entries ++ y ++ [u]) []
        [if x.entries.getD 2 0 = 1 then 1 else 0] (10*m) := by
    rw [← value hf x t u y]
    exact actual f _ _ _ (Nat.le_mul_of_pos_right _ hm)
  constructor
  · intro y _ u _
    have h := out y u
    split at h
    · exact Or.inl h
    · exact Or.inr h
  · rw [source_iff x t ht]
    constructor
    · intro h
      refine ⟨List.replicate m 0, ⟨List.length_replicate, ?_⟩, ?_⟩
      · intro a ha
        have h0 := (List.mem_replicate.mp ha).2
        rw [h0]
        exact Nat.two_pow_pos _
      · intro u _
        have result := out (List.replicate m 0) u
        rw [ite_eq_left h] at result
        exact result
    · rintro ⟨y, _, allPass⟩
      have good := (allPass 0 (Nat.two_pow_pos _)).2
      have result := (out y 0).2
      have h : [if x.entries.getD 2 0 = 1 then 1 else 0] = [1] := result.symm.trans good
      split at h
      · assumption
      · contradiction

#print axioms need_width
#print axioms verifies

/-- If the computation accepts, some test has run long enough to print one
word. No particular time bound or certificate length function is needed. -/
theorem positive_budget (V : Machine) (K t m : ℕ) (late : 3 ≤ t)
    (h : Body source V K yes t m) : 0 < m := by
  obtain ⟨y, _, passes⟩ := h.2.mp ((source_iff yes t late).2 rfl)
  have out := (passes 0 (Nat.two_pow_pos _)).2
  cases m with
  | zero =>
    rw [Nat.mul_zero] at out
    change ([] : List ℕ) = [1] at out
    contradiction
  | succ m => exact Nat.succ_pos _

/-- The length-3 input, t=64 and d=4 are within the printed domain. -/
theorem parameters : yes.length ≤ 64 ∧ no.length ≤ 64 ∧ 64 ≤ yes.length ^ 4 ∧
    64 ≤ no.length ^ 4 ∧ 64 = 2 ^ 6 := by decide

def record (x : Input) (y : List ℕ) (u : ℕ) := [x.length,64] ++ x.entries ++ y ++ [u]

def Lost (w : ℕ) (x : Input) (m : ℕ) : Prop :=
  w = 4 ∧ 16 ≤ m ∧
  (∀ y u, ((Program.run [.const 1 1, .input 0 1] w (record x y u) [] 2).reg 0).toNat = 0) ∧
  ∀ (first a b : List ℕ), first.length = 11 → a.length = m-11 → b.length = m-11 →
    ∀ (u v : ℕ) (p : Program) (r : List ℕ) (s : ℕ),
      p.run w (record x (first ++ a) u) r s = p.run w (record x (first ++ b) v) r s

theorem lost (x : Input) (hx : x.length = 3) {m : ℕ} (hm : 16 ≤ m) : Lost 4 x m := by
  refine ⟨rfl, hm, ?_, ?_⟩
  · intro y u
    change (BitVec.ofNat 4 64).toNat = 0
    decide
  · intro first a b size ha hb u v p r s
    have big : 2 ^ 4 ≤ ([x.length, 64] ++ x.entries ++ first).length := by
      have nx : x.entries.length = 3 := hx
      simp [size, nx]
    have h := same_run p 4 ([x.length,64] ++ x.entries ++ first) (a ++ [u]) (b ++ [v])
      big (by simp [ha, hb]) r s
    simpa only [record, List.append_assoc] using h

#print axioms positive_budget
#print axioms lost

theorem enough_words (m C star : ℕ) (pos : 0 < m) (small : star ≤ 4)
    (bounds : ∀ q, m ≤ q ↔ C * 64 ≤ q * star) : 16 ≤ m := by
  have h0 := bounds 0
  rw [Nat.zero_mul] at h0
  have top := (bounds m).mp (Nat.le_refl _)
  have := Nat.mul_le_mul_left m small
  omega

/-- For the repaired form, exponent d already suffices at every length.
We use n ≥ 2 and d ≥ 3 to get three header words and strict room for length. -/
theorem margin {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    n + n ^ d + 3 < (n+1) ^ d := by
  have h3 : n + n ^ 3 + 3 < (n+1) ^ 3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one]
    omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have pos : 0 < n ^ i := Nat.pow_pos (by omega)
  have hl := Nat.le_mul_of_pos_left n pos
  have hr := Nat.le_mul_of_pos_left 3 pos
  have left := Nat.mul_lt_mul_of_pos_left h3 pos
  rw [Nat.mul_add, Nat.mul_add] at left
  rw [Nat.pow_add, Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (by omega) left)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) i))

theorem full_size (x : Input) {d m t : ℕ} (hd : 3 ≤ d) (upper : t ≤ x.length ^ d) (bound : m ≤ t) :
    x.length + m + 3 < 2 ^ (verifier (d - 1)).wordLength x.entries ∧
    t < 2 ^ (verifier (d - 1)).wordLength x.entries := by
  have n : 2 ≤ x.length := x.two_le
  have cap : x.length + 1 ≤ 2 ^ ((scale x.entries).log2 + 1) :=
    Nat.lt_of_le_of_lt (size_le_scale _) Nat.lt_log2_self
  have big := Nat.lt_of_lt_of_le (margin n hd) (Nat.pow_le_pow_left cap d)
  rw [← Nat.pow_mul, Nat.mul_comm] at big
  change x.length + m + 3 < 2 ^ ((d-1+1) * ((scale x.entries).log2 + 1)) ∧
    t < 2 ^ ((d-1+1) * ((scale x.entries).log2 + 1))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
  omega

/-- The highest allowed time is a power of two at n=2^j. Every multiplier
below d makes it indistinguishable as a word from zero, for all j ≥ d. -/
theorem time_lost {f d j : ℕ} (narrow : f + 1 < d) (large : d ≤ j) :
    2 ^ ((f+1) * (j+1)) ≤ (2 ^ j) ^ d ∧
    (BitVec.ofNat ((f+1) * (j+1)) ((2 ^ j) ^ d)).toNat = 0 := by
  have h : (f+1) * (j+1) ≤ j * d := by
    have a := Nat.mul_le_mul_right j (show f+1+1 ≤ d by omega)
    rw [Nat.add_mul, Nat.one_mul] at a
    rw [Nat.mul_comm j d, Nat.mul_add, Nat.mul_one]
    omega
  rw [← Nat.pow_mul]
  refine ⟨Nat.pow_le_pow_right (by decide) h, ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [BitVec.toNat_ofNat, hk, Nat.pow_add, Nat.mul_mod_right]

#print axioms enough_words
#print axioms full_size
#print axioms time_lost

/-- Exact witness predicate from note 165, with the source and chosen
machine and constants fixed. The multiplier of the bit length is factor+1. -/
def Witness (M V : Machine) (d C K : ℕ) : Prop :=
  ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d →
    Body M V K x t (certificateLength C t)

def AtPowers (M V : Machine) (d C K : ℕ) : Prop :=
  ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d → (∃ j : ℕ, t = 2^j) →
    Body M V K x t (certificateLength C t)

def Fitted (M V : Machine) (d C K : ℕ) : Prop :=
  0 < C ∧ 0 < K ∧ ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d →
    (x.length + certificateLength C t + 3 < 2 ^ V.wordLength x.entries ∧ t < 2 ^ V.wordLength x.entries) ∧
    Body M V K x t (certificateLength C t)

def TimeFitsAtPowers (V : Machine) (d : ℕ) : Prop :=
  ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d → (∃ j : ℕ, t = 2^j) →
    t < 2 ^ V.wordLength x.entries

theorem powers_of_witness {M V : Machine} {d C K : ℕ} (h : Witness M V d C K) : AtPowers M V d C K :=
  fun x t lo hi _ => h x t lo hi

theorem powers_of_fitted {M V : Machine} {d C K : ℕ} (h : Fitted M V d C K) : TimeFitsAtPowers V d :=
  fun x t lo hi _ => (h.2.2 x t lo hi).1.2

theorem verifier_works (d f : ℕ) (hf : 1 ≤ f) : Witness source (verifier f) d 1 10 := by
  intro x t lo _
  have two : 2 ≤ t := Nat.le_trans x.two_le lo
  apply verifies hf x t _ lo
  have h0 := (certificateLength_le_iff (C := 1) (m := 0) two)
  rw [Nat.zero_mul, Nat.one_mul] at h0
  omega

theorem fitted_verifier_works {d : ℕ} (hd : 3 ≤ d) : Fitted source (verifier (d-1)) d 1 10 := by
  refine ⟨by decide, by decide, ?_⟩
  intro x t lo hi
  have two : 2 ≤ t := Nat.le_trans x.two_le lo
  have bound := certificateLength_le (C := 1) two
  rw [Nat.one_mul] at bound
  exact ⟨full_size x hd hi bound, verifier_works d (d-1) (by omega) x t lo hi⟩

theorem ordinary_lower {d : ℕ} (hd : 3 ≤ d) (V : Machine) (C K : ℕ)
    (h : AtPowers source V d C K) : 2 ≤ V.factor + 1 := by
  have ok : 4 ≤ 3 ^ d := Nat.le_trans (by decide : 4 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) hd)
  have := need_width V K 4 _ (by decide) (h yes 4 (by decide) ok ⟨2,rfl⟩) (h no 4 (by decide) ok ⟨2,rfl⟩)
  omega

/-- At every n = 2^j with j ≥ d, a machine with multiplier below d loses
the entire power-of-two time argument n^d. -/
theorem actual_wrap (V : Machine) {d j : ℕ} (narrow : V.factor+1 < d) (large : d ≤ j)
    (x : Input) (hx : x.length = 2^j) :
    2 ^ V.wordLength x.entries ≤ x.length ^ d ∧
    (BitVec.ofNat (V.wordLength x.entries) (x.length ^ d)).toNat = 0 := by
  rw [Machine.wordLength, x.scale_eq, hx, Nat.log2_two_pow]
  exact time_lost narrow large

theorem fit_lower {d : ℕ} (hd : 3 ≤ d) (V : Machine) (h : TimeFitsAtPowers V d) :
    d ≤ V.factor + 1 := by
  by_cases narrow : V.factor+1 < d
  · have big : 2 ≤ 2^d :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hd)
    let x : Input := ⟨List.replicate (2^d) 0, by rw [List.length_replicate]; exact big, by
      intro a ha
      rw [(List.mem_replicate.mp ha).2, List.length_replicate]
      exact Nat.two_pow_pos _⟩
    have hx : x.length = 2^d := List.length_replicate
    have fits := h x (x.length ^ d) (Nat.le_self_pow (by omega) _) (Nat.le_refl _) ⟨d*d, by rw [hx, Nat.pow_mul]⟩
    exact False.elim ((Nat.not_lt_of_ge (actual_wrap V narrow (Nat.le_refl d) x hx).1) fits)
  · omega

/-- With the same three-instruction source for every d≥3, the minimum
word multiplier goes from 2 to d. Both upper bounds work for all admissible
times. Even the lower bounds need only powers of two. -/
theorem sharp (d : ℕ) (hd : 3 ≤ d) :
    (∃ V : Machine, V.factor+1 = 2 ∧ Witness source V d 1 10) ∧
    (∀ (V : Machine) (C K : ℕ), AtPowers source V d C K → 2 ≤ V.factor+1) ∧
    (∃ V : Machine, V.factor+1 = d ∧ Fitted source V d 1 10) ∧
    (∀ V : Machine, TimeFitsAtPowers V d → d ≤ V.factor+1) :=
  ⟨⟨verifier 1, rfl, verifier_works d 1 (by decide)⟩, ordinary_lower hd,
   ⟨verifier (d-1), Nat.sub_add_cancel (by omega), fitted_verifier_works hd⟩, fit_lower hd⟩

/-- At d = 4 every minimum-width witness loses time, the last five or
more certificate words and the test name at n = 3 and t = 64. -/
theorem all_minima (V : Machine) (C K : ℕ) (h : AtPowers source V 4 C K)
    (minimal : V.factor+1 = 2) :
    ∀ x : Input, x.length = 3 → Lost (V.wordLength x.entries) x (certificateLength C 64) := by
  have yes64 := h yes 64 parameters.1 parameters.2.2.1 ⟨6,parameters.2.2.2.2⟩
  have positive := positive_budget V K 64 _ (by decide) yes64
  have small : logStar 64 ≤ 4 := by
    have a := logStar_le_succ (n := 6) (m := 64) (by decide)
    have b : logStar 6 ≤ 3 := logStar_le_log2 6
    omega
  have big := enough_words _ C _ positive small (fun _ => certificateLength_le_iff (by decide))
  intro x hx
  have width : V.wordLength x.entries = 4 := by
    rw [Machine.wordLength, x.scale_eq, hx, minimal]
    rfl
  rw [width]
  exact lost x hx big

#print axioms sharp
#print axioms actual_wrap
#print axioms all_minima

end RamLinearTime.ThirdCell

/-! At minimum width almost all certificate cells become unreachable
on an infinite sequence of sizes. The test name can be fixed to zero. -/
namespace RamLinearTime.ThirdCell
open Complexity.WordRAM

theorem exponent_margin {d q j : ℕ} (hd : 3 ≤ d) (large : 16*q*d ≤ j)
    (square : (j+1)^2 ≤ 4 * 2^j) :
    q * 4 * (j*d+1) < 2^j := by
  have a : 4 * (q * 4 * (j*d+1)) ≤ 16*q*d*(j+1) := by
    have low : j*d+1 ≤ d*(j+1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm j d]; omega
    have h := Nat.mul_le_mul_left (16*q) low
    rw [Nat.mul_assoc (16*q) d]
    rw [Nat.mul_comm q 4, ← Nat.mul_assoc 4, ← Nat.mul_assoc 4]
    exact h
  have b : 16*q*d*(j+1) < (j+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le large) j.succ_pos
  omega

theorem too_long {d q j m C star : ℕ} (hd : 3 ≤ d) (pos : 0 < C)
    (large : 16*q*d ≤ j) (square : (j+1)^2 ≤ 4 * 2^j)
    (small : star ≤ j*d+1) (paid : C * (2^j)^d ≤ m * star) :
    q * 2 ^ (2*(j+1)) < m := by
  have cap := exponent_margin hd large square
  have order : q*4*star < 2^j := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ small) cap
  have out : q * 2^(2*(j+1)) * star < (2^j)^d := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, ← Nat.pow_mul]
    have eq : q * (2^(2*j) * 2^2) * star = 2^(2*j) * (q*4*star) := by
      rw [show (2 : ℕ)^2 = 4 by decide, ← Nat.mul_assoc, Nat.mul_comm q, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc q 4]
    rw [eq]
    have a := Nat.mul_lt_mul_of_pos_left order (Nat.two_pow_pos (2*j))
    rw [← Nat.pow_add] at a
    refine Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) ?_)
    rw [Nat.mul_comm j d]
    have := Nat.mul_le_mul_right j hd
    omega
  have h := Nat.lt_of_lt_of_le out (Nat.le_trans (Nat.le_mul_of_pos_left _ pos) paid)
  exact Nat.lt_of_mul_lt_mul_right h

theorem omit_test (M V : Machine) (K t m : ℕ) (x : Input)
    (ok : Body M V K x t m) (long : 2 ^ V.wordLength x.entries ≤ m) :
    M.Outputs x.entries [1] t ↔
      ∃ y ∈ strings (2 ^ V.wordLength x.entries) m,
        V.program.Outputs (V.wordLength x.entries) ([x.length, t] ++ x.entries ++ y ++ [0]) [] [1] (K*m) := by
  constructor
  · intro h
    obtain ⟨y, hy, allTests⟩ := ok.2.mp h
    exact ⟨y, hy, allTests 0 (Nat.two_pow_pos _)⟩
  · rintro ⟨y, hy, test⟩
    refine ok.2.mpr ⟨y, hy, ?_⟩
    intro u _
    have big : 2 ^ V.wordLength x.entries ≤ ([x.length, t] ++ x.entries ++ y).length := by
      rw [List.length_append, hy.1]
      omega
    unfold Program.Outputs at test ⊢
    rw [same_run V.program _ _ [u] [0] big rfl]
    exact test

#print axioms exponent_margin
#print axioms too_long
#print axioms omit_test

/-- The short prefix gives *exactly* the acceptance condition. Zero-fill
the remaining certificate positions to preserve the array length. -/
def PrefixTest (V : Machine) (x : Input) (K t m : ℕ) : Prop :=
  let w := V.wordLength x.entries
  let k := 2 ^ w - (x.length+2)
  ∃ y ∈ strings (2 ^ w) k, V.program.Outputs w
    ([x.length,t] ++ x.entries ++ (y ++ List.replicate (m-k) 0) ++ [0]) [] [1] (K*m)

theorem to_prefix (M V : Machine) (K t m : ℕ) (x : Input)
    (ok : Body M V K x t m) (long : 2 ^ V.wordLength x.entries ≤ m) :
    M.Outputs x.entries [1] t ↔ PrefixTest V x K t m := by
  let w := V.wordLength x.entries
  let k := 2^w - (x.length+2)
  have size : k ≤ m := Nat.le_trans (Nat.sub_le _ _) long
  let pad := List.replicate (m-k) (0 : ℕ)
  rw [omit_test M V K t m x ok long]
  constructor
  · rintro ⟨y, hy, test⟩
    have length : (y.take k).length = k := by rw [List.length_take, hy.1, Nat.min_eq_left size]
    refine ⟨y.take k, ⟨length, ?_⟩, ?_⟩
    · exact fun a ha => hy.2 _ (List.mem_of_mem_take ha)
    · let front := [x.length,t] ++ x.entries ++ y.take k
      have big : 2^w ≤ front.length := by
        rw [show front.length = x.length+2+k by simp [front, length, Input.length]; omega]
        unfold k
        omega
      have len : (pad ++ [0]).length = (y.drop k ++ [0]).length := by simp [pad, hy.1]
      have runs := same_run V.program w front (pad ++ [0]) (y.drop k ++ [0]) big len [] (K*m)
      have prefix_eq : front ++ (pad ++ [0]) = [x.length,t] ++ x.entries ++ (y.take k ++ pad) ++ [0] := by
        simp only [front, List.append_assoc]
      have whole_eq : front ++ (y.drop k ++ [0]) = [x.length,t] ++ x.entries ++ y ++ [0] := by
        unfold front
        rw [List.append_assoc ([x.length,t] ++ x.entries) (y.take k),
          ← List.append_assoc (y.take k) (y.drop k), List.take_append_drop, ← List.append_assoc]
      rw [prefix_eq, whole_eq] at runs
      change V.program.Outputs w ([x.length,t] ++ x.entries ++ (y.take k ++ pad) ++ [0]) [] [1] (K*m)
      unfold Program.Outputs
      rw [runs]
      exact test
  · rintro ⟨y, hy, test⟩
    refine ⟨y ++ pad, ⟨?_, ?_⟩, test⟩
    · rw [List.length_append, hy.1]
      change k + (List.replicate (m-k) (0 : ℕ)).length = m
      rw [List.length_replicate]
      omega
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hy.2 _ h
      · rw [(List.mem_replicate.mp h).2]
        exact Nat.two_pow_pos _

#print axioms to_prefix

/-- For *every* verifier attaining the minimum in `sharp` and every q ≥ 1,
eventually fewer than one in q certificate words can even be addressed.
Only the visible prefix is guessed, the rest is filled with zeros, and
there is no longer any quantifier over test names. -/
theorem collapse {d q j : ℕ} (hd : 3 ≤ d) (hq : 1 ≤ q) (large : 16*q*d ≤ j)
    (V : Machine) (C K : ℕ) (h : AtPowers source V d C K) (minimum : V.factor + 1 = 2)
    (x : Input) (hx : x.length = 2^j) :
    let t := (2^j)^d
    let m := certificateLength C t
    let w := V.wordLength x.entries
    (BitVec.ofNat w t).toNat = 0 ∧ q * (2^w) < m ∧
    (source.Outputs x.entries [1] t ↔ PrefixTest V x K t m) := by
  intro t m w
  have order : d ≤ j := Nat.le_trans (Nat.le_mul_of_pos_left d (by omega : 0 < 16*q)) large
  have ok : Body source V K x t m := by
    apply h x t
    · rw [hx]
      exact Nat.le_self_pow (by omega) _
    · rw [hx]
    · exact ⟨j*d, (Nat.pow_mul 2 j d).symm⟩
  have good : 4 ≤ 3^d := Nat.le_trans (by decide : 4 ≤ 3^3) (Nat.pow_le_pow_right (by decide) hd)
  have mpos := positive_budget V K 4 _ (by decide) (h yes 4 (by decide) good ⟨2,rfl⟩)
  have small4 := certificateLength_le (C := C) (t := 4) (by decide)
  have pos : 0 < C := by omega
  have two : 2 ≤ t := Nat.le_trans x.two_le (by change x.length ≤ t; rw [hx]; exact Nat.le_self_pow (by omega) _)
  have small : logStar t ≤ j*d+1 := by
    refine Nat.le_trans (logStar_le_log2 t) ?_
    unfold t
    rw [← Nat.pow_mul, Nat.log2_two_pow]
  have paid : C * t ≤ m * logStar t := (certificateLength_le_iff two).1 (Nat.le_refl m)
  have width : w = 2*(j+1) := by
    unfold w
    rw [Machine.wordLength, x.scale_eq, hx, minimum, Nat.log2_two_pow]
  have long : q * (2^w) < m := by
    rw [width]
    exact too_long hd pos large (succ_sq_le_two_pow j) small paid
  have cover : 2^w ≤ m := Nat.le_trans (Nat.le_mul_of_pos_left _ hq) (Nat.le_of_lt long)
  refine ⟨?_, long, to_prefix source V K t m x ok cover⟩
  rw [width]
  exact (time_lost (f := 1) (by omega : 1+1 < d) order).2

#print axioms collapse
end RamLinearTime.ThirdCell
