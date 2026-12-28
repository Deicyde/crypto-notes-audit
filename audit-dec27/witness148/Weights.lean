import Forrelation.Definitions

/- An elementary characterization of the two attainable labels. -/
noncomputable section
namespace Weights148
open Forrelation Finset Matrix

variable {k : ℕ}

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem bits (b : Bool) : bitSign b = sign b := by cases b <;> rfl

theorem signs (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> simp [sign]

def raw (z : Input k) : ℝ :=
  ∑ i : Position k, ∑ j : Position k,
    sign (z (false,i)) * sign (z (true,j)) * ∏ a, sign (i a && j a)

theorem norm (z : Input k) : forr z = raw z / (√(2^k) * 2^k) := by
  simp only [forr, walshHadamard, mulVec, dotProduct, of_apply, bits, raw, div_mul_eq_div_div]
  simp only [mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def cons (a : Bool) (x : Position k) : Position (k+1) := Fin.cons a x

theorem splitSum (f : Position (k+1) → ℝ) :
    (∑ x, f x) = ∑ a : Bool, ∑ i : Position k, f (cons a i) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp f, Fintype.sum_prod_type]
  rfl

def part (z : Input (k+1)) (a b : Bool) : Input k :=
  fun v => z (v.1,cons (if v.1 then b else a) v.2)

theorem descend (z : Input (k+1)) :
    raw z = raw (part z false false) + raw (part z true false)
      + raw (part z false true) - raw (part z true true) := by
  have eq : raw z = ∑ a : Bool, ∑ b : Bool, sign (a && b) * raw (part z a b) := by
    unfold raw
    rw [splitSum]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [splitSum (k := k)]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_succ]
    simp [part,cons]
    ring
  rw [eq]
  simp only [Fintype.sum_bool, Bool.true_and, Bool.false_and, sign]
  norm_num
  ring

theorem base (z : Input 0) :
    raw z = sign (z (false,default)) * sign (z (true,default)) := by
  simp [raw, Position]
  exact congrArg (fun i : Position 0 => sign (z (false,i)) * sign (z (true,i))) (Subsingleton.elim _ _)

theorem zeroAbs (z : Input 0) : |raw z| = 1 := by
  rw [base,abs_mul]
  have h (a : Bool) : |sign a| = 1 := by cases a <;> simp [sign]
  rw [h,h,mul_one]

theorem fourSigns (a b c d : Bool) :
    |sign a * sign c + sign b * sign c + sign a * sign d - sign b * sign d| = 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [sign]

theorem oneAbs (z : Input 1) : |raw z| = 2 := by
  rw [descend,base,base,base,base]
  exact fourSigns (z (false,cons false (default : Position 0)))
    (z (false,cons true (default : Position 0)))
    (z (true,cons false (default : Position 0)))
    (z (true,cons true (default : Position 0)))

def invert (z : Input k) (a b : Bool) : Input k :=
  fun v => xor (if v.1 then b else a) (z v)

theorem invertRaw (z : Input k) (a b : Bool) :
    raw (invert z a b) = sign a * sign b * raw z := by
  simp only [raw,invert,signs,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp
  ring

/-- Add two variables with signs (-1)^(i₀ i₁) on each list.
    The extra toggle on the first list gives a zero score. -/
def extend (z : Input k) (toggle : Bool) : Input (k+2) :=
  fun v => xor (xor (v.2 0 && v.2 (0 : Fin (k+1)).succ) (!v.1 && toggle && v.2 0))
    (z (v.1, fun i => v.2 i.succ.succ))

theorem parts (z : Input k) (t a b c d : Bool) :
    part (part (extend z t) a b) c d =
      invert z (xor (a && c) (t && a)) (b && d) := by
  funext v
  rcases v with ⟨v,x⟩
  cases v <;> simp only [part,extend,invert,cons,Fin.cons_zero,Fin.cons_succ,
    Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
    Bool.true_and, Bool.false_and, Bool.xor_false]

theorem extendRaw (z : Input k) (t : Bool) :
    raw (extend z t) = if t then 0 else 8 * raw z := by
  rw [descend]
  simp only [descend (k := k), parts, invertRaw]
  cases t <;> norm_num [sign]
  ring

theorem extendScore (z : Input k) (t : Bool) :
    forr (extend z t) = if t then 0 else forr z := by
  rw [norm, norm z, extendRaw,pow_add, Real.sqrt_mul (by positivity)]
  cases t
  · norm_num
    ring
  · simp

theorem yes (k : ℕ) : ∃ z, z ∈ (forrelation k).yes := by
  induction k using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun _ => false, ?_⟩
    change (3 : ℝ) / 5 ≤ forr (k := 0) (fun _ => false)
    norm_num [norm,base,sign]
  | one =>
    refine ⟨fun _ => false, ?_⟩
    change (3 : ℝ) / 5 ≤ forr (k := 1) (fun _ => false)
    rw [norm,descend,base,base,base,base]
    norm_num [part,sign]
    have h : √(2 : ℝ) ≤ 3/2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  | more k ih _ =>
    obtain ⟨z,h⟩ := ih
    refine ⟨extend z false, ?_⟩
    change (3 : ℝ) / 5 ≤ forr (extend z false)
    simpa only [extendScore, Bool.false_eq_true, ↓reduceIte] using (show (3:ℝ)/5 ≤ forr z from h)

theorem attainableNo (k : ℕ) : (∃ z, z ∈ (forrelation k).no) ↔ 2 ≤ k := by
  constructor
  · rintro ⟨z,h⟩
    change |forr z| ≤ (1:ℝ)/100 at h
    rw [norm,abs_div,abs_of_pos (show 0 < √((2:ℝ)^k) * 2^k by positivity)] at h
    by_contra! bad
    interval_cases k
    · norm_num [zeroAbs] at h
    · rw [oneAbs] at h
      norm_num at h
      have a := (div_le_iff₀ (by positivity)).mp h
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]
  · intro h
    obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
    refine ⟨extend (k := m) (fun _ => false) true, ?_⟩
    change |forr (extend (k := m) (fun _ => false) true)| ≤ (1:ℝ)/100
    rw [extendScore]
    norm_num

#print axioms norm
#print axioms descend
#print axioms zeroAbs
#print axioms oneAbs
#print axioms parts
#print axioms extendRaw
#print axioms extendScore
#print axioms yes
#print axioms attainableNo
end Weights148
