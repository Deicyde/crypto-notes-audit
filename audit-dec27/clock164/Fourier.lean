import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Field.GeomSum

/-! Fourier filtering on a finite clock. A unit primitive root is supplied
by the caller. The clock in this calculation is not a program state. -/
namespace Clock164
open Finset Complex
open scoped ComplexConjugate

structure Circle (M : ℕ) where
  w : ℂ
  period : w^M = 1
  unit : w * conj w = 1
  distinct : ∀ a b : ℕ, a < M → b < M → w^a = w^b → a = b

noncomputable section
namespace Circle
variable {M : ℕ} (z : Circle M)

def charAt (k t : ℕ) := (z.w^t)^k
def block (k n : ℕ) (a : ℕ → ℝ) := ∑ i ∈ range n, (a i:ℂ) * z.charAt k i

theorem add (k a b : ℕ) : z.charAt k (a+b) = z.charAt k a * z.charAt k b := by
  rw [charAt, pow_add, mul_pow]
  rfl

theorem on_circle (k a : ℕ) : z.charAt k a * conj (z.charAt k a) = 1 := by
  simp only [charAt,map_pow,← mul_pow,z.unit,one_pow]

theorem orth {a b : ℕ} (ha : a < M) (hb : b < M) :
    (∑ k ∈ range M, z.charAt k a * conj (z.charAt k b)) = if a = b then (M:ℂ) else 0 := by
  by_cases eq : a = b
  · subst b
    simp [z.on_circle]
  simp only [eq,ite_false]
  have ne : z.w^a * conj (z.w^b) ≠ 1 := by
    intro e
    apply eq
    apply z.distinct a b ha hb
    have one : conj (z.w^b) * z.w^b = 1 := by
      rw [mul_comm,map_pow,← mul_pow,z.unit,one_pow]
    exact (mul_one _).symm.trans (by rw [← one,← mul_assoc,e,one_mul])
  have period (i : ℕ) : (z.w^i)^M = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,z.period,one_pow]
  simp only [charAt, map_pow (conj : ℂ →+* ℂ) (z.w^b), ← mul_pow]
  rw [geom_sum_eq ne,mul_pow,← map_pow,period,period,map_one,one_mul,sub_self,zero_div]

theorem pair {n : ℕ} (small : n ≤ M) (a : ℕ → ℝ) (i j : ℕ) (hi : i < n) (hj : j < n) :
    (∑ k ∈ range M, ((a i:ℂ) * z.charAt k i) * conj ((a j:ℂ) * z.charAt k j)) =
      if i = j then (M:ℂ) * (a i : ℂ)^2 else 0 := by
  have eq (k) : ((a i:ℂ) * z.charAt k i) * conj ((a j:ℂ) * z.charAt k j) =
      ((a i:ℂ) * (a j:ℂ)) * (z.charAt k i * conj (z.charAt k j)) := by
    rw [map_mul,conj_ofReal];ac_rfl
  simp only [eq,← mul_sum]
  rw [z.orth (hi.trans_le small) (hj.trans_le small)]
  by_cases e : i=j
  · subst j
    simp only [ite_true,pow_two];ac_rfl
  simp [e]

theorem parseval {n : ℕ} (small : n ≤ M) (a : ℕ → ℝ) :
    (∑ k ∈ range M, normSq (z.block k n a)) = (M:ℝ) * ∑ i ∈ range n, (a i)^2 := by
  apply Complex.ofReal_injective
  simp only [ofReal_sum,← mul_conj,ofReal_mul,ofReal_natCast,ofReal_pow]
  simp only [block,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  have step (j : ℕ) (hj : j ∈ range n) := z.pair small a j i (mem_range.mp hj) (mem_range.mp hi)
  rw [sum_congr rfl step]
  simp [hi]

/-- The delayed coefficient under the Fourier weight is exact. The range
hypothesis rules out wrap for every pair of indices in the two blocks. -/
theorem filter (t D h : ℕ) (small : D < M)
    (room : ∀ i < h, ∀ j < D, (t+1+i+j) < M) (a b : ℕ → ℝ) :
    (∑ k ∈ range M, z.charAt k (t+1) * conj (z.charAt k D) *
      z.block k h a * z.block k D b) =
    (M:ℂ) * ∑ i ∈ range h, ∑ j ∈ range D,
      if t+i+(j+1) = D then (a i:ℂ) * (b j:ℂ) else 0 := by
  simp only [block,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have eq (k : ℕ) :
      z.charAt k (t+1) * conj (z.charAt k D) * ((a i:ℂ) * z.charAt k i) * ((b j:ℂ) * z.charAt k j) =
      (a i:ℂ) * (b j:ℂ) * (z.charAt k (t+1+i+j) * conj (z.charAt k D)) := by
    rw [z.add k (t+1+i), z.add k (t+1)]
    ac_rfl
  simp only [eq,← mul_sum]
  rw [z.orth (room i (mem_range.mp hi) j (mem_range.mp hj)) small,
    show t+1+i+j = t+i+(j+1) by omega]
  split_ifs <;> simp [mul_comm]

#print axioms add
#print axioms on_circle
#print axioms orth
#print axioms pair
#print axioms parseval
#print axioms filter
end Circle
end
end Clock164
