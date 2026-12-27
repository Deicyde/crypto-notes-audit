import Count

namespace Length144

def ceilQ (a b : Nat) := (a + b - 1) / b

theorem ceil_le {a b k : Nat} (h : 0 < b) : ceilQ a b ≤ k ↔ a ≤ k*b := by
  unfold ceilQ
  rw [Nat.div_le_iff_le_mul h]
  omega

theorem ceil_spec {a b : Nat} (h : 0 < b) : a ≤ ceilQ a b * b :=
  (ceil_le h).mp (Nat.le_refl _)

def budget (n : Nat) := 1065*n / 1000

theorem gate_floor (n g : Nat) : g ≤ budget n ↔ 1000*g ≤ 1065*n := by
  unfold budget
  omega

def eta (x t : Nat) := 2*(x+t)+1

def slots (x s t : Nat) := ceilQ (x+s+eta x t+2) (x-2*t)

def xi (x s t : Nat) := 2*x + eta x t + t + 2 + 2*t * slots x s t

def rankRHS (x s t : Nat) := 2*s+2*x+2*eta x t+4

def exponent (q x e s t A : Nat) := e*x+s+2*(A-q)+1+xi x s t+t

/-- The two schedules have γ = 2t, A = ⌊1.065n⌋ and δ = 1/D.
    The last field implies 6·2^(-t) ≤ 2^(-n/D) by 6 ≤ 2³. -/
structure Ready (n q m x e s t D : Nat) : Prop where
  positive : 0 < q ∧ 0 < m ∧ 0 < x ∧ 0 < e ∧ 0 < s ∧ 0 < t ∧ 0 < D
  length : n = q + 2*m
  fit : x ≤ m
  gates : q ≤ budget n
  slack : 4*t < x
  room : e*x+2*s ≤ q
  seed : q * 2^(x+t+1) ≤ 2^m
  listSize : e * ceilQ q x * 2^t ≤ 2^(2*t)
  rank : rankRHS x s t ≤ e * (x-4*t)
  sets : (s+1) * 2^(exponent q x e s t (budget n)) ≤ choose (q-(e*x+s)) s
  decay : n + 3*D ≤ D*t

theorem listBound (e p t : Nat) (h : e*p ≤ 2^t) :
    e*p*2^t ≤ 2^(2*t) := by
  rw [show 2*t = t+t by omega, Nat.pow_add]
  exact Nat.mul_le_mul_right _ h

theorem seedBound (q x t : Nat) (h : 2*q ≤ 2^t) :
    q * 2^(x+t+1) ≤ 2^(x+2*t) := by
  rw [show x+2*t = t+(x+t) by omega, Nat.pow_add 2 t, Nat.pow_add_one',
      ← Nat.mul_assoc, Nat.mul_comm q 2]
  exact Nat.mul_le_mul_right _ h

/-- The arithmetic side of the field constructor in Explicit.lean. -/
structure FieldOK (q m x e : Nat) : Prop where
  parity : m % 2 = 1 ∧ x % 2 = 1 ∧ e % 2 = 1
  size : (ceilQ q x)^2 < x

theorem lean_schedule (n : Nat) (hn : 14003000000000000 ≤ n) :
    let t := n / 1400300000
    let x := 10000*t+1
    let m := x+2*t
    let q := n-2*m
    let s := 100000000*t
    Ready n q m x 20021 s t 10000000000 ∧ FieldOK q m x 20021 := by
  intro t x m q s
  have large : 10000000 ≤ t := by unfold t; omega
  have interval : 1400300000*t ≤ n ∧ n < 1400300000*(t+1) := by unfold t; omega
  have hg := growth t (by omega)
  have pieces : ceilQ q x ≤ 300000 := (ceil_le (by omega)).mpr (by omega)
  have nslots : slots x s t ≤ 10010 := by
    unfold slots eta
    exact (ceil_le (by omega)).mpr (by omega)
  have hxi := Nat.mul_le_mul_left (2*t) nslots
  have rateBound : 100 * (exponent q x 20021 s t (budget n) +
      (11*s-(q-(20021*x+s)))) ≤ 483*s := by
    unfold exponent budget xi eta
    omega
  refine ⟨⟨by omega, by omega, by omega, ?_, by omega, by omega, ?_, ?_, ?_, ?_, by omega⟩,
    ⟨by omega, ?_⟩⟩
  · unfold budget; omega
  · exact seedBound q x t (by omega)
  · exact listBound _ _ _ (by omega)
  · unfold rankRHS eta; omega
  · exact count _ _ _ (by omega) (by omega) rateBound
  · exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left pieces 2) (by omega)

#print axioms ceil_le
#print axioms gate_floor
#print axioms lean_schedule

/-- Binary ceiling logarithm for n ≥ 2. -/
def bits (n : Nat) := (n-1).log2 + 1

theorem bits_spec (n : Nat) (hn : 2 ≤ n) : n ≤ 2^(bits n) ∧ 2^(bits n - 1) < n := by
  unfold bits
  have h := Nat.lt_log2_self (n := n-1)
  have g := Nat.log2_self_le (n := n-1) (by omega)
  simp only [Nat.add_sub_cancel]
  omega

theorem paper_seed (n q x t : Nat) (hn : 2 ≤ n) (hq : q ≤ n) :
    q * 2^(x+t+1) ≤ 2^(x+bits n+t+1) := by
  rw [show x+bits n+t+1 = bits n+(x+t+1) by omega, Nat.pow_add 2 (bits n)]
  exact Nat.mul_le_mul_right _ (Nat.le_trans hq (bits_spec n hn).1)

/-- A concrete rational choice β = 1/100000 in the paper, with the *least* e.
    The final inequality suffices for the paper's degree-χ generator argument. -/
theorem paper_schedule (n : Nat) (hn : 100000000000000 ≤ n) :
    let x := ceilQ n 100000
    let t := ceilQ n 10000000000
    let m := x + bits n + t + 1
    let q := n - 2*m
    let s := n/14
    let e := ceilQ (rankRHS x s t) (x-4*t)
    Ready n q m x e s t 20000000000 ∧
      (∀ j : Nat, e ≤ j ↔ rankRHS x s t ≤ j * (x-4*t)) ∧
      ceilQ q x < x := by
  intro x t m q s e
  have xt : x = (n + 99999)/100000 := by unfold x ceilQ; omega
  have tt : t = (n + 9999999999)/10000000000 := by unfold t ceilQ; omega
  have hg := growth t (by omega)
  have ub : bits n ≤ t := by
    unfold bits
    exact (Nat.log2_lt (by omega)).mpr (by omega)
  have positive : 0 < x-4*t := by omega
  have pieces : ceilQ q x ≤ 100000 := (ceil_le (by omega)).mpr (by omega)
  have least (j : Nat) : e ≤ j ↔ rankRHS x s t ≤ j * (x-4*t) := ceil_le positive
  have rank := (least e).mp (Nat.le_refl _)
  have ep : 0 < e := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at rank
    unfold rankRHS at rank
    omega
  have bound : e ≤ 14293 := by
    apply (least 14293).mpr
    unfold rankRHS eta
    omega
  have rBound := Nat.mul_le_mul_right x bound
  have orderBound := Nat.mul_le_mul bound pieces
  have nslots : slots x s t ≤ 7170 := by
    unfold slots eta
    exact (ceil_le (by omega)).mpr (by omega)
  have hxi := Nat.mul_le_mul_left (2*t) nslots
  have rateBound : 100 * (exponent q x e s t (budget n) +
      (11*s-(q-(e*x+s)))) ≤ 483*s := by
    unfold exponent budget xi eta
    omega
  refine ⟨⟨by omega, by omega, by omega, ?_, by omega, by omega, ?_, ?_, rank, ?_, by omega⟩,
    least, by omega⟩
  · unfold budget; omega
  · exact paper_seed n q x t (by omega) (by omega)
  · exact listBound _ _ _ (by omega)
  · exact count _ _ _ (by omega) (by omega) rateBound

/-- At every multiple of 200000 the paper's χ is even, so the specific
    odd-degree constructor cannot be applied to that schedule at all large n. -/
theorem even_subsequence (k : Nat) : ceilQ (200000*k) 100000 = 2*k := by
  unfold ceilQ
  omega

#print axioms even_subsequence
#print axioms bits_spec
#print axioms paper_schedule

end Length144
