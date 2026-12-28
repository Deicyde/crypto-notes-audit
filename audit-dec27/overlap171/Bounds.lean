import Std

namespace Overlap171

/-- Number of clauses available from whole affine blocks, before repeating slots. -/
def pack (n k H p : Nat) : Nat := n / (k*p) * (k*H) * p

theorem pack_size {n k H p : Nat} (kpos : 0 < k) (ppos : 0 < p)
    (fits : 8*k*k*H ≤ n) (tight : p ≤ 2*(k*H)) :
    n / (k*p) * (k*p) ≤ n ∧ 3*(n*H) ≤ 4*pack n k H p := by
  have block : 4*(k*p) ≤ n := calc
    _ ≤ 4*(k*(2*(k*H))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ tight)
    _ = 8*k*k*H := by rw [show (8 : Nat) = 4*2 by decide]; ac_rfl
    _ ≤ n := fits
  have rem := Nat.mod_lt n (Nat.mul_pos kpos ppos)
  have div := Nat.mod_add_div n (k*p)
  rw [Nat.mul_comm (k*p)] at div
  have amount : 3*n ≤ 4*(n/(k*p)*(k*p)) := by omega
  refine ⟨by omega, ?_⟩
  unfold pack
  calc
    _ = 3*n*H := by ac_rfl
    _ ≤ 4*(n/(k*p)*(k*p))*H := Nat.mul_le_mul_right _ amount
    _ = _ := by ac_rfl

theorem exponential (h : Nat) (hbig : 29 ≤ h) :
    32 * (35*(h+1)) * (35*(h+1)) ≤ 2^h := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases small : h < 29
    · have : h = 28 := by omega
      subst h
      decide
    have hbig : 29 ≤ h := by omega
    have prev := ih hbig
    have sq : (h+2)*(h+2) ≤ 2*((h+1)*(h+1)) := by
      have large : 29*29 ≤ h*h := Nat.mul_le_mul hbig hbig
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    rw [Nat.pow_succ]
    apply Nat.le_trans _ (Nat.mul_le_mul_right 2 prev)
    calc
      _ = (32*35*35)*((h+2)*(h+2)) := by ac_rfl
      _ ≤ (32*35*35)*(2*((h+1)*(h+1))) := Nat.mul_le_mul_left _ sq
      _ = _ := by ac_rfl

/-- Maximality of k implies the displayed upper bound on n. -/
theorem alphabet {n k T : Nat} (large : 1024 ≤ k)
    (maximal : n < 16*(k+1)*(k+1)*2^k) (slots : T ≤ (2*n)^k) :
    T ≤ 2^((k+k/35)*k) := by
  have hh : k+1 ≤ 35*(k/35+1) := by omega
  have smooth : 32*(k+1)*(k+1) ≤ 2^(k/35) :=
    Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) hh) (exponential _ (by omega))
  have h : 2*n ≤ 2^(k+k/35) := calc
    _ ≤ 2*(16*(k+1)*(k+1)*2^k) := Nat.mul_le_mul_left _ (Nat.le_of_lt maximal)
    _ = 2^k*(32*(k+1)*(k+1)) := by rw [show (32 : Nat) = 2*16 by decide]; ac_rfl
    _ ≤ 2^k*2^(k/35) := Nat.mul_le_mul_left _ smooth
    _ = _ := (Nat.pow_add ..).symm
  rw [Nat.pow_mul]
  exact Nat.le_trans slots (Nat.pow_le_pow_left h k)

theorem entropy_budget {n k H v : Nat}
    (fits : 8*k*k*H ≤ n) (small : 10*v ≤ 7*(n*H)) :
    ((k+k/35)*k)*(v*200) ≤ 18*(n*n) := by
  have e1 : 35*(((k+k/35)*k)*v) ≤ 36*(k*k*v) := calc
    _ = (35*(k+k/35))*(k*v) := by ac_rfl
    _ ≤ (36*k)*(k*v) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ac_rfl
  have e2 : 80*(k*k*v) ≤ 7*(n*n) := calc
    _ = (8*k*k)*(10*v) := by rw [show (80 : Nat) = 8*10 by decide]; ac_rfl
    _ ≤ (8*k*k)*(7*(n*H)) := Nat.mul_le_mul_left _ small
    _ = 7*n*(8*k*k*H) := by ac_rfl
    _ ≤ 7*n*n := Nat.mul_le_mul_left _ fits
    _ = _ := by ac_rfl
  rw [← Nat.mul_assoc _ v 200]
  omega

theorem shrink {u v : Nat} (ratio : 15*v ≤ 14*u) :
    2^19 * v^200 ≤ u^200 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (15 : Nat)^200 by decide)
  calc
    _ = 2^19 * (15*v)^200 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 2^19 * (14*u)^200 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ratio _)
    _ = (2^19 * 14^200)*u^200 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 15^200 * u^200 := Nat.mul_le_mul_right _ (by decide)

theorem conditional_tail {n k T u v : Nat} (large : 1024 ≤ k)
    (fits : 8*k*k*2^k ≤ n) (maximal : n < 16*(k+1)*(k+1)*2^k)
    (slots : T ≤ (2*n)^k) (many : 3*(n*2^k) ≤ 4*u) (small : 10*v ≤ 7*(n*2^k)) :
    (T^v * v^(n*n))^200 * 2^(n*n) ≤ (u^(n*n))^200 := by
  have ht : (T^v)^200 ≤ (2^18)^(n*n) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    refine Nat.le_trans (Nat.pow_le_pow_left (alphabet large maximal slots) _) ?_
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (entropy_budget fits small)
  have hv := shrink (u := u) (v := v) (by omega)
  rw [Nat.mul_pow, ← Nat.pow_mul v, Nat.mul_comm (n*n) 200, Nat.pow_mul v,
    ← Nat.pow_mul u, Nat.mul_comm (n*n) 200, Nat.pow_mul u]
  calc
    _ ≤ (2^18)^(n*n)*(v^200)^(n*n)*2^(n*n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)
    _ = (2^19*v^200)^(n*n) := by
      rw [show (2 : Nat)^19 = 2^18*2 by decide, Nat.mul_pow, Nat.mul_pow]
      ac_rfl
    _ ≤ _ := Nat.pow_le_pow_left hv _

#print axioms pack_size
#print axioms exponential
#print axioms alphabet
#print axioms entropy_budget
#print axioms shrink
#print axioms conditional_tail

end Overlap171
