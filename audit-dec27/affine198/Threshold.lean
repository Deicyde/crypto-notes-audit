import Std

/-!
An integer check of the parameter choice in LongOutput.lean.
Use c = ceil(log₂ n). We never have to materialize an input of length n.
-/
namespace Affine198

def rough (r k : Nat) : Nat := 2 ^ (k.log2 / r + 1)
def width (c L : Nat) : Nat := 8 * L * (6*c)
def seed (v : Nat) : Nat := 23000 * v^2

/-- The two places where the proof rounds logarithms. -/
theorem powers (k : Nat) (pos : 0 < k) (r : Nat) (hr : 0 < r) :
    (2^(k.log2/r))^r ≤ k ∧ k < (rough r k)^r := by
  unfold rough
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  constructor
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self k.log2 r))
      (Nat.log2_self_le (Nat.ne_of_gt pos))
  · exact Nat.lt_of_lt_of_le Nat.lt_log2_self <|
      Nat.pow_le_pow_right (by decide : 0 < 2) (by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ k.log2 hr)

/-- 2800/40 + 2800/100 = 98. -/
theorem product (l t k : Nat) (hl : l^40 ≤ k) (ht : t^100 ≤ k) :
    (l*t)^2800 ≤ k^98 := by
  calc
    (l*t)^2800 = (l^40)^70 * (t^100)^28 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ k^70*k^28 := Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (Nat.pow_le_pow_left ht _)
    _ = k^98 := by rw [← Nat.pow_add]

theorem margin (l t k : Nat) (big : 2^9400 ≤ k) (hl : l^40 ≤ k) (ht : t^100 ≤ k) :
    2^188 * (l*t)^28 ≤ k := by
  apply (Nat.pow_le_pow_iff_left (n := 100) (by decide)).mp
  calc
    (2^188 * (l*t)^28)^100 = (2^9400)^2 * (l*t)^2800 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ k^2 * k^98 := Nat.mul_le_mul (Nat.pow_le_pow_left big _) (product l t k hl ht)
    _ = k^100 := by rw [← Nat.pow_add]

/-- The extra factor 257/256 covers taking the ceiling of log₂ n. -/
theorem dimension (c k : Nat) (large : 257 ≤ c) (big : 2^9400 ≤ k)
    (fits : (c-1)^100 ≤ k) :
    10 * (width c (rough 40 k))^28 ≤ k := by
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) big
  let l := 2^(k.log2/40)
  have reserve := margin l (c-1) k big (powers k pos 40 (by decide)).1 fits
  have w : width c (rough 40 k) = 96*l*c := by
    unfold width rough l
    rw [Nat.pow_succ]
    grind
  have cap : 256*(96*l*c) ≤ (96*257)*(l*(c-1)) := by
    calc
      256*(96*l*c) = 96*l*(256*c) := by ac_rfl
      _ ≤ 96*l*(257*(c-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = (96*257)*(l*(c-1)) := by ac_rfl
  have constant : 10*(96*257)^28 ≤ 256^28*2^188 := by decide
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 256) (n := 28))
  calc
    256^28 * (10*(width c (rough 40 k))^28) = 10*(256*(96*l*c))^28 := by
      rw [w, Nat.mul_pow 256, Nat.mul_left_comm]
    _ ≤ 10*((96*257)*(l*(c-1)))^28 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
    _ = (10*(96*257)^28)*(l*(c-1))^28 := by rw [Nat.mul_pow (96*257), Nat.mul_assoc 10]
    _ ≤ (256^28*2^188)*(l*(c-1))^28 := Nat.mul_le_mul_right _ constant
    _ = 256^28*(2^188*(l*(c-1))^28) := Nat.mul_assoc ..
    _ ≤ 256^28*k := Nat.mul_le_mul_left _ reserve

/-- A power of two is large enough both for the label strings and the seed. -/
theorem lengths (c k : Nat) (big : 2^9400 ≤ k) (fits : (c-1)^100 ≤ k) :
    let L := rough 40 k
    let v := rough 90 k + 1
    48*c ≤ L ∧ 0 < v ∧ c ≤ v ∧ 200*v ≤ k ∧ 4*seed v ≤ L ∧ k < (v-1)^90 := by
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) big
  have a : 9400 ≤ k.log2 := (Nat.le_log2 (Nat.ne_of_gt pos)).2 big
  have cmax : c ≤ rough 100 k := by
    have h := (Nat.pow_lt_pow_iff_left (n := 100) (by decide)).mp
      (Nat.lt_of_le_of_lt fits (powers k pos 100 (by decide)).2)
    omega
  have s : rough 100 k ≤ rough 90 k := by
    unfold rough
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have vbd : rough 90 k+1 ≤ 2^(k.log2/90+2) := by
    unfold rough
    rw [Nat.pow_succ 2 (k.log2/90+1)]
    have := Nat.two_pow_pos (k.log2/90+1)
    omega
  refine ⟨?_, Nat.succ_pos _, Nat.le_succ_of_le (Nat.le_trans cmax s), ?_, ?_, ?_⟩
  · calc
      48*c ≤ 2^6*rough 100 k := Nat.mul_le_mul (by decide) cmax
      _ ≤ rough 40 k := by unfold rough; rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      200*(rough 90 k+1) ≤ 2^8*2^(k.log2/90+2) := Nat.mul_le_mul (by decide) vbd
      _ ≤ 2^k.log2 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ k := Nat.log2_self_le (Nat.ne_of_gt pos)
  · unfold seed
    rw [← Nat.mul_assoc]
    calc
      4*23000*(rough 90 k+1)^2 ≤ 2^17*(2^(k.log2/90+2))^2 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left vbd _)
      _ ≤ rough 40 k := by
        unfold rough
        rw [← Nat.pow_mul, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact (powers k pos 90 (by decide)).2

/-- Integer conditions used to instantiate every field of Suitable. -/
theorem sufficient (c k : Nat) (large : 2^94 ≤ c) (big : 2^9400 ≤ k)
    (fits : (c-1)^100 ≤ k) :
    let L := rough 40 k
    let v := rough 90 k + 1
    48*c ≤ L ∧ 10*(width c L)^28 ≤ k ∧ 0 < v ∧ c ≤ v ∧ 200*v ≤ k ∧
    seed v ≤ width c L ∧ 2*(seed v + v) ≤ L ∧ k < (v-1)^90 := by
  obtain ⟨chi, vpos, input, entropy, short, root⟩ := lengths c k big fits
  have dim := dimension c k (by omega) big fits
  have space : rough 40 k ≤ width c (rough 40 k) := by
    unfold width
    have := Nat.mul_le_mul_left (8*rough 40 k) (by omega : 1 ≤ 6*c)
    omega
  have v : rough 90 k + 1 ≤ seed (rough 90 k + 1) := by
    unfold seed
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (rough 90 k+1)
    omega
  exact ⟨chi, dim, vpos, input, entropy, by omega, by omega, root⟩

theorem atPower (r a : Nat) : rough r (2^a) = 2^(a/r+1) := by
  unfold rough
  rw [Nat.log2_two_pow]

theorem witnessSize (e b : Nat) (eq : b=160+e*100) : (3*2^e)^100 ≤ 2^b := by
  rw [eq, Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add]
  exact Nat.mul_le_mul_right _ (by decide)

theorem witnessWidth (a b : Nat) (eq : b=204+a*28) : 2^b < 10*(144*2^a)^28 := by
  rw [eq, Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add 2 204, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)

/-- n = 2^c and k = 2^9360. This is in range for every candidate
cutoff 2^(2^j) with j ≤ 93, but the dimension condition fails. -/
theorem witness :
    let c := 3*2^92
    let k := 2^9360
    2^93 ≤ c ∧ 9360 ≤ c ∧ c^100 ≤ k ∧ k < 10*(width c (rough 40 k))^28 := by
  refine ⟨by decide, by decide, witnessSize 92 9360 rfl, ?_⟩
  have h : width (3*2^92) (rough 40 (2^9360)) = 144*2^327 := by
    exact (congrArg (width (3*2^92)) (atPower 40 9360)).trans
      ((show width (3*2^92) (2^235) = 144*(2^235*2^92) by decide).trans
        (congrArg (144*·) (Nat.pow_add 2 235 92).symm))
  exact Nat.lt_of_lt_of_eq (witnessWidth 327 9360 rfl) (congrArg (fun x => 10*x^28) h.symm)

#print axioms powers
#print axioms product
#print axioms margin
#print axioms dimension
#print axioms lengths
#print axioms sufficient
#print axioms atPower
#print axioms witnessSize
#print axioms witnessWidth
#print axioms witness

end Affine198
