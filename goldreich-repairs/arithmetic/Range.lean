import Bounds

/- Natural-number arithmetic only. The size n need not be a power of two.
   All logarithms below are integer binary logarithms. -/
namespace RangeCheck

/-- For a fixed A and q, one scale handles both coefficients from the paper.
    The formula for m is independent of A and q. -/
theorem linearRange (A q n : Nat) (hn : 2 ^ max 3 (A + q) ≤ n) :
    let m := n.log2 + 1
    q*m + 2 ≤ 2^m ∧ (A+q)*m + 2 ≤ 2^m ∧ n^q ≤ 2^(q*m) := by
  have pos : 0 < n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have big := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr hn
  have hm : 4 ≤ n.log2 + 1 := by omega
  refine ⟨BoundCheck.linear q _ hm (by omega),
    BoundCheck.linear (A+q) _ hm (by omega), ?_⟩
  rw [Nat.mul_comm q, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) q

/-- The second choice works at every size from two onward. -/
theorem powerRange (r n : Nat) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    let t := n.log2
    let m := 8*r*t
    let b := 2^(4*t)
    b + 2 ≤ 2^m ∧ n ≤ b := by
  have ht : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr hn
  exact ⟨BoundCheck.paperPower r _ hr ht,
    Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- A conditional rule at scales m ≥ M with the tighter cutoff can be
    applied at all three indices using one explicit threshold for n.
    P may be any property of the scale and index. -/
theorem transfer (P : Nat → Nat → Prop) (M A q r : Nat) (hr : 1 ≤ r)
    (rule : ∀ m b : Nat, M ≤ m → b + 2 ≤ 2^m → P m b)
    (n : Nat) (hn : 2 ^ max M (max 3 (A+q)) ≤ n) :
    let t := n.log2
    let m := t + 1
    P m (q*m) ∧ P m ((A+q)*m) ∧ P (8*r*t) (2^(4*t)) := by
  have pos : 0 < n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have big := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr hn
  have smaller : 2 ^ max 3 (A + q) ≤ n :=
    (Nat.le_log2 (Nat.ne_of_gt pos)).mp (by omega)
  have h2 : 2 ≤ n := (Nat.le_log2 (Nat.ne_of_gt pos) (k := 1)).mp (by omega)
  have ht : n.log2 ≤ 8*r*n.log2 :=
    Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨a, b, _⟩ := linearRange A q n smaller
  exact ⟨rule _ _ (by omega) a, rule _ _ (by omega) b,
    rule _ _ (by omega) (powerRange r n hr h2).1⟩

#print axioms linearRange
#print axioms powerRange
#print axioms transfer

end RangeCheck
