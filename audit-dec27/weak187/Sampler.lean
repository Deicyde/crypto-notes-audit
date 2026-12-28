import Std

namespace Weak187

/-- A large coordinate and a small independent pad. The output consists
of a residual index and a small coordinate. -/
abbrev Point := Nat × Nat

def OK (Q q : Nat) (p : Point) : Prop := p.1 < Q ∧ p.2 < q

def swap (q r : Nat) (p : Point) : Point :=
  if p.1 < r*q then (q*(p.1/q) + p.2, p.1%q) else p

def neg (q x : Nat) := if x = 0 then 0 else q-x

def down (Q q r : Nat) (p : Point) : Point :=
  let u := swap q (2*r) (neg Q p.1, p.2)
  (u.1, neg q u.2)

def up (Q q r : Nat) (p : Point) : Point :=
  let u := swap q (2*r) (p.1, neg q p.2)
  (neg Q u.1, u.2)

variable {Q q r x y z : Nat} {p : Point}

theorem neg_valid (h : x < q) : neg q x < q ∧ neg q (neg q x) = x := by
  unfold neg
  split <;> split <;> omega

theorem neg_zero (h : x < q) : (x + neg q x) % q = 0 := by
  by_cases t : x = 0
  · simp [t, neg]
  · have eq : x + neg q x = q := by unfold neg; split <;> omega
    rw [eq, Nat.mod_self]

theorem block (hx : x < r*q) (hy : y < q) :
    q*(x/q)+y < r*q := by
  have le := (Nat.div_lt_iff_lt_mul (show 0 < q by omega)).2 hx
  have a := Nat.mul_le_mul_left q le
  rw [Nat.mul_succ, Nat.mul_comm q r] at a
  omega

theorem swap_valid (size : r*q ≤ Q) (h : OK Q q p) : OK Q q (swap q r p) := by
  unfold swap
  split
  next lt => exact ⟨Nat.lt_of_lt_of_le (block lt h.2) size, Nat.mod_lt _ (Nat.zero_lt_of_lt h.2)⟩
  next => exact h

theorem swap_twice (hy : p.2 < q) : swap q r (swap q r p) = p := by
  have pos := Nat.zero_lt_of_lt hy
  by_cases hx : p.1 < r*q
  · have lt := block hx hy
    simp only [swap, hx, ite_true, lt, Nat.mul_add_div pos, Nat.div_eq_of_lt hy,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hy, Nat.div_add_mod]
  · simp [swap,hx]

theorem down_up (size : 2*r*q ≤ Q) (h : OK Q q p) :
    OK Q q (down Q q r p) ∧ up Q q r (down Q q r p) = p := by
  let a : Point := (neg Q p.1, p.2)
  have v : OK Q q a := ⟨(neg_valid h.1).1,h.2⟩
  have u := swap_valid size v
  refine ⟨⟨u.1, (neg_valid u.2).1⟩,?_⟩
  change (neg Q (swap q (2*r) ((swap q (2*r) a).1, neg q (neg q (swap q (2*r) a).2))).1,
    (swap q (2*r) ((swap q (2*r) a).1, neg q (neg q (swap q (2*r) a).2))).2) = p
  rw [(neg_valid u.2).2]
  simp only [swap_twice v.2]
  exact Prod.ext (neg_valid h.1).2 rfl

theorem up_down (size : 2*r*q ≤ Q) (h : OK Q q p) :
    OK Q q (up Q q r p) ∧ down Q q r (up Q q r p) = p := by
  let a : Point := (p.1,neg q p.2)
  have v : OK Q q a := ⟨h.1,(neg_valid h.2).1⟩
  have u := swap_valid size v
  refine ⟨⟨(neg_valid u.1).1, u.2⟩,?_⟩
  change ((swap q (2*r) (neg Q (neg Q (swap q (2*r) a).1), (swap q (2*r) a).2)).1,
    neg q (swap q (2*r) (neg Q (neg Q (swap q (2*r) a).1), (swap q (2*r) a).2)).2) = p
  rw [(neg_valid u.1).2]
  simp only [swap_twice v.2]
  exact Prod.ext rfl (neg_valid h.2).2

/-- The third small residue determines the residue of the sum. -/
theorem residue (hx : x < q) (hz : z < q)
    (ok : (x+y+z)%q = 0) : (x+y)%q = neg q z := by
  have pos : 0 < q := Nat.zero_lt_of_lt hx
  have lt := Nat.mod_lt (x+y) pos
  rw [Nat.add_mod (x+y), Nat.mod_eq_of_lt hz] at ok
  by_cases u : (x+y)%q + z < q
  · rw [Nat.mod_eq_of_lt u] at ok
    unfold neg; split <;> omega
  · have h := Nat.le_of_not_gt u
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at ok
    unfold neg; split <;> omega

#print axioms neg_valid
#print axioms neg_zero
#print axioms block
#print axioms swap_valid
#print axioms swap_twice
#print axioms down_up
#print axioms up_down
#print axioms residue

end Weak187
