import Std

/-! Pointwise tests and two general implications for Appendix B. -/
namespace Boundary

abbrev Bits := Bool × Bool × Bool

def weight (x : Bits) := x.1.toNat + x.2.1.toNat + x.2.2.toNat

def meet (x y : Bits) : Bits :=
  (x.1 && y.1, x.2.1 && y.2.1, x.2.2 && y.2.2)

def change (x y : Bits) : Bits :=
  (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2 ^^ y.2.2)

abbrev valid (x : Bits) := weight x % 2 = 0

theorem code_distance : ∀ a b : Bits, valid a → valid b → a ≠ b →
    1 < weight (change a b) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem strict_edges : ∀ a b : Bits, 1 < weight a → 1 < weight b →
    0 < weight (meet a b) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem missed_trial :
    let z := (false, false, false)
    let y := (false, true, true)
    let h := (true, false, false)
    valid z ∧ valid y ∧ weight (change y z) = 2 ∧ weight h = 1 ∧
    weight (meet (change y z) h) = 0 := by decide

-- t and s count the left and right vertices outside the excluded rectangle.
-- A failed edge test forces both bounds on the omissions.
theorem no_missed_strict_pair (a p q t s : Nat)
    (left : a < p + t) (right : a < q + s)
    (omitted_left : p + s ≤ a + 1) (omitted_right : q + t ≤ a) : False := by
  omega

-- In the centered mixing argument, scale both densities by n.
theorem centered_contradiction (q n a b : Nat) (ha : n ≤ q*a)
    (hb : n ≤ q*b) (pb : 0 < b)
    (ub : b ≤ n) (edgeless : q*a * (q*b) ≤ (n-a)*(n-b)) : False := by
  have low := Nat.mul_le_mul ha hb
  have high := Nat.mul_le_mul (Nat.sub_le n a) (Nat.le_refl (n-b))
  have pos : 0 < n := by omega
  have small : n*(n-b) < n*n := Nat.mul_lt_mul_of_pos_left (by omega) pos
  omega

-- Optionally flip any chosen free bits in each table row. The row-distance
-- bound forces at most one accepting choice among all masks.
theorem fiber_injection {X M : Type} (A B : X → Prop)
    (flip : X → M → X) (stable : ∀ x m, B x → B (flip x m))
    (cancel : ∀ x y m, flip x m = flip y m → x = y)
    (miss : ∀ x y i j, A x → A y → flip x i = flip y j → i = j) :
    ∃ f : ({x : X // A x ∧ B x} × M) → {x : X // B x}, ∀ u v, f u = f v → u = v := by
  refine ⟨fun u => ⟨flip u.1.val u.2, stable _ _ u.1.property.2⟩, ?_⟩
  rintro ⟨⟨x, ax, bx⟩, i⟩ ⟨⟨y, ay, by'⟩, j⟩ eq
  have h : flip x i = flip y j := congrArg Subtype.val eq
  have same := miss x y i j ax ay h
  subst j
  have xy := cancel x y i h
  subst y
  rfl

#print axioms code_distance
#print axioms strict_edges
#print axioms missed_trial
#print axioms no_missed_strict_pair
#print axioms centered_contradiction
#print axioms fiber_injection

end Boundary
