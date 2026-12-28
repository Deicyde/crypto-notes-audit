import Std

/- An abstract extension by two coordinates. The application uses two
   coordinates over a finite field with the trace pairing, and each index i
   makes a different choice of the first coordinate. -/
namespace Spread146

structure Vec (W : Type) where
  a : Bool
  b : Bool
  w : W

variable {W K I J : Type}
    (B : W → W → Bool) (C : K → K → Bool) (zero : K)
    (first second : I → W → K)

def nextB (x y : Vec W) := (x.a && y.b) ^^ (x.b && y.a) ^^ B x.w y.w

def cell (i : I) (z : K) (c : Bool) (x : Vec W) : Prop :=
  first i x.w = (if x.b then z else zero) ∧
  x.a = (C z (second i x.w) ^^ (x.b && c))

theorem cancel (a b c d e : Bool) :
    (((a ^^ (b && c)) && d) ^^ (b && (e ^^ (d && c))) ^^
       ((b && e) ^^ (d && a))) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem solve (a b u v w : Bool)
    (h : ((a && true) ^^ (b && u) ^^ ((b && w) ^^ v)) = false) :
    a = (v ^^ (b && (u ^^ w))) := by
  cases a <;> cases b <;> cases u <;> cases v <;> cases w <;> first | rfl | contradiction

variable (null : ∀ v, C zero v = false)
    (form : ∀ i x y, B x y =
      (C (first i x) (second i y) ^^ C (first i y) (second i x)))
    (equal : ∀ x y, ∃ i, first i x = first i y)
    (kernel : ∀ x, ∃ i, first i x = zero)

include null form in
theorem compatible {i : I} {z : K} {c : Bool} {x y : Vec W}
    (hx : cell C zero first second i z c x) (hy : cell C zero first second i z c y) :
    nextB B x y = false := by
  unfold nextB
  rw [form i, hx.1, hy.1, hx.2, hy.2]
  have value (b : Bool) (v : K) : C (if b then z else zero) v = (b && C z v) := by
    cases b <;> simp [null]
  rw [value, value]
  exact cancel _ _ _ _ _

include null form equal kernel in
theorem outside (x y : Vec W) (hy : y.b = true) (ok : nextB B x y = false) :
    ∃ i z c, cell C zero first second i z c x ∧ cell C zero first second i z c y := by
  have choose : ∃ i, first i x.w = (if x.b then first i y.w else zero) := by
    cases h : x.b
    · exact kernel _
    · exact equal _ _
  obtain ⟨i,hi⟩ := choose
  let z := first i y.w
  refine ⟨i,z,y.a ^^ C z (second i y.w),⟨hi,?_⟩,⟨by simp [hy,z],?_⟩⟩
  · have value : C (first i x.w) (second i y.w) = (x.b && C z (second i y.w)) := by
      rw [hi]
      cases x.b <;> simp [null,z]
    unfold nextB at ok
    rw [form i,hy,value] at ok
    exact solve _ _ _ _ _ ok
  · rw [hy]
    generalize C z (second i y.w) = b
    cases y.a <;> cases b <;> rfl

def extend (R : J → W → Prop) : J ⊕ (I × K × Bool) → Vec W → Prop
  | .inl j, x => x.b = false ∧ R j x.w
  | .inr (i,z,c), x => cell C zero first second i z c x

include null form equal kernel in
theorem extend_cover (R S : J → W → Prop)
    (old : ∀ x y, (∃ j, R j x ∧ S j y) ↔ B x y = false) (x y : Vec W) :
    (∃ t, extend C zero first second R t x ∧ extend C zero first second S t y) ↔
    nextB B x y = false := by
  constructor
  · rintro (⟨j,hx,hy⟩)
    rcases j with j | ⟨i,z,c⟩
    · change (x.b = false ∧ R j x.w) at hx
      change (y.b = false ∧ S j y.w) at hy
      simp [nextB,hx.1,hy.1,(old _ _).mp ⟨j,hx.2,hy.2⟩]
    · exact compatible B C zero first second null form (i:=i) (z:=z) (c:=c) hx hy
  · intro ok
    by_cases hy : y.b = true
    · obtain ⟨i,z,c,l,r⟩ := outside B C zero first second null form equal kernel x y hy ok
      exact ⟨.inr (i,z,c),l,r⟩
    by_cases hx : x.b = true
    · have sym : nextB B y x = false := by
        obtain ⟨i,_⟩ := kernel x.w
        unfold nextB at *
        rw [form i] at ok ⊢
        rw [Bool.xor_comm (C (first i y.w) (second i x.w)),
          Bool.and_comm y.a, Bool.and_comm y.b, Bool.xor_comm (x.b && y.a)]
        exact ok
      obtain ⟨i,z,c,l,r⟩ := outside B C zero first second null form equal kernel y x hx sym
      exact ⟨.inr (i,z,c),r,l⟩
    · have fx : x.b = false := Bool.eq_false_iff.mpr hx
      have fy : y.b = false := Bool.eq_false_iff.mpr hy
      obtain ⟨j,l,r⟩ := (old _ _).mpr (by simpa [nextB,fx,fy] using ok : B x.w y.w = false)
      exact ⟨.inl j,⟨fx,l⟩,⟨fy,r⟩⟩

def count : Nat → Nat
  | 0 => 50
  | k+1 => count k + (2^(k+3)+1) * 2^(k+3) * 2

theorem exact_count (k : Nat) : 3 * count k + 26 = 2 * 4^(k+3) + 6 * 2^(k+3) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq : (2^(k+3)+1)*2^(k+3) = 4^(k+3) + 2^(k+3) := by
      rw [Nat.add_mul,← Nat.mul_pow, Nat.one_mul]
    rw [count,eq, Nat.pow_succ 4 (k+3), Nat.pow_succ 2 (k+3)]
    omega

theorem four_lower (p h l : Nat)
    (edges : 105 ≤ 7*(p+h) + 9*l)
    (through : 90 ≤ 6*p + 6*l + 7*h)
    (inside : 90 ≤ 6*h + 6*l + 7*p) : 15 ≤ p+h+l := by omega

#print axioms cancel
#print axioms solve
#print axioms compatible
#print axioms outside
#print axioms extend_cover
#print axioms exact_count
#print axioms four_lower
end Spread146
