import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The anticommutator Gram criterion for size two. A triple is the
traceless matrix with rows (x,y), (z,-x). -/
namespace Rank208.Fields
variable {K : Type} [Field K]

abbrev V (K : Type) := K × K × K

def g (u v : V K) : K := 2*u.1*v.1 + u.2.1*v.2.2 + u.2.2*v.2.1

def volume (a b c : V K) : K :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1*(b.1*c.2.2-b.2.2*c.1) +
    a.2.2*(b.1*c.2.1-b.2.1*c.1)

structure Chain (a b c d : V K) : Prop where
  aa : g a a = 2
  bb : g b b = 2
  cc : g c c = 2
  dd : g d d = 2
  ab : g a b = -1
  bc : g b c = -1
  cd : g c d = -1
  ac : g a c = 0
  ad : g a d = 0
  bd : g b d = 0

theorem symm (u v : V K) : g u v = g v u := by unfold g; ring

theorem gram3 (a b c : V K) :
    g a a * (g b b * g c c - g b c ^ 2) -
    g a b * (g a b * g c c - g b c * g a c) +
    g a c * (g a b * g b c - g b b * g a c) = -2 * volume a b c ^ 2 := by
  unfold g volume
  ring

theorem expand (a b c d x : V K) :
    volume a b c * g x d = volume d b c * g x a +
      volume a d c * g x b + volume a b d * g x c := by
  unfold g volume
  ring

theorem necessary {a b c d : V K} (two : (2 : K) ≠ 0) (h : Chain a b c d) :
    (5 : K) = 0 ∧ ∃ t : K, t^2 = 2 := by
  have vol := gram3 a b c
  rw [h.aa,h.bb,h.cc,h.ab,h.bc,h.ac] at vol
  have sq : volume a b c ^ 2 = -2 := by
    apply mul_left_cancel₀ two
    linear_combination vol
  have ne : volume a b c ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at sq
    exact neg_ne_zero.mpr two sq.symm
  have x := expand a b c d a
  have y := expand a b c d b
  have z := expand a b c d c
  have w := expand a b c d d
  rw [h.aa,h.ab,h.ac,h.ad] at x
  rw [symm b a,h.ab,h.bb,h.bc,h.bd] at y
  rw [symm c a,symm c b,h.ac,h.bc,h.cc,h.cd] at z
  rw [symm d a,symm d b,symm d c,h.ad,h.bd,h.cd,h.dd] at w
  have five : (5 : K) = 0 := by
    apply mul_left_cancel₀ ne
    linear_combination x+2*y+3*z+4*w
  exact ⟨five,2 * volume a b c,by linear_combination 4*sq-2*five⟩

theorem sufficient (five : (5 : K) = 0) {t : K} (sq : t^2 = 2) :
    Chain (1,0,0) (2,1,2) (0,1+3*t,2-t) (0,-t,2*t) := by
  constructor <;> simp only [g]
  · ring
  · linear_combination 2*five
  · linear_combination -6*sq+(2*t-2)*five
  · linear_combination -4*sq-2*five
  · linear_combination five
  · linear_combination (1+t)*five
  · linear_combination 7*sq+3*five
  · ring
  · ring
  · ring

theorem criterion (two : (2 : K) ≠ 0) :
    (∃ a b c d : V K, Chain a b c d) ↔ (5 : K) = 0 ∧ ∃ t : K, t^2 = 2 := by
  constructor
  · rintro ⟨_,_,_,_,h⟩
    exact necessary two h
  · rintro ⟨h,t,sq⟩
    exact ⟨_,_,_,_,sufficient h sq⟩

#print axioms symm
#print axioms gram3
#print axioms expand
#print axioms necessary
#print axioms sufficient
#print axioms criterion
end Rank208.Fields
