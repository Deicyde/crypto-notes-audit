import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-! Independent checks for the regular Tanner graph. The line lemmas use
the Frobenius identities and the description of the subfield intersections.
The cycle argument uses a minimal-polynomial divisor of the four entries
of the product minus the identity. -/

noncomputable section
namespace Graph203

open Polynomial

variable {F : Type} [Field F] {h : ℕ}

/-- In a quadratic finite extension the indicator of the smaller field
is a polynomial of degree at most h(h-1). -/
theorem indicatorValue (hpos : 2 ≤ h) (sub : ∀ x y : F, (x-y)^h = x^h-y^h)
    (twice : ∀ x : F, (x^h)^h = x) (x : F) [Decidable (x^h = x)] :
    1 + (x^h - x)^(h-1) = if x^h = x then 1 else 0 := by
  by_cases eq : x^h = x
  · simp [eq, zero_pow (show h-1 ≠ 0 by omega)]
  · have anti : (x^h-x)^h = -(x^h-x) := by rw [sub, twice, neg_sub]
    have val : (x^h - x)^(h-1) = -1 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr eq)
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ h by omega), anti, neg_one_mul]
    rw [ite_eq_right eq,val,add_neg_cancel]

/-- Subgroup membership on a translated line is an affine coset
membership test as soon as the line meets the subgroup. -/
theorem slice {G : Type} [Group G] (H : Subgroup G) (g : G) (u : F → G)
    (diff : ∀ x y, (u x)⁻¹ * u y = u (y-x))
    (small : ∀ t : F, u t ∈ H ↔ t^h = t) (s : F) (hs : g * u s ∈ H) (t : F) :
    g * u t ∈ H ↔ (t-s)^h = t-s := by
  have z : (g * u s)⁻¹ * (g * u t) = u (t-s) := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, diff]
  rw [← small, ← z, H.mul_mem_cancel_left (H.inv_mem hs)]

/-- A translated subfield indicator, including the empty line. -/
theorem localWord (hbig : 2 ≤ h) (sub : ∀ x y : F, (x-y)^h = x^h-y^h)
    (twice : ∀ x : F, (x^h)^h = x) (P : F → Prop) [DecidablePred P]
    (coset : ∀ s, P s → ∀ t, P t ↔ (t-s)^h = t-s) :
    ∃ p : F[X], p.natDegree ≤ h*(h-1) ∧ ∀ t, p.eval t = if P t then 1 else 0 := by
  classical
  by_cases ex : ∃ s, P s
  · obtain ⟨s,hs⟩ := ex
    let Y : F[X] := X - C s
    refine ⟨1 + (Y^h - Y)^(h-1), ?_, fun t => ?_⟩
    · have y : Y.natDegree ≤ 1 := natDegree_X_sub_C_le s
      have bound : (Y^h - Y).natDegree ≤ h := by
        apply (natDegree_sub_le _ _).trans
        rw [natDegree_pow]
        exact max_le ((Nat.mul_le_mul_left h y).trans (by simp)) (by omega)
      apply (natDegree_add_le _ _).trans
      rw [natDegree_one, natDegree_pow]
      exact max_le (Nat.zero_le _) ((Nat.mul_le_mul_left (h-1) bound).trans (le_of_eq (Nat.mul_comm _ _)))
    · have id := indicatorValue hbig sub twice (t-s)
      simp only [Y,eval_add,eval_one,eval_pow,eval_sub,eval_X,eval_C]
      rw [id]
      simp only [coset s hs t]
  · refine ⟨0,by simp,fun t => ?_⟩
    simp [show ¬P t from fun ht => ex ⟨t,ht⟩]

/-- The vertices touched by H induce exactly H when an upper-lower
product in H forces its upper factor into H. -/
theorem induced {G : Type} [Group G] (H A B : Subgroup G)
    (factors : ∀ x ∈ A, ∀ y ∈ B, x*y⁻¹ ∈ H → x ∈ H) (g : G) :
    ((∃ j ∈ H, ∃ x ∈ A, g = j*x) ∧ (∃ k ∈ H, ∃ y ∈ B, g = k*y)) ↔ g ∈ H := by
  constructor
  · rintro ⟨⟨j,hj,x,hx,ex⟩,⟨k,hk,y,hy,ey⟩⟩
    have eq : x*y⁻¹ = j⁻¹*k := by
      calc
        x*y⁻¹ = (j⁻¹*(j*x))*y⁻¹ := by rw [inv_mul_cancel_left]
        _ = j⁻¹*k := by rw [← ex,ey,mul_assoc,mul_inv_cancel_right]
    have mem : x*y⁻¹ ∈ H := by
      rw [eq]
      exact H.mul_mem (H.inv_mem hj) hk
    rw [ex]
    exact H.mul_mem hj (factors x hx y hy mem)
  · intro hg
    exact ⟨⟨g,hg,1,A.one_mem,(mul_one g).symm⟩,⟨g,hg,1,B.one_mem,(mul_one g).symm⟩⟩

/-- The product of r pairs U(uX)L(v), read from right to left. -/
inductive Pairs : ℕ → F[X] → F[X] → F[X] → F[X] → Prop
  | start : Pairs 0 1 0 0 1
  | step {r : ℕ} {a b c d : F[X]} {u v : F} (hu : u ≠ 0) (hv : v ≠ 0)
      (prev : Pairs r a b c d) :
      Pairs (r+1) (X * (C u * (C v * a + c)) + a)
        (X * (C u * (C v * b + d)) + b) (C v * a + c) (C v * b + d)

variable {r : ℕ} {a b c d : F[X]}

theorem invariant (prod : Pairs r a b c d) :
    a*d-b*c=1 ∧ a.eval 0=1 ∧ b.eval 0=0 ∧ d.eval 0=1 ∧ a.natDegree=r ∧
    b.natDegree ≤ r ∧ (c=0 ∨ c.natDegree < r) ∧
    d.natDegree ≤ r ∧ (0 < r → d.natDegree < r) := by
  induction prod with
  | start => simp
  | @step r a b c d u v hu hv _ ih =>
    obtain ⟨det,ea,eb,ed,da,db,dc,dd,_⟩ := ih
    have left : (C v * a + c).natDegree = r := by
      rcases dc with h0|hc
      · rw [h0, add_zero, natDegree_C_mul hv, da]
      · rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul hv, da]
        rwa [natDegree_C_mul hv, da]
    have left_ne : C v * a + c ≠ 0 := by
      intro he
      have hr : r = 0 := by rw [← left, he, natDegree_zero]
      have h0 : c = 0 := dc.resolve_right (by omega)
      have hx := congrArg (eval 0) he
      simp [ea,h0,hv] at hx
    have right : (C v * b + d).natDegree ≤ r :=
      (natDegree_add_le _ _).trans (max_le (by rwa [natDegree_C_mul hv]) dd)
    have rise : (X * (C u * (C v * a + c))).natDegree = r+1 := by
      rw [natDegree_mul X_ne_zero (mul_ne_zero (C_ne_zero.mpr hu) left_ne),
          natDegree_X, natDegree_C_mul hu, left, Nat.add_comm]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Or.inr (by omega), by omega, by omega⟩
    · rw [← det]
      ring
    · simp [ea]
    · simp [eb]
    · simp [ed,eb]
    · exact (natDegree_add_eq_left_of_natDegree_lt (show a.natDegree <
        (X * (C u * (C v * a + c))).natDegree by omega)).trans rise
    · apply (natDegree_add_le _ _).trans
      apply max_le _ (by omega)
      apply (natDegree_mul_le).trans
      rw [natDegree_X,natDegree_C_mul hu]
      omega

/-- A closed alternating walk with nonzero turns. P is any common
divisor of the entries of the product minus I, nonzero at the origin. -/
theorem cycle (prod : Pairs r a b c d) (hr : 0 < r) (P : F[X])
    (P0 : P.eval 0 ≠ 0) (ha : P ∣ a-1) (hb : P ∣ b) (hc : P ∣ c)
    (hd : P ∣ d-1) : 4 * P.natDegree + 2 ≤ 2*r := by
  obtain ⟨det,ea,_,ed,da,_,_,_,dd⟩ := invariant prod
  let t : F[X] := a+d-(1+1)
  have dt : t.natDegree = r := by
    have sum : (a+d).natDegree = r :=
      (natDegree_add_eq_left_of_natDegree_lt (show d.natDegree < a.natDegree by
        rw [da]; exact dd hr)).trans da
    apply (natDegree_sub_eq_left_of_natDegree_lt _).trans sum
    have lim := natDegree_add_le (1 : F[X]) 1
    rw [natDegree_one] at lim
    omega
  have factor : P^2 ∣ t := by
    have identity : t = b*c - (a-1)*(d-1) := by
      calc
        t = b*c - (a-1)*(d-1) + (a*d-b*c-1) := by dsimp [t]; ring
        _ = _ := by rw [det,sub_self,add_zero]
    rw [sq,identity]
    exact dvd_sub (mul_dvd_mul hb hc) (mul_dvd_mul ha hd)
  obtain ⟨R,eq⟩ := factor
  have nz : P ≠ 0 := fun e => P0 (by rw [e,eval_zero])
  have rnz : R ≠ 0 := by
    intro e
    rw [eq,e,mul_zero,natDegree_zero] at dt
    omega
  have rz : R.eval 0 = 0 := by
    have tz : t.eval 0 = 0 := by simp [t,ea,ed]
    rw [eq,eval_mul,eval_pow] at tz
    exact (mul_eq_zero.mp tz).resolve_left (pow_ne_zero 2 P0)
  have pos : R.natDegree ≠ 0 := by
    intro he
    have rc := eq_C_of_natDegree_eq_zero he
    have cf : R.coeff 0 = 0 := by simpa using (congrArg (eval 0) rc).symm.trans rz
    exact rnz (rc.trans (by rw [cf,map_zero]))
  rw [eq,natDegree_mul (pow_ne_zero 2 nz) rnz,natDegree_pow] at dt
  omega

/-- A line through all three diagonal points of the standard
projective quadrangle has zero coefficients when two is nonzero. -/
theorem diagonal (two : (1 : F) + 1 ≠ 0) (x y z : F)
    (xy : x+y=0) (xz : x+z=0) (yz : y+z=0) : x=0 ∧ y=0 ∧ z=0 := by
  have he : (1+1)*x = 0 := by
    calc
      (1+1)*x = (x+y)+(x+z)-(y+z) := by ring
      _ = 0 := by rw [xy,xz,yz,zero_add,sub_zero]
  have hx := (mul_eq_zero.mp he).resolve_left two
  exact ⟨hx,by simpa [hx] using xy,by simpa [hx] using xz⟩

#print axioms indicatorValue
#print axioms slice
#print axioms localWord
#print axioms induced
#print axioms invariant
#print axioms cycle
#print axioms diagonal

end Graph203
