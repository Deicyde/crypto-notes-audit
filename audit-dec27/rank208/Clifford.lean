import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-! Four consecutive involutions. Only the ten displayed squares are
assumed. The linear-algebraic conclusions hold over every field of
characteristic different from two, with a further exclusion of
characteristic five for divisibility by four. -/

namespace Rank208.Clifford

section Algebra
variable {R : Type*} [Ring R]

structure Intervals (a b c d : R) : Prop where
  ha : a ^ 2 = 1
  hb : b ^ 2 = 1
  hc : c ^ 2 = 1
  hd : d ^ 2 = 1
  hab : (a+b) ^ 2 = 1
  hbc : (b+c) ^ 2 = 1
  hcd : (c+d) ^ 2 = 1
  habc : (a+b+c) ^ 2 = 1
  hbcd : (b+c+d) ^ 2 = 1
  habcd : (a+b+c+d) ^ 2 = 1

def J (x y : R) := x*y + y*x

theorem jadd (x y z : R) : J (x+y) z = J x z + J y z := by
  unfold J
  noncomm_ring

theorem jadd' (x y z : R) : J x (y+z) = J x y + J x z := by
  unfold J
  noncomm_ring

theorem square_sum (x y : R) : (x+y)^2 = x^2 + y^2 + J x y := by
  unfold J
  noncomm_ring

theorem diag {x : R} (h : x^2 = 1) : J x x = 2 := by
  rw [J, ← pow_two, h, one_add_one_eq_two]

theorem adjacent {x y : R} (h : x^2 = 1) (k : y^2 = 1) (w : (x+y)^2 = 1) :
    J x y = -1 := by
  rw [square_sum, h, k] at w
  calc
    _ = (1 + 1 + J x y) - (1 + 1) := by abel
    _ = _ := by rw [w]; abel

theorem apart {x y z : R} (h : (x+y)^2 = 1) (k : y^2 = 1) (l : z^2 = 1)
    (u : (y+z)^2 = 1) (w : (x+y+z)^2 = 1) : J x z = 0 := by
  have e := adjacent h l w
  rw [jadd, adjacent k l u] at e
  exact add_right_cancel (e.trans (zero_add _).symm)

/-- Orthogonalize a,b,c,d. Keep a,c and use p = a+2b+c and
q = a+2b+3c+4d as the remaining two generators. -/
theorem orthogonal {a b c d : R} (h : Intervals a b c d) :
    ∃ p q : R, p^2 = 2 ∧ q^2 = 10 ∧ J a c = 0 ∧ J a p = 0 ∧ J a q = 0 ∧
      J c p = 0 ∧ J c q = 0 ∧ J p q = 0 := by
  have ab := adjacent h.ha h.hb h.hab
  have bc := adjacent h.hb h.hc h.hbc
  have cd := adjacent h.hc h.hd h.hcd
  have ac := apart h.hab h.hb h.hc h.hbc h.habc
  have bd := apart h.hbc h.hc h.hd h.hcd h.hbcd
  have ad := apart (x := a) (y := b+c) (z := d)
    (by rw [← add_assoc]; exact h.habc) h.hbc h.hd h.hbcd (by rw [← add_assoc a]; exact h.habcd)
  have ca : J c a = 0 := by rwa [J,add_comm]
  have cb : J c b = -1 := by rwa [J,add_comm]
  let p := a+b+(b+c)
  let v := c+d+d
  have pp : p^2 = 2 := by
    unfold p
    rw [square_sum,h.hab,h.hbc]
    simp only [jadd,jadd',ab,ac,diag h.hb,bc]
    norm_num
  have vv : v^2 = 3 := by
    unfold v
    rw [square_sum,h.hcd,h.hd,jadd,cd,diag h.hd]
    norm_num
  have ap : J a p = 0 := by
    simp only [p, jadd', diag h.ha, ab, ac]
    norm_num
  have cp : J c p = 0 := by
    simp only [p, jadd', ca, cb, diag h.hc]
    norm_num
  have av : J a v = 0 := by simp [v,jadd',ac,ad]
  have cv : J c v = 0 := by
    simp only [v,jadd',diag h.hc,cd]
    norm_num
  have pv : J p v = -2 := by
    simp only [p,v,jadd,jadd',ac,ad,bc,bd,diag h.hc,cd]
    norm_num
  have jp : J p p = 4 := by rw [J, ← pow_two, pp]; norm_num
  have jv : J v v = 6 := by rw [J, ← pow_two, vv]; norm_num
  refine ⟨p,p+v+v,pp,?_,ac,ap,?_,cp,?_,?_⟩
  · rw [square_sum, square_sum, pp, vv, jadd p v v, pv, jv]
    norm_num
  · simp [jadd',ap,av]
  · simp [jadd',cp,cv]
  · rw [jadd', jadd', jp, pv]
    norm_num

theorem reversed {a b : R} (h : J a b = 0) : a*b = -(b*a) :=
  eq_neg_of_add_eq_zero_left h

theorem flipped {a b : R} (h : J a b = 0) : J b a = 0 := by
  unfold J at h ⊢
  rwa [add_comm]

theorem comm_product {a b c : R} (h : J a b = 0) (k : J a c = 0) :
    a * (b*c) = (b*c) * a := by
  rw [← mul_assoc, reversed h, neg_mul, mul_assoc, reversed k, mul_neg, neg_neg, mul_assoc]

theorem reduce_product {c p : R} (q : R) (hc : c^2 = 1) (h : J c p = 0) :
    (c*p)*(c*q) = -(p*q) := by
  rw [mul_assoc, ← mul_assoc p, reversed (flipped h), neg_mul, mul_neg, mul_assoc,
    ← mul_assoc c, ← pow_two, hc, one_mul]

end Algebra

section Linear
open Module Module.End
variable {K V : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]

def Halves (a : End K V) : Prop :=
  finrank K (a.eigenspace 1) = finrank K (a.eigenspace (-1)) ∧
  finrank K V = 2 * finrank K (a.eigenspace 1)

omit [NeZero (2 : K)] in
theorem det_ne {x : End K V} {p : K} (h : x*x = p • (1 : End K V)) (hp : p ≠ 0) :
    LinearMap.det x ≠ 0 := by
  have hx := congrArg LinearMap.det h
  rw [map_mul, LinearMap.det_smul, map_one, mul_one] at hx
  intro he
  rw [he,zero_mul] at hx
  exact pow_ne_zero _ hp hx.symm

theorem even_dim {x y : End K V} {p q : K} (hx : x*x = p • (1 : End K V))
    (hy : y*y = q • (1 : End K V)) (hp : p ≠ 0) (hq : q ≠ 0) (xy : J x y = 0) :
    Even (finrank K V) := by
  have ht : x*y = (-1 : K) • (y*x) := by rw [neg_one_smul]; exact reversed xy
  have he := congrArg LinearMap.det ht
  rw [map_mul, LinearMap.det_smul, map_mul, mul_comm (LinearMap.det y)] at he
  apply (neg_one_pow_eq_one_iff_even (show (-1 : K) ≠ 1 from by
    intro e
    exact NeZero.ne (2 : K) (by rw [← one_add_one_eq_two]; exact neg_eq_iff_add_eq_zero.mp e))).mp
  exact mul_right_cancel₀ (mul_ne_zero (det_ne hx hp) (det_ne hy hq)) (he.symm.trans (one_mul _).symm)

theorem even_fixed {a x y : End K V} {p q : K} (hx : x*x = p • (1 : End K V))
    (hy : y*y = q • (1 : End K V)) (hp : p ≠ 0) (hq : q ≠ 0) (xy : J x y = 0)
    (ax : a*x = x*a) (ay : a*y = y*a) : Even (finrank K (a.eigenspace 1)) := by
  let S := a.eigenspace 1
  have keeps (w : End K V) (h : a*w = w*a) : ∀ u ∈ S, w u ∈ S := by
    intro u hu
    rw [mem_eigenspace_iff, one_smul] at hu ⊢
    have eq := DFunLike.congr_fun h u
    change a (w u) = w (a u) at eq
    rw [eq,hu]
  let X : End K S := x.restrict (keeps x ax)
  let Y : End K S := y.restrict (keeps y ay)
  apply even_dim (x := X) (y := Y) (p := p) (q := q) _ _ hp hq
  · unfold J at xy ⊢
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact DFunLike.congr_fun xy u.val
  · apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact DFunLike.congr_fun hx u.val
  · apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact DFunLike.congr_fun hy u.val

variable [FiniteDimensional K V]

/-- Anticommutation with a nonsingular endomorphism exchanges the two
eigenspaces. The involution identity makes their dimensions add to the total. -/
theorem halves {a u : End K V} {p : K} (ha : a^2 = 1)
    (hu : u*u = p • (1 : End K V)) (hp : p ≠ 0) (anti : J a u = 0) : Halves a := by
  have aa (v : V) : a (a v) = v := by
    rw [pow_two] at ha
    exact DFunLike.congr_fun ha v
  have uu (v : V) : u (u v) = p • v := DFunLike.congr_fun hu v
  have inj : Function.Injective u := by
    intro v w h
    have eq := congrArg u h
    rw [uu,uu] at eq
    have e := congrArg (fun z : V => p⁻¹ • z) eq
    simpa only [inv_smul_smul₀ hp] using e
  have le (z : K) : finrank K (a.eigenspace z) ≤ finrank K (a.eigenspace (-z)) := by
    have maps : ∀ v ∈ a.eigenspace z, u v ∈ a.eigenspace (-z) := by
      intro v hv
      rw [mem_eigenspace_iff] at hv ⊢
      have h := DFunLike.congr_fun (reversed anti) v
      change a (u v) = -u (a v) at h
      rw [h,hv,map_smul,neg_smul]
    apply LinearMap.finrank_le_finrank_of_injective (f := u.restrict maps)
    intro x y e
    exact Subtype.ext (inj (congrArg Subtype.val e))
  have same : finrank K (a.eigenspace 1) = finrank K (a.eigenspace (-1)) :=
    le_antisymm (le 1) (by
      have rev := le (-1)
      rw [neg_neg] at rev
      exact rev)
  have range : LinearMap.range (a+1) = a.eigenspace 1 := by
    ext v
    rw [mem_eigenspace_iff, one_smul, LinearMap.mem_range]
    constructor
    · rintro ⟨w,rfl⟩
      simp [aa, add_comm]
    · intro hv
      refine ⟨(2 : K)⁻¹ • v, ?_⟩
      rw [map_smul, LinearMap.add_apply, Module.End.one_apply, hv, ← two_smul K v,
        inv_smul_smul₀ (NeZero.ne (2 : K))]
  have ker : LinearMap.ker (a+1) = a.eigenspace (-1) := by
    rw [eigenspace_def, neg_one_smul, sub_neg_eq_add]
  have rk := (a+1).finrank_range_add_finrank_ker
  rw [range, ker, ← same, ← two_mul] at rk
  exact ⟨same,rk.symm⟩

theorem paired {a u : End K V} (ha : a^2 = 1) (hu : u^2 = 1)
    (h : J a u = 0) : Halves a :=
  halves (p := 1) ha (by rw [one_smul,← pow_two]; exact hu) one_ne_zero h

theorem divisible [NeZero (10 : K)] {a b c d : End K V} (h : Intervals a b c d) : 4 ∣ finrank K V := by
  obtain ⟨p,q,pp,qq,ac,ap,aq,cp,cq,pq⟩ := orthogonal h
  have hp : (c*p)*(c*p) = (-2 : K) • (1 : End K V) := by
    rw [reduce_product p h.hc cp, ← pow_two, pp, ← Algebra.algebraMap_eq_smul_one, map_neg, map_ofNat]
  have hq : (c*q)*(c*q) = (-10 : K) • (1 : End K V) := by
    rw [reduce_product q h.hc cq, ← pow_two, qq, ← Algebra.algebraMap_eq_smul_one, map_neg, map_ofNat]
  have anti : J (c*p) (c*q) = 0 := by
    rw [J, reduce_product q h.hc cp, reduce_product p h.hc cq, ← neg_add, ← J, pq, neg_zero]
  obtain ⟨k,hk⟩ := even_fixed hp hq (neg_ne_zero.mpr (NeZero.ne (2:K)))
    (neg_ne_zero.mpr (NeZero.ne (10:K))) anti
    (comm_product ac ap) (comm_product ac aq)
  have hn := (paired h.ha h.hc ac).2
  exact ⟨k, by omega⟩

/-- List membership covers all ten nonempty contiguous interval sums. -/
theorem every_interval {a b c d : End K V} (h : Intervals a b c d)
    (w : End K V) (hw : w ∈ [a,b,c,d,a+b,b+c,c+d,a+b+c,b+c+d,a+b+c+d]) : Halves w := by
  have ab := adjacent h.ha h.hb h.hab
  have bc := adjacent h.hb h.hc h.hbc
  have cd := adjacent h.hc h.hd h.hcd
  have ac := apart h.hab h.hb h.hc h.hbc h.habc
  have bd := apart h.hbc h.hc h.hd h.hcd h.hbcd
  have ad := apart (x := a) (y := b+c) (z := d)
    (by rw [← add_assoc]; exact h.habc) h.hbc h.hd h.hbcd (by rw [← add_assoc a]; exact h.habcd)
  have ba : J b a = -1 := by rwa [J,add_comm]
  have ca := flipped ac
  have cb : J c b = -1 := by rwa [J,add_comm]
  have da := flipped ad
  have db := flipped bd
  have dc : J d c = -1 := by rwa [J,add_comm]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact paired h.ha h.hc ac
  · exact paired h.hb h.hd bd
  · exact paired h.hc h.ha ca
  · exact paired h.hd h.hb db
  · exact paired h.hab h.hd (by rw [jadd,ad,bd,zero_add])
  · apply paired h.hbc h.habcd
    simp only [jadd,jadd',ba,ca,bc,cb,bd,cd,diag h.hb,diag h.hc]
    norm_num
  · exact paired h.hcd h.ha (by rw [jadd,ca,da,zero_add])
  · apply paired h.habc h.hb
    rw [jadd,jadd,ab,cb,diag h.hb]
    norm_num
  · apply paired h.hbcd h.hc
    rw [jadd,jadd,bc,dc,diag h.hc]
    norm_num
  · apply paired h.habcd h.hb
    rw [jadd,jadd,jadd,ab,cb,db,diag h.hb]
    norm_num

omit [FiniteDimensional K V] in
/-- Relate either sign convention for an involution to its idempotent. -/
theorem projection_rank {a p : End K V} (hh : Halves a) (hp : p*p = p)
    (eq : a = p+p-1 ∨ a = 1-(p+p)) :
    finrank K V = 2 * finrank K (LinearMap.range p) := by
  have mem (v : V) : v ∈ LinearMap.range p ↔ p v = v := by
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨w,rfl⟩
      exact DFunLike.congr_fun hp w
    · exact fun hv => ⟨v,hv⟩
  have two (v w : V) (h : v + v = w + w) : v = w := by
    rw [← two_smul K v, ← two_smul K w] at h
    have e := congrArg (fun z : V => (2 : K)⁻¹ • z) h
    simpa only [inv_smul_smul₀ (NeZero.ne (2 : K))] using e
  rcases eq with e | e
  · have rng : LinearMap.range p = a.eigenspace 1 := by
      ext v
      rw [mem, mem_eigenspace_iff, e, LinearMap.sub_apply, LinearMap.add_apply,
        Module.End.one_apply, one_smul, sub_eq_iff_eq_add]
      exact ⟨fun hv => by rw [hv], two _ _⟩
    rw [rng]
    exact hh.2
  · have rng : LinearMap.range p = a.eigenspace (-1) := by
      ext v
      rw [mem, mem_eigenspace_iff, e, LinearMap.sub_apply, LinearMap.add_apply,
        Module.End.one_apply, neg_one_smul]
      constructor
      · intro hv
        rw [hv]
        abel
      · intro h
        exact two _ _ (by
          calc
            _ = v - (v - (p v + p v)) := by abel
            _ = _ := by rw [h]; abel)
    rw [rng, ← hh.1]
    exact hh.2

/-- One size parameter works for every interval and either sign. -/
theorem size_obstruction [NeZero (10 : K)] {a b c d : End K V} (h : Intervals a b c d) :
    ∃ k : ℕ, finrank K V = 4 * k ∧
      ∀ w ∈ [a,b,c,d,a+b,b+c,c+d,a+b+c,b+c+d,a+b+c+d],
        finrank K (w.eigenspace 1) = 2*k ∧ finrank K (w.eigenspace (-1)) = 2*k ∧
        ∀ p : End K V, p*p = p → (w = p+p-1 ∨ w = 1-(p+p)) →
          finrank K (LinearMap.range p) = 2*k := by
  obtain ⟨k,hk⟩ := divisible h
  refine ⟨k,hk,?_⟩
  intro w hw
  have half := every_interval h w hw
  obtain ⟨he,ht⟩ := half
  refine ⟨by omega,by omega,?_⟩
  intro p hp hpw
  have := projection_rank (every_interval h w hw) hp hpw
  omega

end Linear

#print axioms adjacent
#print axioms apart
#print axioms orthogonal
#print axioms comm_product
#print axioms reduce_product
#print axioms even_dim
#print axioms even_fixed
#print axioms halves
#print axioms paired
#print axioms divisible
#print axioms every_interval
#print axioms projection_rank
#print axioms size_obstruction

end Rank208.Clifford
