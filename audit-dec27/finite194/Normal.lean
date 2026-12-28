import Join

/- The copy of G used here comes from the unchanged presentation in Representation. -/
namespace WallAudit.Normal
open RelationGap Lower
variable {H : Type*} [Group H] {a b u v t : H}

theorem image (f : G →* H) :
    Relations (f F.a) (f F.b) (f F.u) (f F.v) (f F.t) := by
  have h := Join.relators
  constructor
  · simpa only [map_mul] using congrArg f h.first
  · simpa only [map_mul] using congrArg f h.second
  · simpa only [map_mul, map_inv] using congrArg f h.join
  · simpa only [map_mul, map_pow, map_inv] using congrArg f h.stable
  · simpa only [map_pow, map_one] using congrArg f h.invol

theorem conjugate (h : Relations a b u v t) : (u*v)^3 = 1 ↔ a = 1 := by
  rw [← h.stable, mul_inv_eq_one, mul_eq_left]

theorem membership (h : Relations a b u v t) :
    u ∈ Subgroup.normalClosure {(u*v)^3} ∧ v ∈ Subgroup.normalClosure {(u*v)^3} := by
  let L := Subgroup.normalClosure {(u*v)^3}
  let q := QuotientGroup.mk' L
  have z : q ((u*v)^3) = 1 :=
    (QuotientGroup.eq_one_iff (N := L) _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have qa : q a = 1 := by
    have e := (congrArg q h.stable).trans z
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, mul_eq_left] at e
    exact e
  have qb : q b = 1 := by
    have e := congrArg q h.first
    simp only [map_mul, qa, one_mul, mul_one] at e
    exact mul_eq_left.mp e.symm
  have qu : q u = 1 := by
    exact (congrArg q h.join).trans (by rw [map_mul, map_inv, qa, qb, inv_one, one_mul])
  have qv : q v = 1 := by
    have e := congrArg q h.second
    simp only [map_mul, qu, one_mul, mul_one] at e
    exact mul_eq_left.mp e.symm
  exact ⟨(QuotientGroup.eq_one_iff (N := L) _).mp qu, (QuotientGroup.eq_one_iff (N := L) _).mp qv⟩

#print axioms image
#print axioms conjugate
#print axioms membership
end WallAudit.Normal
