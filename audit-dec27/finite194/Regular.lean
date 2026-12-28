import Descent
import Central
import Small
import Upper

/- The conditional order bound uses only the following explicit external
input about small finite simple groups. The table is not a Lean theorem. -/
namespace WallAudit.Regular
open RelationGap
open scoped MatrixGroups

def SmallList : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], (∃ x y : S, ¬ Commute x y) →
    Nat.card S < 5616 →
    (∃ f : S →* Equiv.Perm (Fin 7), Function.Injective f) ∨
    ∃ (K : Type) (_ : Field K) (f : S →* PSL(2,K)), Function.Injective f

variable {H : Type} [Group H]

structure Pattern (u v : H) : Prop where
  u3 : u^3 = 1
  v3 : v^3 = 1
  zne : (u*v)^3 ≠ 1
  zu : Commute ((u*v)^3) u
  zv : Commute ((u*v)^3) v
  z2 : ((u*v)^3)^2 = 1

theorem Pattern.map {K : Type} [Group K] {u v : H} (h : Pattern u v) (f : H →* K)
    (inj : Function.Injective f) : Pattern (f u) (f v) := by
  constructor
  · rw [← map_pow, h.u3, map_one]
  · rw [← map_pow, h.v3, map_one]
  · rw [← map_mul, ← map_pow]
    exact fun e => h.zne (inj (e.trans (map_one f).symm))
  · rw [← map_mul, ← map_pow]
    exact h.zu.map f
  · rw [← map_mul, ← map_pow]
    exact h.zv.map f
  · rw [← map_mul, ← map_pow, ← map_pow, h.z2, map_one]

theorem sheets {I : Type} [Fintype I] (f : G →* Equiv.Perm I) (ha : f F.a ≠ 1) :
    8 ≤ Fintype.card I := by
  have h := Normal.image f
  exact Small.eight h.powers.2.1 h.powers.2.2.1 rfl (mt (Normal.conjugate h).mp ha)
    h.central.1 h.central.2 h.powers.2.2.2

theorem order [Finite H] (list : SmallList) (f : G →* H) (ha : f F.a ≠ 1) :
    5616 ≤ Nat.card H := by
  have h := Normal.image f
  obtain ⟨hu,hv⟩ := Normal.membership h
  obtain ⟨S,g,fin,simple,le,u,v,noncomm,c,d,e,i,j,k,_⟩ :=
    Descent.simple hu hv h.powers.2.1 h.powers.2.2.1 rfl (mt (Normal.conjugate h).mp ha)
      h.central.1 h.central.2 h.powers.2.2.2 h.second
  have pat : Pattern u v := ⟨c,d,e,i,j,k⟩
  by_contra! small
  rcases list S ⟨u,v,noncomm⟩ (lt_of_le_of_lt le small) with ⟨q,inj⟩ | ⟨K,field,q,inj⟩
  · have s := pat.map q inj
    have bound := Small.eight s.u3 s.v3 rfl s.zne s.zu s.zv s.z2
    rw [Fintype.card_fin] at bound
    exact (by decide : ¬ 8 ≤ 7) bound
  · have s := pat.map q inj
    exact s.zne (WallFinite.Central.psl_product_cube _ _ s.u3 s.v3 s.zu.symm s.zv.symm)

/-- Least order of a finite quotient where a remains nonidentity,
conditional only on the explicitly stated small simple group list. -/
theorem least (list : SmallList) :
    IsLeast {n : ℕ | ∃ (S : Type) (_ : Group S), Finite S ∧ Nat.card S = n ∧
      ∃ f : G →* S, Function.Surjective f ∧ f F.a ≠ 1} 5616 := by
  constructor
  · obtain ⟨S,g,fin,b,f,surj,ha⟩ := WallFinite.Upper.upper
    exact ⟨S,g,fin,le_antisymm b (order list f ha),f,surj,ha⟩
  · rintro n ⟨S,g,fin,rfl,f,_,ha⟩
    exact order list f ha

#print axioms Pattern.map
#print axioms sheets
#print axioms order
#print axioms least
end WallAudit.Regular
