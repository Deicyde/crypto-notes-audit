import Std

/-!
Note 215, Theorem 3.1. Each edge has positive integral capacity p
in units of 1/d. Before packing the remaining trees, put down one
copy of every spanning tree. These lemmas concern the exact capacity
and partition tests. Tree packing and the electrical interpretation
are separate steps in the accompanying proof.
-/

namespace Tight215

/-- T is the number of spanning trees. A partition into r+1 parts
has total crossing capacity C and L crossings among the T trees.
The denominator is scaled by k. -/
def Fits (d T k C r L : Nat) : Prop :=
  (k*d - T) * r + L ≤ k*C

theorem remaining {d T k C r L : Nat} (room : T ≤ k*d) (base : d*r ≤ C)
    (connected : T*r ≤ L) :
    Fits d T k C r L ↔ L - T*r ≤ k * (C - d*r) := by
  unfold Fits
  have h₁ := Nat.mul_le_mul_right r room
  have h₂ := Nat.mul_le_mul_left k base
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_assoc] at *
  omega

theorem tight {d T k r L : Nat} (room : T ≤ k*d) (connected : T*r ≤ L) :
    Fits d T k (d*r) r L ↔ L = T*r := by
  rw [remaining room (Nat.le_refl _) connected, Nat.sub_self, Nat.mul_zero]
  omega

theorem slack {d T k C r L : Nat} (room : T ≤ k*d) (extra : d*r < C)
    (connected : T*r ≤ L) (enough : L - T*r ≤ k) :
    Fits d T k C r L := by
  rw [remaining room (Nat.le_of_lt extra) connected]
  exact Nat.le_trans enough (Nat.le_mul_of_pos_right k (by omega))

/-- The entire family uses a single scale k. The count `uses e` is
the number of spanning trees containing edge e. -/
def Reserve {E P : Type} (d T k : Nat) (p uses : E → Nat) (C r L : P → Nat) : Prop :=
  T ≤ k*d ∧ (∀ e, uses e ≤ k*p e) ∧ ∀ i, Fits d T k (C i) (r i) (L i)

/-- For a loopless connected graph on v+1 vertices take B=T*v.
The upper bounds and the crossing lower bound are graph facts.
The equivalence below checks the simultaneous integer inequalities. -/
theorem reserve_iff {E P : Type} {d T B : Nat} {p uses : E → Nat} {C r L : P → Nat}
    (den : 0 < d) (many : T ≤ B)
    (pos : ∀ e, 0 < p e) (edge : ∀ e, uses e ≤ T)
    (base : ∀ i, d*r i ≤ C i) (lower : ∀ i, T*r i ≤ L i)
    (upper : ∀ i, L i ≤ B) :
    (∃ k, Reserve d T k p uses C r L) ↔ (∀ i, C i = d*r i → L i = T*r i) := by
  constructor
  · rintro ⟨k,room,_,fits⟩ i hi
    have h := fits i
    rw [hi] at h
    exact (tight room (lower i)).mp h
  · intro exactOnTight
    have room : T ≤ B*d := Nat.le_trans many (Nat.le_mul_of_pos_right B den)
    refine ⟨B,room,fun e => Nat.le_trans (edge e) (Nat.le_trans many (Nat.le_mul_of_pos_right B (pos e))),?_⟩
    intro i
    rcases Nat.eq_or_lt_of_le (base i) with eq | extra
    · rw [← eq]
      exact (tight room (lower i)).mpr (exactOnTight i eq.symm)
    · exact slack room extra (lower i) (Nat.le_trans (Nat.sub_le _ _) (upper i))

/-- In the family with m parallel ab edges, one ac edge and m−1
bc edges, the partition c | ab has m crossing edges but some trees
use two of them. This fails at every scale large enough to reserve
a copy of each tree. -/
theorem triangle {m k : Nat} (two : 2 ≤ m) (room : m*m+(m-1) ≤ k*m) :
    ¬ Fits m (m*m+(m-1)) k m 1 (m*m+2*(m-1)) := by
  have h := tight (r := 1) (L := m*m+2*(m-1)) room (by simp only [Nat.mul_one]; omega)
  simp only [Nat.mul_one] at h
  rw [h]
  omega

/-- The same obstruction directly in the three-vertex network.
u,v are total conductances from c to a,b. The two groups of shares
have numerators u(s+v) and v(s+u) and common denominator s(u+v)+uv. -/
theorem excess (s u v : Nat) (hu : 0 < u) (hv : 0 < v) :
    s*(u+v)+u*v < u*(s+v)+v*(s+u) := by
  have pos := Nat.mul_pos hu hv
  simp only [Nat.mul_add, Nat.mul_comm s u, Nat.mul_comm s v, Nat.mul_comm v u]
  omega

#print axioms remaining
#print axioms tight
#print axioms slack
#print axioms reserve_iff
#print axioms triangle
#print axioms excess
end Tight215
