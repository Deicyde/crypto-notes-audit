import Std
/- The nontrivial color equations after renaming anchor colors to 1,...,D.
   The acceptance color 0 is separate. Reset, identity, private cycle and
   anchor countdown entries can always be filled as in the report. -/
namespace OneGap
structure Sys where
  D : Nat
  S : Nat
  two : 2 ≤ D
  le : D ≤ S
  f : Nat → Nat
  u : Nat → Nat
  v : Nat → Nat
  arg : ∀ i, i < S → u i < S
  rhs : ∀ i, i < S → v i < S

def Solves (A : Sys) : Prop :=
  ∃ (z : Nat → Nat) (F : Nat → Nat → Nat),
  (∀ i < A.S, 1 ≤ z i ∧ z i ≤ A.D) ∧
  (∀ i < A.D, z i = i+1) ∧
  ∀ i < A.S, F (A.f i) (z (A.u i)) = z (A.v i)

structure Colors (A : Sys) (budget dest : Nat) where
  t : Nat → Nat
  g : Nat → Nat
  z : Nat → Nat
  e : Nat → Nat
  a : Nat → Nat
  c : Nat → Nat
  B : Nat → Nat → Nat
  F : Nat → Nat → Nat
  banks : ∀ i < A.D, (1 ≤ t i ∧ t i ≤ budget) ∧ (1 ≤ g i ∧ g i ≤ budget)
  rest : ∀ i < A.S, (1 ≤ z i ∧ z i ≤ budget) ∧ (1 ≤ e i ∧ e i ≤ budget)
  idA : ∀ j, 1 ≤ j → j ≤ A.D → a j = j
  seed : a (t 0) = 1 ∧ a (g 0) = dest
  advance : ∀ i < A.D, c (t i) = t ((i+1)%A.D) ∧ c (g i) = g ((i+1)%A.D)
  tie : ∀ i < A.D, B i (t i) = i+1 ∧ B i (g i) = z i
  row : ∀ i < A.S, a (e i) = z (A.u i) ∧ F (A.f i) (e i) = z (A.v i)

theorem exact_budget (A : Sys) : Nonempty (Colors A A.D 1) ↔ Solves A := by
  have two := A.two
  constructor
  · rintro ⟨p⟩
    have coincide (i : Nat) (hi : i < A.D) : p.t i = p.g i := by
      induction i with
      | zero =>
        obtain ⟨⟨t1,tD⟩,⟨g1,gD⟩⟩ := p.banks 0 hi
        exact (p.idA _ t1 tD).symm.trans (p.seed.1.trans (p.seed.2.symm.trans (p.idA _ g1 gD)))
      | succ i ih =>
        have lt : i < A.D := by omega
        obtain ⟨h,k⟩ := p.advance i lt
        rw [Nat.mod_eq_of_lt hi, ih lt] at h
        rw [Nat.mod_eq_of_lt hi] at k
        exact h.symm.trans k
    refine ⟨p.z,p.F,fun i h => (p.rest i h).1,?_,?_⟩
    · intro i h
      obtain ⟨a,b⟩ := p.tie i h
      rw [coincide i h] at a
      exact b.symm.trans a
    · intro i h
      obtain ⟨a,b⟩ := p.row i h
      obtain ⟨lo,hi⟩ := (p.rest i h).2
      rw [p.idA _ lo hi] at a
      exact (a ▸ b : p.F (A.f i) (p.z (A.u i)) = p.z (A.v i))
  · rintro ⟨z,F,bounds,fixed,eq⟩
    exact ⟨⟨fun _ => 1,fun _ => 1,z,fun i => z (A.u i),id,id,fun i _ => i+1,F,
      fun _ _ => by omega,
      fun i h => ⟨bounds i h,bounds _ (A.arg i h)⟩,fun _ _ _ => rfl,⟨rfl,rfl⟩,
      fun _ _ => ⟨rfl,rfl⟩,fun i h => ⟨rfl,(fixed i h).symm⟩,fun i h => ⟨rfl,eq i h⟩⟩⟩

theorem spare_or_edit (A : Sys) :
    Nonempty (Colors A (A.D+1) 1) ∧ Nonempty (Colors A A.D 2) := by
  have two := A.two
  constructor
  · exact ⟨⟨fun _ => 1,fun _ => A.D+1,fun _ => 1,fun _ => 1,
      fun j => if j = A.D+1 then 1 else j,id,fun i j => if j = 1 then i+1 else 1,fun _ _ => 1,
      fun _ _ => by omega,fun _ _ => by omega,
      fun j _ h => ite_eq_right (by omega),by simp,
      fun _ _ => ⟨rfl,rfl⟩,fun i h => by simp; omega,fun _ _ => by simp⟩⟩
  · exact ⟨⟨fun _ => 1,fun _ => 2,fun _ => 1,fun _ => 1,id,id,
      fun i j => if j = 1 then i+1 else 1,fun _ _ => 1,
      fun _ _ => by omega,fun _ _ => by omega,
      fun _ _ _ => rfl,⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩⟩⟩
end OneGap
#print axioms OneGap.exact_budget
#print axioms OneGap.spare_or_edit
