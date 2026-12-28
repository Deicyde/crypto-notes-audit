import Pivot

/-! A local line must follow from just the input rows on its support.
We also check nonlocal disjunctions with an atomic left operand and a
local right operand, including those reached by following right operands. -/
namespace Bare171
open ProofSystems ProofSystems.Frege Formula

def Valid (Φ : CNF Nat) (A : Form) :=
  ∀ x, Fits Φ A.vars x → A.eval x = true

def Guard (Φ : CNF Nat) (A : Form) :=
  ∀ P Q, A = P.or Q → Atom P → Local Φ Q.vars → ¬Local Φ A.vars → Valid Φ A

def Tail (Φ : CNF Nat) : Form → Prop
  | .or _ Q => Guard Φ Q ∧ Tail Φ Q
  | _ => True

structure Cert (Φ : CNF Nat) (A : Form) : Prop where
  inside : Local Φ A.vars → Valid Φ A
  guard : Guard Φ A
  tail : Tail Φ A

variable {Φ : CNF Nat} {A B P Q R : Form}

theorem guard_local (h : Local Φ A.vars) : Guard Φ A :=
  fun _ _ _ _ _ ne => False.elim (ne h)

theorem tail_local (h : Local Φ A.vars) : Tail Φ A := by
  induction A with
  | or P Q _ ih =>
    have q : Local Φ Q.vars := h.down (List.subset_append_right _ _)
    exact ⟨guard_local q,ih q⟩
  | _ => trivial

theorem hypothesis (sep : Separated Φ) {C : Clause Nat} (mem : C ∈ Φ)
    (copied : A.IsClause C) : Cert Φ A := by
  have loc : Local Φ A.vars :=
    (sep.row mem).down fun i hi => (copy_support copied i).mp hi
  exact ⟨fun _ x hx => (copied.eval_iff x).mpr
    (hx C mem fun i hi => (copy_support copied i).mpr hi),guard_local loc,tail_local loc⟩

theorem Cert.front (h : Cert Φ (P.or Q)) (p : Atom P) (q : Local Φ Q.vars) :
    Valid Φ (P.or Q) := by
  by_cases loc : Local Φ (P.or Q).vars
  · exact h.inside loc
  · exact h.guard _ _ rfl p q loc

theorem Cert.expand (P : Form) (h : Cert Φ Q) : Cert Φ (P.or Q) := by
  have ok (q : Local Φ Q.vars) : Valid Φ (P.or Q) := by
    intro x hx
    have sub : Q.vars ⊆ (P.or Q).vars := List.subset_append_right _ _
    exact (Bool.or_eq_true ..).mpr (.inr (h.inside q x (hx.down sub)))
  refine ⟨fun loc => ok (loc.down (List.subset_append_right _ _)),?_,h.guard,h.tail⟩
  intro X Y eq _ y _
  cases eq
  exact ok y

theorem Cert.associate (h : Cert Φ (P.or (Q.or R))) : Cert Φ ((P.or Q).or R) := by
  refine ⟨?_,?_,h.tail.2⟩
  · have same : ((P.or Q).or R).vars = (P.or (Q.or R)).vars := List.append_assoc ..
    intro loc x hx
    rw [same] at loc hx
    have := h.inside loc x hx
    simpa only [eval,Bool.or_assoc] using this
  · intro X Y eq atom
    cases eq
    exact False.elim atom

/-- The right-spine invariant is what justifies the guarded case here. -/
theorem Cert.contract (h : Cert Φ (P.or P)) : Cert Φ P := by
  refine ⟨?_,h.tail.1,h.tail.2⟩
  intro loc x hx
  have sub : (P.or P).vars ⊆ P.vars :=
    List.append_subset.mpr ⟨List.Subset.refl _,List.Subset.refl _⟩
  have := h.inside (loc.down sub) x (hx.down sub)
  simpa only [eval,Bool.or_self] using this

theorem Cert.binary (sep : Separated Φ) (h : Cert Φ (P.or Q)) (p : Atom P) (q : Atom Q) :
    (P.or Q).Tautology := by
  obtain ⟨a,ha⟩ := p.one
  obtain ⟨b,hb⟩ := q.one
  have sub : (P.or Q).vars ⊆ [a,b] := by
    refine List.append_subset.mpr ⟨ha.trans ?_,hb.trans ?_⟩ <;> simp
  exact fun x => h.inside ((sep.pair a b).down sub) x ((sep.small a b).down sub)

/-- Local cut conclusion. The same extended assignment is used on
both premises, even if the pivot completes an input clause. -/
theorem cut_inside (p : Atom P) (h : Cert Φ (P.or Q)) (g : Cert Φ (P.not.or R))
    (loc : Local Φ (Q.or R).vars) : Valid Φ (Q.or R) := by
  intro x hx
  obtain ⟨i,hi⟩ := p.one
  obtain ⟨y,hy,eq⟩ := loc.extend hx i
  have q : Q.vars ⊆ (Q.or R).vars := List.subset_append_left _ _
  have r : R.vars ⊆ (Q.or R).vars := List.subset_append_right _ _
  have sub : P.vars ⊆ i :: (Q.or R).vars := hi.trans (by simp)
  have a := h.front p (loc.down q) y (hy.down
    (List.append_subset.mpr ⟨sub,List.subset_cons_of_subset i q⟩))
  have b := g.front p (loc.down r) y (hy.down
    (List.append_subset.mpr ⟨sub,List.subset_cons_of_subset i r⟩))
  rw [eval_congr eq]
  cases e : P.eval y <;> simp [eval,e] at a b ⊢ <;> simp [*]

theorem cut_guard (sep : Separated Φ) (p : Atom P)
    (h : Cert Φ (P.or Q)) (g : Cert Φ (P.not.or R)) : Guard Φ (Q.or R) := by
  intro X Y eq q r far
  cases eq
  have ne : Q.vars ≠ [] := by
    intro zero
    apply far
    simpa only [vars,zero,List.nil_append] using r
  have sub := atom_subset p q ne (h.binary sep p q)
  intro x hx
  have a := h.binary sep p q x
  have inc : (P.not.or R).vars ⊆ (Q.or R).vars := List.append_subset.mpr
    ⟨sub.trans (List.subset_append_left _ _), List.subset_append_right _ _⟩
  have b := g.front p r x (hx.down inc)
  cases e : P.eval x <;> simp [eval,e] at a b ⊢ <;> simp [*]

theorem Cert.cut (sep : Separated Φ) (a : Low (P.or Q)) (b : Low (P.not.or R))
    (h : Cert Φ (P.or Q)) (g : Cert Φ (P.not.or R)) : Cert Φ (Q.or R) :=
  ⟨cut_inside (cut_atom a b) h g,cut_guard sep (cut_atom a b) h g,g.tail⟩

#print axioms hypothesis
#print axioms Cert.expand
#print axioms Cert.associate
#print axioms Cert.contract
#print axioms cut_inside
#print axioms cut_guard
#print axioms Cert.cut
end Bare171
