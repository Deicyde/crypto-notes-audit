import Shared.ProofSystems.Frege.Shoenfield
import Shared.ProofSystems.FregeDepth
import Std

/-! List supports are used as sets, so repeated symbols are harmless. -/

namespace Bare171
open ProofSystems ProofSystems.Frege Formula

abbrev Form := Formula Nat
abbrev supp (C : Clause Nat) := C.map Prod.fst

/-- At least three distinct variables per row. A distinct row cannot
be covered by the variables of another row plus one variable. -/
structure Separated (Φ : CNF Nat) : Prop where
  wide : ∀ C ∈ Φ, ∀ a b : Nat, ¬ supp C ⊆ [a,b]
  gap : ∀ C ∈ Φ, ∀ D ∈ Φ, ∀ v, supp C ⊆ v :: supp D → C = D

/-- Adding one variable to a local set covers at most one distinct row. -/
def Local (Φ : CNF Nat) (s : List Nat) : Prop :=
  ∀ v, ∀ C ∈ Φ, ∀ D ∈ Φ, supp C ⊆ v :: s → supp D ⊆ v :: s → C = D

def Fits (Φ : CNF Nat) (s : List Nat) (x : Nat → Bool) : Prop :=
  ∀ C ∈ Φ, supp C ⊆ s → C.Holds x

variable {Φ : CNF Nat} {s t : List Nat} {x : Nat → Bool}

theorem Local.down (h : Local Φ t) (sub : s ⊆ t) : Local Φ s :=
  fun v C hC D hD c d => h v C hC D hD
    (c.trans (List.cons_subset_cons _ sub)) (d.trans (List.cons_subset_cons _ sub))

theorem Fits.down (h : Fits Φ t x) (sub : s ⊆ t) : Fits Φ s x :=
  fun C hC k => h C hC (k.trans sub)

theorem Separated.small (h : Separated Φ) (a b : Nat) : Fits Φ [a,b] x :=
  fun C hC sub => False.elim (h.wide C hC a b sub)

theorem Separated.row (h : Separated Φ) {E : Clause Nat} (he : E ∈ Φ) : Local Φ (supp E) :=
  fun v C hc D hd c d => (h.gap C hc E he v c).trans (h.gap D hd E he v d).symm

theorem Separated.pair (h : Separated Φ) (a b : Nat) : Local Φ [a,b] := by
  intro v C hc D hd c d
  have left : a ∈ supp D := by
    apply Classical.byContradiction
    intro no
    apply h.wide D hd v b
    intro i hi
    have m := d hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
    grind
  have right : b ∈ supp D := by
    apply Classical.byContradiction
    intro no
    apply h.wide D hd v a
    intro i hi
    have m := d hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
    grind
  apply h.gap C hc D hd v
  refine c.trans (List.cons_subset_cons _ ?_)
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl <;> assumption

/-- The assignment need not already satisfy a row exposed by v.
Set v to satisfy that row without changing the old support. -/
theorem Local.extend (loc : Local Φ s) (ok : Fits Φ s x) (v : Nat) :
    ∃ y, Fits Φ (v :: s) y ∧ ∀ i ∈ s, x i = y i := by
  by_cases already : Fits Φ (v :: s) x
  · exact ⟨x,already,fun _ _ => rfl⟩
  have bad : ∃ C ∈ Φ, supp C ⊆ v :: s ∧ ¬C.Holds x := by
    apply Classical.byContradiction
    exact fun no => already fun C hc sub => Classical.byContradiction fun fail =>
      no ⟨C,hc,sub,fail⟩
  obtain ⟨C,hc,sub,fail⟩ := bad
  have missing : v ∉ s := by
    intro m
    apply fail (ok C hc ?_)
    intro i hi
    rcases List.mem_cons.mp (sub hi) with rfl | other
    · exact m
    · exact other
  have mem : v ∈ supp C := by
    apply Classical.byContradiction
    intro no
    apply fail (ok C hc ?_)
    intro i hi
    exact (List.mem_cons.mp (sub hi)).resolve_left (fun e => no (e ▸ hi))
  obtain ⟨⟨i,b⟩,m,e⟩ := List.mem_map.mp mem
  change i = v at e
  subst i
  refine ⟨fun j => if j = v then b else x j,?_,?_⟩
  · intro D hd inc
    rw [loc v D hd C hc inc sub]
    exact ⟨_,m,by simp⟩
  · intro i hi
    simp [show i ≠ v from fun e => missing (e ▸ hi)]

theorem clause_vars (A : Form) (v : Nat) :
    v ∈ A.vars ↔ ∃ B ∈ A.disjuncts, v ∈ B.vars := by
  induction A with
  | or A B ha hb =>
    simp only [vars,disjuncts,List.mem_append,ha,hb]
    grind
  | _ => simp only [disjuncts,List.mem_singleton,exists_eq_left]

theorem copy_support {A : Form} {C : Clause Nat} (h : A.IsClause C) (v : Nat) :
    v ∈ A.vars ↔ v ∈ supp C := by
  rcases h with ⟨rfl,rfl⟩ | h
  · simp [vars,supp]
  rw [clause_vars]
  constructor
  · rintro ⟨B,m,k⟩
    obtain ⟨⟨i,b⟩,mem,rfl⟩ := List.mem_map.mp ((h _).mp m)
    have eq : v = i := by cases b <;> simpa [literal,vars] using k
    exact List.mem_map.mpr ⟨_,mem,eq.symm⟩
  · intro m
    obtain ⟨⟨i,b⟩,mem,e⟩ := List.mem_map.mp m
    refine ⟨_,(h _).mpr (List.mem_map_of_mem mem),?_⟩
    change i = v at e
    subst i
    cases b <;> simp [literal,vars]

#print axioms Separated.row
#print axioms Separated.pair
#print axioms Local.extend
#print axioms copy_support
end Bare171
