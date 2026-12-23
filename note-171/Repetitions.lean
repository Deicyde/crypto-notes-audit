import Shared.ProofSystems.FregeDepth
namespace RepeatAudit
open ProofSystems ProofSystems.Frege
abbrev A := Formula Nat
def p : A := .var 0
def q : A := .var 1
def dup (X Y : A) : A := .or (.or X X) Y
def rows : List A := [dup p q, dup p (.not q), dup (.not p) q, dup (.not p) (.not q)]
def four : Rule where
  premises := rows
  conclusion := .const false
  sound := by
    intro x h
    have a := h _ (show dup p q ∈ rows from by decide)
    have b := h _ (show dup p (.not q) ∈ rows from by decide)
    have c := h _ (show dup (.not p) q ∈ rows from by decide)
    have e := h _ (show dup (.not p) (.not q) ∈ rows from by decide)
    cases hx : x 0 <;> cases hy : x 1 <;>
      simp [dup, p, q, Formula.eval, hx, hy] at a b c e

def drop : Rule where
  premises := [dup p q, dup (.not p) q]
  conclusion := q
  sound := by
    intro x h
    have a := h _ (show dup p q ∈ [dup p q, dup (.not p) q] from by decide)
    have b := h _ (show dup (.not p) q ∈ [dup p q, dup (.not p) q] from by decide)
    cases hx : x 0 <;> cases hy : x 1 <;>
      simp [dup, p, q, Formula.eval, hx, hy] at a b ⊢

def clash : Rule where
  premises := [p, .not p]
  conclusion := .const false
  sound := by
    intro x h
    have a := h _ (show p ∈ [p, .not p] from by decide)
    have b := h _ (show .not p ∈ [p, .not p] from by decide)
    cases hx : x 0 <;> simp [p, Formula.eval, hx] at a b

def system : System := [four, drop, clash]
def lines : List A := .const false :: rows

def AllSigns (Φ : CNF Nat) : Prop :=
  ∀ i j : Bool, [(0,i), (1,j)] ∈ Φ ∨ [(1,j), (0,i)] ∈ Φ

theorem admitted {Φ : CNF Nat} (h : AllSigns Φ) (i j : Bool) :
    ∃ C ∈ Φ, (dup (.literal (0,i)) (.literal (1,j))).IsClause C := by
  rcases h i j with f | f
  · refine ⟨_, f, Or.inr ?_⟩
    intro B
    simp [dup, Formula.disjuncts]
    <;> cases i <;> cases j <;> simp [Formula.literal, Formula.disjuncts]
  · refine ⟨_, f, Or.inr ?_⟩
    intro B
    cases i <;> cases j <;> simp [dup, Formula.disjuncts, Formula.literal, or_comm]

theorem refutation {Φ : CNF Nat} (h : AllSigns Φ) : system.Refutation Φ lines := by
  let H := fun A : Formula Nat => ∃ C ∈ Φ, A.IsClause C
  have base : Derivation (system.Infers H) [] := .nil
  have add (i j : Bool) {l : List A} (d : Derivation (system.Infers H) l) :
      Derivation (system.Infers H) (dup (.literal (0,i)) (.literal (1,j)) :: l) :=
    .cons d (.hypothesis (admitted h i j)) (by simp)
  have premises : Derivation (system.Infers H) rows :=
    add true true (add true false (add false true (add false false base)))
  refine ⟨?_, by simp [lines]⟩
  exact .cons premises (.rule (r := four) Formula.var (by simp [system])) (by
    change rows ⊆ rows
    exact fun _ e => e)

theorem size_and_depth : proofSize lines = 27 ∧ lines.map Formula.alternations = [0,1,1,1,1] := by
  decide

-- This condition is necessary for a disjunction of two or more literals
-- on distinct variables, regardless of literal order and parentheses.
def StrictShape (F : A) : Prop :=
  (∃ X Y, F = .or X Y) ∧ ∀ X Y, F ≠ dup X Y

theorem no_shaped_refutation (H : A → Prop) (ok : ∀ F, H F → StrictShape F)
    (l : List A) (d : Derivation (system.Infers H) l) : (.const false : A) ∉ l := by
  have all : ∀ F ∈ l, StrictShape F := by
    induction d with
    | nil => simp
    | @cons earlier premises line de infers subset ih =>
      have prev : ∀ F ∈ premises, StrictShape F := fun F mem => ih F (subset mem)
      have fresh : StrictShape line := by
        cases infers with
        | hypothesis h => exact ok _ h
        | @rule r σ mem =>
          simp only [system, List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl
          · exact False.elim ((prev _ List.mem_cons_self).2 (σ 0) (σ 1) rfl)
          · exact False.elim ((prev _ List.mem_cons_self).2 (σ 0) (σ 1) rfl)
          · obtain ⟨X,Y,eq⟩ := (prev _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
            cases eq
      intro F hm
      rcases List.mem_cons.mp hm with rfl | old
      · exact fresh
      · exact ih F old
  intro found
  obtain ⟨X,Y,eq⟩ := (all _ found).1
  cases eq

theorem has_disjunct (X : A) : ∃ Y, Y ∈ X.disjuncts := by
  induction X with
  | or X Y left _ =>
    obtain ⟨Z, hZ⟩ := left
    exact ⟨Z, List.mem_append.mpr (.inl hZ)⟩
  | _ => exact ⟨_, List.mem_cons_self⟩

theorem no_strict_refutation (H : A → Prop)
    (ok : ∀ F, H F → 2 ≤ F.disjuncts.length ∧ F.disjuncts.Nodup)
    (l : List A) (d : Derivation (system.Infers H) l) : (.const false : A) ∉ l := by
  refine no_shaped_refutation H ?_ l d
  intro F allowed
  obtain ⟨length, distinct⟩ := ok F allowed
  constructor
  · cases F <;> simp [Formula.disjuncts] at length
    exact ⟨_, _, rfl⟩
  · intro X Y eq
    subst F
    obtain ⟨Z, hZ⟩ := has_disjunct X
    have both : (X.disjuncts ++ X.disjuncts).Nodup :=
      (List.nodup_append.mp (show ((X.disjuncts ++ X.disjuncts) ++ Y.disjuncts).Nodup
        from distinct)).1
    exact (List.nodup_append.mp both).2.2 Z hZ Z hZ rfl

#print axioms refutation
#print axioms size_and_depth
#print axioms no_strict_refutation
end RepeatAudit
