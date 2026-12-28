import Extract
open ProofSystems ProofSystems.Frege Superquadratic
namespace Critical169

abbrev Lit := Literal Nat

def complement (a : Lit) : Formula Nat := .literal (a.1, !a.2)
def triple (a b c : Lit) : Formula Nat :=
  .and (complement a) (.and (complement b) (complement c))

theorem lengths (a b c : Lit) :
    (triple a b c).size ≤ 8 ∧ nesting (triple a b c) ≤ 3 ∧
    conjuncts (triple a b c) = [complement a,complement b,complement c] := by
  obtain ⟨_,x⟩ := a
  obtain ⟨_,y⟩ := b
  obtain ⟨_,z⟩ := c
  cases x <;> cases y <;> cases z <;> exact ⟨by simp [triple, complement, Formula.literal, Formula.size], by simp [triple, complement, Formula.literal, nesting], rfl⟩

theorem sat (a b c : Lit) (y : Nat → Bool) :
    (triple a b c).eval y = false ↔ Clause.Holds [a,b,c] y := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y'⟩ := b
  obtain ⟨k,z⟩ := c
  cases x <;> cases y' <;> cases z <;>
    simp [triple,complement,Formula.literal,Formula.eval,Clause.Holds] <;> grind

theorem eval_sub {V : Type} (B : Formula Nat) (σ : Nat → Formula V) (x : V → Bool) :
    (B.subst σ).eval x = B.eval (fun v => (σ v).eval x) := by
  induction B <;> simp_all [Formula.eval,Formula.subst]

theorem support {V : Type} (σ : Nat → Formula V) (a : Lit) :
    ((complement a).subst σ).vars = (σ a.1).vars := by
  obtain ⟨_,q⟩ := a
  cases q <;> rfl

/-- With common meanings, the local certificate required on each row.
It is enough that the three bare variables have support inside C. -/
def Cert {V : Type} (cs : List (Formula V)) (σ : Nat → Formula V) (D : Formula Nat) :=
  ∃ a b c : Lit, D = triple a b c ∧ ∃ C ∈ cs,
    ((σ a.1).vars ⊆ C.vars ∧ (σ b.1).vars ⊆ C.vars ∧ (σ c.1).vars ⊆ C.vars) ∧
    ∀ x, C.eval x = true → Clause.Holds [a,b,c] (fun v => (σ v).eval x)

theorem certified {V : Type} (cs : List (Formula V)) (σ : Nat → Formula V)
    (r : Nat) (small : ∀ i, (σ i).size ≤ r)
    (A : Formula Nat) (each : ∀ D ∈ A.disjuncts, Cert cs σ D) :
    Denies A cs r ∧ Is3DNF A ∧ ∀ t ∈ terms A, t.length = 3 := by
  refine ⟨⟨σ,small,?_⟩,?_,?_⟩
  · intro D hd
    obtain ⟨a,b,c,rfl,C,hc,⟨ha,hb,hd'⟩,good⟩ := each D hd
    refine ⟨(lengths a b c).1,C,hc,?_,fun x hx => ?_⟩
    · simp only [triple,Formula.subst,Formula.vars,support]
      intro v hv
      simp only [List.mem_append] at hv
      exact hv.elim (fun h => ha h) (fun h => h.elim (fun g => hb g) (fun g => hd' g))
    · rw [eval_sub]
      exact (sat a b c _).2 (good x hx)
  · intro t ht
    obtain ⟨D,hd,rfl⟩ := List.mem_map.mp ht
    obtain ⟨a,b,c,rfl,_⟩ := each D hd
    rw [(lengths a b c).2.2]
    constructor
    · simp
    · intro B hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  · intro t ht
    obtain ⟨D,hd,rfl⟩ := List.mem_map.mp ht
    obtain ⟨a,b,c,rfl,_⟩ := each D hd
    rw [(lengths a b c).2.2]
    rfl

theorem disj (A : Formula Nat) (y : Nat → Bool) :
    A.eval y = true ↔ ∃ D ∈ A.disjuncts, D.eval y = true := by
  induction A with
  | or A B il ir => simp [Formula.eval,Formula.disjuncts,il,ir,or_and_right,exists_or]
  | _ => simp [Formula.disjuncts]

theorem tautology (A : Formula Nat) (h : ∀ y : Nat → Bool,
    ∃ a b c : Lit, triple a b c ∈ A.disjuncts ∧ ¬ Clause.Holds [a,b,c] y) :
    A.Tautology := by
  intro y
  obtain ⟨a,b,c,mem,bad⟩ := h y
  refine (disj A y).2 ⟨_,mem,?_⟩
  cases hh : (triple a b c).eval y with
  | true => rfl
  | false => exact (bad ((sat a b c y).1 hh)).elim

#print axioms lengths
#print axioms sat
#print axioms eval_sub
#print axioms support
#print axioms certified
#print axioms disj
#print axioms tautology
end Critical169
