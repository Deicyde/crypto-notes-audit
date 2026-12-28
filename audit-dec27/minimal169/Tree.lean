import Std

/- A private pair of flags at every tree node. The flags at the root
   are fixed to false and its vacuous demand clause is omitted. -/
namespace Critical169

structure Clause (X : Type) where
  n : Nat
  lit : Fin n → X → Prop

variable {X : Type}

def Clause.holds (c : Clause X) (x : X) : Prop := ∃ i, c.lit i x

def Clause.separate (c : Clause X) : Prop :=
  (∃ x, ¬ c.holds x) ∧ ∀ i, ∃ x, c.lit i x ∧ ∀ j, j ≠ i → ¬ c.lit j x

inductive Tree (X : Type)
  | leaf (c : Clause X)
  | fork (l r : Tree X)

open Tree

def allAt (x : X) : Tree X → Prop
  | leaf c => c.holds x
  | fork l r => allAt x l ∧ allAt x r

/-- At each internal node the four clauses in order. -/
def link (s t a b c d : Prop) : Prop :=
  (t → b ∨ d) ∧ (b → d → s) ∧ (a → s ∨ d) ∧ (c → s ∨ b)

/-- The first two arguments after x are the tree and its skip flag s.
The last argument is its selection flag t. Child flags are existential. -/
def fits (x : X) : Tree X → Prop → Prop → Prop
  | leaf u, s, t => (s ∨ u.holds x) ∧ ∀ i, t → u.lit i x → s
  | fork l r, s, t => ∃ a b c d : Prop,
      link s t a b c d ∧ fits x l a b ∧ fits x r c d

theorem link_forces {s t a b c d : Prop} (rules : link s t a b c d)
    (hl : b → a) (hr : d → c) (off : ¬s) : ¬t ∧ ¬a ∧ ¬b ∧ ¬c ∧ ¬d := by
  obtain ⟨demand,exclude,left,right⟩ := rules
  have nb (h : b) : False := off (exclude h ((left (hl h)).resolve_left off))
  have nc (h : c) : False := nb ((right h).resolve_left off)
  have nd (h : d) : False := nc (hr h)
  exact ⟨fun h => nd ((demand h).resolve_left nb),
    fun h => nd ((left h).resolve_left off),nb,nc,nd⟩

theorem characterize (x : X) (T : Tree X) (s t : Prop) :
    fits x T s t ↔ s ∨ (¬t ∧ allAt x T) := by
  induction T generalizing s t with
  | leaf u =>
    simp only [fits, allAt]
    constructor
    · rintro ⟨h,gates⟩
      by_cases yes : s
      · exact .inl yes
      have good := h.resolve_left yes
      obtain ⟨i,hi⟩ := good
      exact .inr ⟨fun ht => yes (gates i ht hi), i,hi⟩
    · rintro (h|⟨no,holds⟩)
      · exact ⟨.inl h,fun _ _ _ => h⟩
      · exact ⟨.inr holds,fun _ t' _ => False.elim (no t')⟩
  | fork l r il ir =>
    simp only [fits,allAt,il,ir]
    constructor
    · rintro ⟨a,b,c,d,rules,h,g⟩
      by_cases yes : s
      · exact .inl yes
      have force := link_forces rules
        (fun p => h.resolve_right (fun q => q.1 p))
        (fun p => g.resolve_right (fun q => q.1 p)) yes
      exact .inr ⟨force.1,(h.resolve_left force.2.1).2,(g.resolve_left force.2.2.2.1).2⟩
    · rintro (h|⟨no,hl,hr⟩)
      · exact ⟨True,True,True,True,⟨fun _ => .inl trivial,fun _ _ => h,
          fun _ => .inl h,fun _ => .inl h⟩,.inl trivial,.inl trivial⟩
      · exact ⟨False,False,False,False,⟨fun p => False.elim (no p),fun p => p.elim,
           fun p => p.elim,fun p => p.elim⟩,.inr ⟨id,hl⟩,.inr ⟨id,hr⟩⟩

theorem root (x : X) (T : Tree X) : fits x T False False ↔ allAt x T := by
  simp [characterize]

theorem skip (x : X) (T : Tree X) (t : Prop) : fits x T True t :=
  (characterize x T True t).2 (.inl trivial)

/-- Every proper subtree is satisfiable and each leaf can realize the
all-false literal vector or any specified one-hot vector. -/
def ready : Tree X → Prop
  | leaf c => c.separate
  | fork l r => ((∃ x, allAt x l) ∧ ready l) ∧ ((∃ x, allAt x r) ∧ ready r)

def singles : Tree X → Prop
  | leaf c => c.separate
  | fork l r => singles l ∧ singles r

theorem satisfiable_ready (T : Tree X) (x : X) (s : singles T) (ok : allAt x T) : ready T := by
  induction T with
  | leaf c => exact s
  | fork l r il ir =>
    exact ⟨⟨⟨x,ok.1⟩,il s.1 ok.1⟩,⟨⟨x,ok.2⟩,ir s.2 ok.2⟩⟩

theorem two_sides {l r : Tree X} {x y : X} (ls : singles l) (rs : singles r)
    (hl : allAt x l) (hr : allAt y r) : ready (fork l r) :=
  ⟨⟨⟨x,hl⟩,satisfiable_ready l x ls hl⟩,⟨⟨y,hr⟩,satisfiable_ready r y rs hr⟩⟩

#print axioms link_forces
#print axioms characterize
#print axioms root
#print axioms skip
#print axioms satisfiable_ready
#print axioms two_sides
end Critical169
