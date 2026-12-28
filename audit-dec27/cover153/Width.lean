import Pinned
open ProofSystems ProofSystems.Resolution
namespace Cover153
variable {V : Type} {F : CNF V} {w : Nat} {A B C : Clause V}

def Narrow (F : CNF V) (w : Nat) (C : Clause V) :=
  ∃ lines, Derivation (Infers F) lines ∧ C ∈ lines ∧ CNF.WidthAtMost lines w

theorem join {p q : CNF V} (hp : Derivation (Infers F) p)
    (hq : Derivation (Infers F) q) : Derivation (Infers F) (p ++ q) := by
  induction hp with
  | nil => exact hq
  | cons _ hi sub ih =>
    exact .cons ih hi fun _ h => List.mem_append.mpr (.inl (sub h))

theorem premise (a : A ∈ F) (sub : A ⊆ B) (b : B.length ≤ w) : Narrow F w B :=
  ⟨[B], .cons .nil (.clause a sub) (by simp), by simp, by simpa [CNF.WidthAtMost]⟩

theorem pivot (u : V) (p : Narrow F w A) (q : Narrow F w B)
    (a : A ⊆ (u,true) :: C) (b : B ⊆ (u,false) :: C) (c : C.length ≤ w) :
    Narrow F w C := by
  obtain ⟨P, hp, ha, wa⟩ := p
  obtain ⟨Q, hq, hb, wb⟩ := q
  refine ⟨C :: (P ++ Q), .cons (join hp hq) (.resolve u a b) (by simp [ha,hb]), .head _, ?_⟩
  intro D member
  rcases List.mem_cons.mp member with rfl|m
  · exact c
  rcases List.mem_append.mp m with m|m
  · exact wa D m
  · exact wb D m

def wrong (P : List V) (x : V → Bool) : Clause V := P.map fun u => (u, !x u)

section
variable [DecidableEq V]

theorem extend {P : List V} {u : V} (hu : u ∉ P) (x : V → Bool) (b : Bool) :
    wrong (u::P) (fun i => if i = u then !b else x i) = (u,b) :: wrong P x := by
  simp [wrong]
  congr 1
  intro i hi e
  exact False.elim (hu (e ▸ hi))

/-- Resolve backwards over any order of the queried names. -/
theorem collapse (R P : List V) (nd : R.Nodup) (disj : ∀ u ∈ R, u ∉ P)
    (bound : P.length + R.length ≤ w)
    (leaf : ∀ S : List V, S.length = P.length + R.length →
      (∀ i, i ∈ S ↔ i ∈ R ∨ i ∈ P) → ∀ x, Narrow F w (wrong S x)) :
    ∀ x, Narrow F w (wrong P x) := by
  induction R generalizing P with
  | nil => exact leaf P (by simp) (by simp)
  | cons u R ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have child := ih (u::P) tail (by
      intro i hi mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact fresh hi
      · exact disj i (.tail _ hi) m) (by simp only [List.length_cons] at *; omega)
      (by
        intro S len hs
        apply leaf S (by simp only [List.length_cons] at *; omega)
        intro i
        rw [hs, List.mem_cons, List.mem_cons]
        grind)
    intro x
    have branch (b : Bool) : Narrow F w ((u,b) :: wrong P x) := by
      rw [← extend (disj u (.head _)) x b]
      exact child _
    exact pivot u (branch true) (branch false) (List.Subset.refl _) (List.Subset.refl _)
      (by simp [wrong]; omega)

def Refutes (F : CNF V) (w : Nat) := ∃ lines, Refutation F lines ∧ lines.WidthAtMost w

theorem finish (R : List V) (nd : R.Nodup) (bound : R.length ≤ w)
    (leaf : ∀ S : List V, S.length = R.length → (∀ i, i ∈ S ↔ i ∈ R) →
      ∀ x, Narrow F w (wrong S x)) : Refutes F w := by
  obtain ⟨L,d,e,b⟩ := collapse (F := F) R [] nd (by simp) (w := w) (by simpa using bound)
    (by simpa using leaf) (fun _ => false)
  exact ⟨L,⟨d,e⟩,b⟩

end

theorem literal {x : V → Bool} (h : ¬A.Holds x) {l : Literal V} (hl : l ∈ A)
    {P : List V} (mem : l.1 ∈ P) : l ∈ wrong P x := by
  refine List.mem_map.mpr ⟨l.1,mem,?_⟩
  have ne : x l.1 ≠ l.2 := fun e => h ⟨l,hl,e⟩
  exact Prod.ext rfl (by simp only; cases e : x l.1 <;> cases f : l.2 <;> simp_all)

variable {v : Nat} {G : CNF (Fin v)}

theorem endpoint (h : ¬G.Satisfiable) : Refutes G v := by
  apply finish (List.finRange v) (List.nodup_finRange _) (by simp)
  intro S len mem x
  have bad : ∃ A ∈ G, ¬A.Holds x := by
    apply Classical.byContradiction
    intro hn
    exact h ⟨x,fun A ha => Classical.byContradiction fun hf => hn ⟨A,ha,hf⟩⟩
  obtain ⟨A,ha,hf⟩ := bad
  exact premise ha (fun l hl => literal hf hl ((mem _).mpr (List.mem_finRange _)))
    (by simp [wrong, len])

#print axioms join
#print axioms premise
#print axioms pivot
#print axioms extend
#print axioms collapse
#print axioms finish
#print axioms literal
#print axioms endpoint
end Cover153
