import Maps
import DepthHierarchy.Definitions.OtherSystems

/-! Frege refutations in Note 173. Variables outside the displayed input
are allowed. Occurrences count even when two variables acquire the same name. -/
namespace Trim173.FregeCheck
open ProofSystems ProofSystems.Frege DepthHierarchy
variable {A B : ThreeCNF} {α : A.Var → ℕ} {β : B.Var → ℕ}
  {Φ Ψ : CNF ℕ} {F : Frege.System} {d : ℕ}

def onLit (r : ℕ → ℕ) (l : Literal ℕ) : Literal ℕ := (r l.1,l.2)

def Sends (r : ℕ → ℕ) (Φ Ψ : CNF ℕ) : Prop := ∀ C ∈ Φ, C.map (onLit r) ∈ Ψ

/-- Extend a possibly noninjective map on the source variables to all
natural-number variables, including any auxiliary variables in a proof. -/
theorem extends_names (f : Hom A B) (a : A.Renamed α Φ) (b : B.Renamed β Ψ) :
    ∃ r : ℕ → ℕ, (∀ x, r (α x) = β (f.var x)) ∧ Sends r Φ Ψ := by
  classical
  let r := fun n => if h : ∃ x, α x = n then β (f.var h.choose) else n
  have e (x : A.Var) : r (α x) = β (f.var x) := by
    have h : ∃ y, α y = α x := ⟨x,rfl⟩
    dsimp only [r]
    rw [dite_eq_left h, a.injective h.choose_spec]
  refine ⟨r,e,?_⟩
  intro C hC
  obtain ⟨c,rfl⟩ := (a.mem_iff C).mp hC
  refine (b.mem_iff _).mpr ⟨f.clause c,?_⟩
  simp [ThreeCNF.clause, f.lit, onLit, e]

abbrev rn (r : ℕ → ℕ) : Formula ℕ → Formula ℕ :=
  Formula.subst (fun x => .var (r x))

variable (r : ℕ → ℕ)

theorem composition (s : ℕ → Formula ℕ) (p : Formula ℕ) :
    rn r (p.subst s) = p.subst (fun i => rn r (s i)) := by
  induction p <;> simp_all [rn,Formula.subst]

theorem disjuncts (p : Formula ℕ) :
    (rn r p).disjuncts = p.disjuncts.map (rn r) := by
  induction p <;> simp_all [rn, Formula.subst, Formula.disjuncts]

theorem literals (l : Literal ℕ) :
    Formula.literal (onLit r l) = rn r (Formula.literal l) := by
  rcases l with ⟨x,b⟩
  cases b <;> rfl

theorem clause {p : Formula ℕ} {C : ProofSystems.Clause ℕ} (h : p.IsClause C) :
    (rn r p).IsClause (C.map (onLit r)) := by
  rcases h with ⟨rfl,rfl⟩ | h
  · exact .inl ⟨rfl,rfl⟩
  right
  intro q
  have eq : (C.map (onLit r)).map Formula.literal = (C.map Formula.literal).map (rn r) := by
    rw [List.map_map,List.map_map]
    exact congrArg (fun f => C.map f) (funext (literals r))
  rw [disjuncts,eq,List.mem_map,List.mem_map]
  exact exists_congr fun x => and_congr (h x) Iff.rfl

/-- Every schematic inference survives, with the same rule and the renamed substitution. -/
theorem infer (sends : Sends r Φ Ψ) {premises : List (Formula ℕ)} {p : Formula ℕ}
    (h : F.Infers (fun q => ∃ C ∈ Φ, q.IsClause C) premises p) :
    F.Infers (fun q => ∃ C ∈ Ψ, q.IsClause C) (premises.map (rn r)) (rn r p) := by
  cases h with
  | hypothesis h =>
    obtain ⟨C,m,hc⟩ := h
    exact .hypothesis ⟨_,sends C m,clause r hc⟩
  | @rule rule s mem =>
    rw [List.map_map,composition]
    have eq : rn r ∘ Formula.subst s = Formula.subst (fun i => rn r (s i)) :=
      funext (composition r s)
    rw [eq]
    exact .rule _ mem

theorem derived (sends : Sends r Φ Ψ) {lines : List (Formula ℕ)}
    (h : Derivation (F.Infers fun p => ∃ C ∈ Φ, p.IsClause C) lines) :
    Derivation (F.Infers fun p => ∃ C ∈ Ψ, p.IsClause C) (lines.map (rn r)) := by
  induction h with
  | nil => exact .nil
  | cons _ step sub ih =>
    refine .cons ih (infer r sends step) ?_
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨q,sub hq,rfl⟩

theorem refute (sends : Sends r Φ Ψ) {lines : List (Formula ℕ)}
    (h : F.Refutation Φ lines) : F.Refutation Ψ (lines.map (rn r)) :=
  ⟨derived r sends h.1,List.mem_map.mpr ⟨_,h.2,rfl⟩⟩

theorem basis_iff (basis : List Connective) (p : Formula ℕ) :
    (rn r p).Over basis ↔ p.Over basis := by
  induction p <;> simp_all [rn,Formula.subst,Formula.Over]

theorem size (p : Formula ℕ) : (rn r p).size = p.size := by
  induction p <;> simp_all [rn,Formula.subst,Formula.size]

theorem depth (p : Formula ℕ) : (rn r p).depth = p.depth := by
  have a (q : Formula ℕ) : (rn r q).isAnd = q.isAnd := by cases q <;> rfl
  have o (q : Formula ℕ) : (rn r q).isOr = q.isOr := by cases q <;> rfl
  unfold rn at *
  induction p <;> simp_all only [Formula.subst,Formula.depth]

theorem bounded (sends : Sends r Φ Ψ) {lines : List (Formula ℕ)}
    (h : FregeRefutation F d Φ lines) : FregeRefutation F d Ψ (lines.map (rn r)) := by
  refine ⟨refute r sends h.refutation,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (basis_iff r _ q).mpr (h.basis q hq)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [depth]
    exact h.depth q hq

/-- Both lists are in the original order, including repeated lines. -/
theorem line_data (lines : List (Formula ℕ)) :
    (lines.map (rn r)).map Formula.size = lines.map Formula.size ∧
    (lines.map (rn r)).map Formula.depth = lines.map Formula.depth ∧
    Frege.proofSize (lines.map (rn r)) = Frege.proofSize lines := by
  simp [Frege.proofSize,List.map_map,Function.comp_def,size,depth]

theorem transport (f : Hom A B) (a : A.Renamed α Φ) (b : B.Renamed β Ψ)
    {lines : List (Formula ℕ)} (h : FregeRefutation F d Φ lines) :
    ∃ other, FregeRefutation F d Ψ other ∧
      other.map Formula.size = lines.map Formula.size ∧
      other.map Formula.depth = lines.map Formula.depth ∧
      Frege.proofSize other = Frege.proofSize lines := by
  obtain ⟨g,_,hg⟩ := extends_names f a b
  exact ⟨_,bounded g hg h,line_data g lines⟩

/-- The exact size spectrum at each depth bound, for any Frege system. -/
theorem spectrum (h : Both A B) (a : A.Renamed α Φ) (b : B.Renamed β Ψ) (n : ℕ) :
    (∃ lines, FregeRefutation F d Φ lines ∧ Frege.proofSize lines = n) ↔
    (∃ lines, FregeRefutation F d Ψ lines ∧ Frege.proofSize lines = n) := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := h
  constructor
  · rintro ⟨lines,hl,rfl⟩
    obtain ⟨other,ho,_,_,hs⟩ := transport f a b hl
    exact ⟨other,ho,hs⟩
  · rintro ⟨lines,hl,rfl⟩
    obtain ⟨other,ho,_,_,hs⟩ := transport g b a hl
    exact ⟨other,ho,hs⟩

/-- Transport the two proof clauses of Theorem 16.1 together.
The input-size comparison is a separate hypothesis. -/
theorem separation (h : Both A B) (a : A.Renamed α Φ) (b : B.Renamed β Ψ)
    (F : Frege.System) (d c n k : ℕ) (hk : 1 ≤ k) (input : Φ.size ≤ Ψ.size ^ k)
    (easy : ∃ lines, FregeRefutation F (d+c) Φ lines ∧ Frege.proofSize lines ≤ Φ.size ^ c)
    (hard : ∀ lines, FregeRefutation F d Φ lines → 2^n ≤ Frege.proofSize lines) :
    (∃ lines, FregeRefutation F (d+k*c) Ψ lines ∧ Frege.proofSize lines ≤ Ψ.size ^ (k*c)) ∧
    (∀ lines, FregeRefutation F d Ψ lines → 2^n ≤ Frege.proofSize lines) := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := h
  constructor
  · obtain ⟨lines,ref,le⟩ := easy
    obtain ⟨other,ho,_,_,hs⟩ := transport f a b ref
    refine ⟨other,⟨ho.refutation,ho.basis,?_⟩,?_⟩
    · intro p hp
      exact (ho.depth p hp).trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left c hk) d)
    · rw [hs,Nat.pow_mul]
      exact le.trans (Nat.pow_le_pow_left input c)
  · intro lines ref
    obtain ⟨other,ho,_,_,hs⟩ := transport g b a ref
    exact hs ▸ hard other ho

#print axioms extends_names
#print axioms composition
#print axioms disjuncts
#print axioms literals
#print axioms clause
#print axioms infer
#print axioms derived
#print axioms refute
#print axioms basis_iff
#print axioms size
#print axioms depth
#print axioms bounded
#print axioms line_data
#print axioms transport
#print axioms spectrum
#print axioms separation
end Trim173.FregeCheck
