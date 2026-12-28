import Codes

/-! A section on the ordering principle. The decoding argument adapts
the proof in Note 173, Arithmetic/Provable/Decoding.lean (CC0),
retaining the specified variable map when choosing a clause reader. -/
noncomputable section
namespace ArithCheck173
open ProofSystems DepthHierarchy DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable

/-- All pieces, including both unit clauses, are present in the arithmetic split. -/
theorem write_split {V : Type} {m : ℕ} (e : V → ℕ) (name : ℕ) (aux : Fin (m+1) → V)
    (lit : Fin m → ProofSystems.Literal V) (f : ℕ → ℕ)
    (ha : ∀ i, e (aux i) = pair i.val name)
    (hl : ∀ i, writeLit e (lit i) = f i.val) (p : Piece m) :
    Split name m f (fun j => writeLit e (split aux lit p j)) := by
  cases p with
  | first =>
    left
    funext j
    fin_cases j <;> exact congrArg (fun v => literal v false) (ha 0)
  | step i =>
    refine .inr (.inl ⟨i.val,i.isLt,?_⟩)
    funext j
    fin_cases j
    · exact congrArg (fun v => literal v true) (ha i.castSucc)
    · exact hl i
    · exact congrArg (fun v => literal v false) (ha i.succ)
  | last =>
    refine .inr (.inr ?_)
    funext j
    fin_cases j <;> exact congrArg (fun v => literal v true) (ha (Fin.last m))

variable {a : ℕ}

def writeOrderVar : OP.Var a → ℕ
  | .precedes x y => precedes x.val y.val
  | .aux b j => pair j.val (tuple [b.val,0])

theorem order_small (v : OP.Var a) : writeOrderVar v ≤ orderings.bound a := by
  apply Built.le (V := (0 : ℕ)) (a := a) (n := 10)
  cases v with
  | precedes x y => exact .cons (.index x.isLt) (.cons (.index y.isLt) .nil)
  | aux b j =>
    have hj : Built (0 : ℕ) a 9 j.val := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with h|h
      · exact .index h
      · rw [h]
        exact .self
    exact .pair hj (.cons (.index b.isLt) (.cons .zero .nil))

theorem order_has (c : OP.Clause a) :
    orderings.Has a (writeRow (OP a) writeOrderVar c) := by
  cases c with
  | irreflexive x =>
    refine ⟨x.val,x.isLt,.inl ?_⟩
    funext j
    fin_cases j <;> rfl
  | transitive x y z =>
    refine ⟨x.val,x.isLt,.inr (.inl ⟨y.val,y.isLt,z.val,z.isLt,?_⟩)⟩
    funext j
    fin_cases j <;> rfl
  | notMinimal b p =>
    refine ⟨b.val,b.isLt,.inr (.inr ?_)⟩
    exact write_split writeOrderVar (tuple [b.val,0]) (OP.Var.aux b)
      (fun i : Fin a => (OP.Var.precedes i b,true)) (fun y => literal (precedes y b.val) true)
      (fun _ => rfl) (fun _ => rfl) p

private theorem orderCases {motive : OP.Clause a → Prop}
    (ir : ∀ i, motive (.irreflexive i))
    (tr : ∀ i j k, motive (.transitive i j k))
    (start : ∀ i, motive (.notMinimal i .first))
    (mid : ∀ i j, motive (.notMinimal i (.step j)))
    (stop : ∀ i, motive (.notMinimal i .last)) :
    ∀ c, motive c
  | .irreflexive i => ir i
  | .transitive i j k => tr i j k
  | .notMinimal i .first => start i
  | .notMinimal i (.step j) => mid i j
  | .notMinimal i .last => stop i

/-- Distinct clause identifiers give distinct ordered triples, including
for a single point and the two padded unit clauses of each split. -/
theorem order_unique (a : ℕ) : Function.Injective (OP a).clause := by
  intro c d
  change OP.Clause a at c d
  induction c using orderCases <;> induction d using orderCases <;>
    simp +contextual [ThreeCNF.clause, OP, OP.lit, split]

theorem order_back [NeZero a] :
    Function.LeftInverse (readOrderingVar a) writeOrderVar := by
  intro v
  cases v <;> simp [readOrderingVar,writeOrderVar,precedes]

theorem order_reads (a : ℕ) [NeZero a] :
    ∀ C, orderings.Has a C → ∃ c : OP.Clause a, ReadsAs (readOrderingVar a) C (OP.lit a c) := by
  have read (x y : Fin a) (b) :
      readLiteral (readOrderingVar a) (literal (precedes x.val y.val) b) = (.precedes x y,b) :=
    read_literal (by simp [readOrderingVar,precedes])
  rintro C ⟨x,hx,h⟩
  lift x to Fin a using hx
  obtain rfl | ⟨y,hy,z,hz,rfl⟩ | h := h
  · exact ⟨.irreflexive x,readsAs_unit (read x x _)⟩
  · lift y to Fin a using hy
    lift z to Fin a using hz
    exact ⟨.transitive x y z,readsAs_triple (read x y _) (read y z _) (read x z _)⟩
  · obtain ⟨piece,h⟩ := h.readsAs (var := readOrderingVar a) (.aux x) _
      (by simp [readOrderingVar]) fun y => read y x true
    exact ⟨.notMinimal x piece,h⟩

theorem ordering_section (a : ℕ) [NeZero a] : Nonempty (SectionOf orderings a (OP a)) := by
  have : Nonempty (OP.Clause a) := ⟨.irreflexive 0⟩
  choose! clause reads using order_reads a
  exact ⟨⟨⟨writeOrderVar,order_small,order_has⟩,⟨readOrderingVar a,clause,reads⟩,
    order_back,order_unique a⟩⟩

#print axioms write_split
#print axioms order_small
#print axioms order_has
#print axioms order_unique
#print axioms order_back
#print axioms order_reads
#print axioms ordering_section
end ArithCheck173
end
