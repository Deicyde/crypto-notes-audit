import Pinned
open ProofSystems ProofSystems.Resolution DenseCNF

namespace Sharp174
variable {V : Type} {F : CNF V} {A B C : Clause V} {i j h a b t : Nat}

/-- An exact leaf budget. The complete list starts with its conclusion. -/
def Root (F : CNF V) (C : Clause V) (n : Nat) :=
  ∃ rest, TreeLike F (C :: rest) ∧ (C :: rest).length + 1 = 2*n

theorem append {P Q : CNF V} (p : Derivation (Infers F) P)
    (q : Derivation (Infers F) Q) : Derivation (Infers F) (P ++ Q) := by
  induction p with
  | nil => exact q
  | cons _ r hs ih =>
    exact .cons ih r fun _ h => List.mem_append.mpr (.inl (hs h))

theorem tree_derives {L : CNF V} (p : TreeLike F L) :
    Derivation (Infers F) L := by
  induction p with
  | leaf rule => exact .cons .nil rule (by simp)
  | node rule _ _ ip iq => exact .cons (append ip iq) rule (by simp)

theorem input (ha : A ∈ F) (hc : A ⊆ C) : Root F C 1 :=
  ⟨[], .leaf (.clause ha hc), rfl⟩

theorem join (u : V) (p : Root F A i) (q : Root F B j)
    (hp : A ⊆ (u,true)::C) (hq : B ⊆ (u,false)::C) : Root F C (i+j) := by
  obtain ⟨P,tP,cP⟩ := p
  obtain ⟨Q,tQ,cQ⟩ := q
  refine ⟨(A::P) ++ (B::Q), .node (.resolve u hp hq) tP tQ, ?_⟩
  simp only [List.length_cons,List.length_append] at *
  omega

/-- At a step, the antecedents may be any selection of the known false
    literals. The new forced bit can have either sign. -/
inductive Chain (F : CNF V) : Clause V → Nat → Prop
  | last {C A : Clause V} : A ∈ F → A ⊆ C → Chain F C 0
  | step {C A : Clause V} {u : V} {s : Bool} {n : Nat} : A ∈ F → A ⊆ (u,s)::C →
      Chain F ((u,!s)::C) n → Chain F C (n+1)

theorem force (c : Chain F C i) : Root F C (1+i) := by
  induction c with
  | last ha hs => exact input ha hs
  | @step D E u s n ha hs _ ih =>
    have leaf := input ha (List.Subset.refl _)
    cases s with
    | true =>
      rw [show 1+(n+1) = 1+(1+n) by omega]
      exact join u leaf ih hs (List.Subset.refl _)
    | false =>
      rw [show 1+(n+1) = (1+n)+1 by omega]
      exact join u ih leaf (List.Subset.refl _) hs

/-- A binary tree with an arbitrary number of additional chain steps
    at its leaves. In our sample only one leaf has a nonempty chain. -/
inductive Branches (F : CNF V) : Clause V → Nat → Nat → Prop
  | bottom {C : Clause V} {t : Nat} : Chain F C t → Branches F C 0 t
  | branch {C : Clause V} {h a b : Nat} (u : V) :
      Branches F ((u,true)::C) h a → Branches F ((u,false)::C) h b →
      Branches F C (h+1) (a+b)

theorem branch_cost (p : Branches F C h t) : Root F C (2^h+t) := by
  induction p with
  | bottom c => exact force c
  | @branch D h a b u _ _ left right =>
    rw [Nat.pow_succ,show 2^h*2+(a+b) = (2^h+a)+(2^h+b) by omega]
    exact join u left right (List.Subset.refl _) (List.Subset.refl _)

/-- The order is reversed so that extending the list inserts a new
    false literal at the front, just as in the chain rule. -/
def negs (xs : List V) : Clause V := xs.map fun u => (u,false)

theorem consume (xs : List V) (seed : ∀ u ∈ xs, Branches F [(u,true)] h t)
    (p : Root F (negs xs) j) : Root F [] (xs.length*(2^h+t)+j) := by
  induction xs generalizing j with
  | nil => simpa [negs] using p
  | cons u xs ih =>
    have gathered : Root F (negs xs) ((2^h+t)+j) :=
      join u (branch_cost (seed u (.head _))) p (by simp) (List.Subset.refl _)
    have done := ih (fun v hv => seed v (.tail _ hv)) gathered
    rw [List.length_cons,Nat.succ_mul,Nat.add_assoc]
    exact done

/-- The exact number of lines, including all seed subtrees, forced
    variables on the path and the final contradictory input. -/
theorem refute (xs : List V) (seed : ∀ u ∈ xs, Branches F [(u,true)] h t)
    (p : Chain F (negs xs) j) :
    ∃ L : CNF V, Refutation F L ∧ TreeLike F L ∧
      L.length = 2*(xs.length*(2^h+t)+j)+1 := by
  obtain ⟨rest,tree,length⟩ := consume xs seed (force p)
  exact ⟨[]::rest, ⟨tree_derives tree,.head _⟩,tree,by omega⟩

#print axioms append
#print axioms tree_derives
#print axioms input
#print axioms join
#print axioms force
#print axioms branch_cost
#print axioms consume
#print axioms refute
end Sharp174
