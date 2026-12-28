import Affine

noncomputable section
namespace ParityInterpolation.Dispute
open ProofSystems Classical
variable {D : Dispute} {C L : LinearClause ℕ} {p i j t r : Bool} {k : ℕ} {u v w : List Bool}

/-- Alice's and Bob's positions are both closed under taking a triple. -/
theorem merge_first (x : D.IsPosition (k,u,none)) (y : D.IsPosition (k,v,none))
    (z : D.IsPosition (k,w,none)) : D.IsPosition (k,triple u v w,none) :=
  ⟨x.lt, fun b => (x.possible b).three (y.possible b) (z.possible b), fun _ m => by cases m⟩

theorem merge_second (x : D.IsPosition (k,u,some i)) (y : D.IsPosition (k,v,some j))
    (z : D.IsPosition (k,w,some t)) :
    D.IsPosition (k,triple u v w,some (i ^^ j ^^ t)) := by
  refine ⟨x.lt, fun b => (x.possible b).three (y.possible b) (z.possible b), ?_⟩
  intro r m
  have eq : (i ^^ j ^^ t) = r := by simpa using m
  subst r
  have first := x.answered i rfl
  exact ⟨first.1, first.2.three (y.answered j rfl).2 (z.answered t rfl).2⟩

/-- Common values after following an edge, at a fixed target line. -/
def read (D : Dispute) (C L : LinearClause ℕ) (u : List Bool) : List Bool :=
  L.map fun e => D.pick true e C u true

theorem read_three (x : D.Possible true C u) (y : D.Possible true C v)
    (z : D.Possible true C w) (L : LinearClause ℕ) :
    D.read C L (triple u v w) = triple (D.read C L u) (D.read C L v) (D.read C L w) := by
  unfold read
  rw [triple_maps]
  exact List.map_congr_left fun E _ => pick_three x y z E true

theorem after_read (D : Dispute) (k : ℕ) (w : List Bool) (i j : Bool) :
    (D.after k w i j).2.1 =
      D.read (D.question k :: D.line k) (D.line (D.after k w i j).1) (i::w) := by
  simp only [after,read]
  apply List.map_congr_left
  intro E _
  unfold pick
  split <;> simp_all

def edge (D : Dispute) (k : ℕ) (u : List Bool) (i r : Bool) : Position :=
  D.after k u i (D.answer false k u r)

theorem join_bit (x : D.IsPosition (k,u,some i)) (y : D.IsPosition (k,v,some j))
    (z : D.IsPosition (k,w,some t)) (r : Bool) :
    ((i ^^ j ^^ t) ^^ D.answer false k (triple u v w) r) =
      ((i ^^ D.answer false k u r) ^^ (j ^^ D.answer false k v r) ^^ (t ^^ D.answer false k w r)) := by
  have law (a b c d e f : Bool) :
      ((a ^^ b ^^ c) ^^ (d ^^ e ^^ f)) = ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ f)) := by decide +revert
  have step := answer_three (x.possible false) (y.possible false) (z.possible false) r
  simp only at step
  rw [step]
  exact law _ _ _ _ _ _

theorem same_part (x : D.IsPosition (k,u,some i)) (y : D.IsPosition (k,v,some j))
    (z : D.IsPosition (k,w,some t)) (r : Bool)
    (same : (D.edge k u i r).1 = (D.edge k v j r).1) :
    (D.edge k (triple u v w) (i ^^ j ^^ t) r).1 = (D.edge k w t r).1 := by
  have law (f : Bool → ℕ) (a b c : Bool) : f a = f b → f (a ^^ b ^^ c) = f c := by
    cases a <;> cases b <;> cases c <;> simp <;> exact Eq.symm
  simp only [edge,after] at same ⊢
  rw [join_bit x y z r]
  exact law _ _ _ _ same

theorem same_values (x : D.IsPosition (k,u,some i)) (y : D.IsPosition (k,v,some j))
    (z : D.IsPosition (k,w,some t)) (r : Bool)
    (xy : (D.edge k u i r).1 = (D.edge k v j r).1)
    (yz : (D.edge k v j r).1 = (D.edge k w t r).1) :
    (D.edge k (triple u v w) (i ^^ j ^^ t) r).2.1 =
      triple (D.edge k u i r).2.1 (D.edge k v j r).2.1 (D.edge k w t r).2.1 := by
  have eq := same_part x y z r xy
  have first := (x.answered i rfl).2
  have second := (y.answered j rfl).2
  have third := (z.answered t rfl).2
  unfold edge at *
  rw [after_read,after_read D k u,after_read D k v,after_read D k w,eq,xy,yz]
  exact read_three first second third _

/-- The first/second nominal responses agree everywhere, or nowhere. -/
theorem same_or_opposite (x : D.Possible p (D.line k) u) (y : D.Possible p (D.line k) v)
    (ne : D.answer p k u false ≠ D.answer p k u true) :
    D.answer p k v false = false ∧ D.answer p k v true = true := by
  have yes := both (x.pick (D.question k) false) (x.pick (D.question k) true) ne y
  exact ⟨ite_eq_left (yes false), ite_eq_left (yes true)⟩

/-- Learning the left successor's two classes also classifies the right successor. -/
theorem joint_partition (x : D.IsPosition (k,u,some i)) (y : D.IsPosition (k,v,some j))
    (same : (D.edge k u i false).1 = (D.edge k v j false).1) :
    (D.edge k u i true).1 = (D.edge k v j true).1 := by
  have a : D.Possible false (D.line k) u := x.possible false
  have b : D.Possible false (D.line k) v := y.possible false
  simp only [edge,after] at same ⊢
  by_cases e : D.answer false k u false = D.answer false k u true
  · have g : D.answer false k v false = D.answer false k v true := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨l,r⟩ := same_or_opposite b a ne
      rw [l,r] at e
      contradiction
    rwa [← e, ← g]
  obtain ⟨l,r⟩ := same_or_opposite a a e
  obtain ⟨m,n⟩ := same_or_opposite a b e
  rw [l,m] at same
  rw [r,n]
  have law (f : Bool → ℕ) (s t : Bool) :
      f (s ^^ false) = f (t ^^ false) → f (s ^^ true) = f (t ^^ true) := by
    cases s <;> cases t <;> simp <;> exact Eq.symm
  exact law _ _ _ same

#print axioms joint_partition
#print axioms merge_first
#print axioms merge_second
#print axioms read_three
#print axioms after_read
#print axioms join_bit
#print axioms same_part
#print axioms same_values
#print axioms same_or_opposite
end ParityInterpolation.Dispute
end
