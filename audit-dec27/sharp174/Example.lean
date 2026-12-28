import Proof
open ProofSystems ProofSystems.Resolution DenseCNF
namespace Sharp174

/-- Two connectors on the all-positive path. The middle clause
    drops the root x and carries an earlier literal a instead. -/
def seed (x a b c z w : Nat) : CNF Nat :=
  [[(x,true),(a,true),(z,true)], [(z,false),(w,true),(a,true)],
   [(x,true),(w,false),(b,true)], [(x,true),(a,true),(b,false)],
   [(x,true),(a,false),(c,true)], [(x,true),(a,false),(c,false)]]

theorem unit {x a b c z w : Nat} {F : CNF Nat} (sub : seed x a b c z w ⊆ F) :
    Branches F [(x,true)] 2 2 := by
  refine .branch (h := 1) (a := 2) (b := 0) a
    (.branch (a := 2) (b := 0) b (.bottom ?_) (.bottom ?_))
    (.branch (a := 0) (b := 0) c (.bottom ?_) (.bottom ?_))
  · refine .step (u := z) (s := true)
      (sub (a := [(x,true),(a,true),(z,true)]) (by simp [seed])) (by simp) ?_
    refine .step (u := w) (s := true)
      (sub (a := [(z,false),(w,true),(a,true)]) (by simp [seed])) (by simp) ?_
    exact .last (sub (a := [(x,true),(w,false),(b,true)]) (by simp [seed])) (by simp)
  · exact .last (sub (a := [(x,true),(a,true),(b,false)]) (by simp [seed])) (by simp)
  · exact .last (sub (a := [(x,true),(a,false),(c,true)]) (by simp [seed])) (by simp)
  · exact .last (sub (a := [(x,true),(a,false),(c,false)]) (by simp [seed])) (by simp)

def instance15 : CNF Nat :=
  seed 0 1 2 3 4 5 ++ seed 6 7 8 9 10 11 ++
  [[(0,false),(6,false),(12,true)], [(0,false),(12,false),(13,true)],
   [(0,false),(13,false),(14,true)], [(6,false),(13,false),(14,false)]]

theorem correct_shape :
    (instance15.all fun C => decide (C.length = 3) &&
      decide (C.map Prod.fst).Nodup && C.all fun l => decide (l.1 < 15)) = true := by decide

theorem thirty_one : ∃ L : CNF Nat, Refutation instance15 L ∧
    TreeLike instance15 L ∧ L.length = 31 := by
  have seeds : ∀ x ∈ [0,6], Branches instance15 [(x,true)] 2 2 := by
    intro x h
    simp at h
    rcases h with rfl|rfl
    · exact unit (a := 1) (b := 2) (c := 3) (z := 4) (w := 5) (by decide)
    · exact unit (a := 7) (b := 8) (c := 9) (z := 10) (w := 11) (by decide)
  apply refute [0,6] seeds (j := 3)
  refine .step (u := 12) (s := true) (A := [(0,false),(6,false),(12,true)])
    (by decide) (by decide) ?_
  refine .step (u := 13) (s := true) (A := [(0,false),(12,false),(13,true)])
    (by decide) (by decide) ?_
  refine .step (u := 14) (s := true) (A := [(0,false),(13,false),(14,true)])
    (by decide) (by decide) ?_
  exact .last (A := [(6,false),(13,false),(14,false)]) (by decide) (by decide)

#print axioms unit
#print axioms correct_shape
#print axioms thirty_one
end Sharp174
