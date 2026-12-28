import Cube

namespace Families168
variable {n : Nat} {s : Outmap n}

/-- Pivot in an outgoing direction. -/
def move (v : Vertex n) (i : Fin n) : Vertex n :=
  fun j => if j = i then !(v i) else v j

/-- A path with at most the specified number of edges, and no non-edge jumps. -/
inductive Route (s : Outmap n) (z : Vertex n) : Vertex n → Nat → Prop
  | stop (q : Nat) : Route s z z q
  | next {v : Vertex n} {i : Fin n} {q : Nat} :
      s v i = true → Route s z (move v i) q → Route s z v (q+1)

/-- At a nonsink, the face spanned by the vertex and sink has an outgoing
edge in a coordinate where they differ. -/
theorem toward (h : USO s) {z v : Vertex n} (sink : s z = zero) (ne : v ≠ z) :
    ∃ i, v i ≠ z i ∧ s v i = true := by
  let F : Face n := fun i => if v i = z i then some (z i) else none
  have zgood : IsSink s F z := by
    intro i
    by_cases e : v i = z i <;> simp [F,check,e,sink,zero]
  apply Classical.byContradiction
  intro noneOut
  apply ne
  refine same (h F) ?_ zgood
  intro i
  by_cases e : v i = z i
  · simp [F,check,e]
  · have off : s v i = false := by
      cases b : s v i with
      | false => rfl
      | true => exact False.elim (noneOut ⟨i,e,b⟩)
    simp [F,check,e,off]

theorem route (h : USO s) {z : Vertex n} (sink : s z = zero) (v : Vertex n) :
    Route s z v n := by
  have go (q : Nat) (w : Vertex n) (l : List (Fin n)) (len : l.length ≤ q)
      (cover : ∀ i, w i ≠ z i → i ∈ l) : Route s z w q := by
    induction q generalizing w l with
    | zero =>
      have eq : w = z := by
        funext i
        apply Classical.byContradiction; intro ne
        have := List.length_pos_of_mem (cover i ne)
        omega
      rw [eq]; exact .stop _
    | succ q ih =>
      by_cases eq : w = z
      · rw [eq]; exact .stop _
      obtain ⟨i,diff,out⟩ := toward h sink eq
      refine .next out (ih (move w i) (l.erase i) ?_ ?_)
      · rw [List.length_erase_of_mem (cover i diff)]; omega
      · intro j mismatch
        by_cases e : j = i
        · subst j
          have opposite : (!(w i)) = z i := Bool.not_eq.mpr diff
          exact False.elim (mismatch (by simpa [move] using opposite))
        · exact (List.mem_erase_of_ne e).mpr (cover j (by simpa [move,e] using mismatch))
  exact go n v (List.finRange n) (by simp) fun i _ => List.mem_finRange i

theorem search_and_pivot (L : List (Outmap n)) (legal : ∀ f ∈ L, USO f) :
    ∃ t : Tree (Vertex n), Within t L.length.log2 ∧
      ∀ f ∈ L, f (run f t) = zero ∧ ∀ v, Route f (run f t) v n := by
  obtain ⟨t,depth,wins⟩ := sink_search L legal
  exact ⟨t,depth,fun f hf => ⟨wins f hf,route (legal f hf) (wins f hf)⟩⟩

/-- A downward-closed smallness test, e.g. probability at most a bound.
The test can be applied to outmaps after forgetting the objective. -/
theorem small_family (q : Nat) (small : (Outmap n → Prop) → Prop)
    (down : ∀ E G, (∀ f, E f → G f) → small G → small E)
    (hard : ∀ t : Tree (Vertex n), Within t q → small (fun f => f (run f t) = zero))
    (L : List (Outmap n)) (legal : ∀ f ∈ L, USO f)
    (short : L.length < 2^(q+1)) : small (fun f => f ∈ L) := by
  obtain ⟨t,depth,wins⟩ := search_below (vertices n) zero q L (fun f hf => injective (legal f hf)) short
  exact down _ _ wins (hard t depth)

#print axioms toward
#print axioms route
#print axioms search_and_pivot
#print axioms small_family

end Families168
