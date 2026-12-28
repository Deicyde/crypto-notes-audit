import RamLinearTime.Automata.Membership

/- Check uniqueness by asking whether a key determines the POSITION
   at which it is listed. Identical repeated rows also fail this test. -/
namespace RamLinearTime
open IncompleteDFA

private theorem accepting_positions (l : List ℕ) :
    l.Nodup ↔ Determines ((List.range l.length).map (fun i => i))
      (fun i => (l.getD i 0, 0)) (fun i => i) := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  simp only [Determines, List.forall_mem_map, List.mem_range]
  constructor
  · intro h i hi j hj same
    have key := (Prod.mk.inj same).1
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at key
    exact h i j hi hj key
  · intro h i j hi hj key
    apply h i hi j hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, key]

private theorem transition_positions (n : ℕ) (row : ℕ → ℕ × ℕ × ℕ) :
    ((List.range n).map row).Pairwise (fun e f => e.1 ≠ f.1 ∨ e.2.1 ≠ f.2.1) ↔
      Determines ((List.range n).map (fun i => i))
        (fun i => ((row i).1, (row i).2.1)) (fun i => i) := by
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  simp only [List.getElem_range, List.length_range, Determines, List.forall_mem_map, List.mem_range]
  constructor
  · intro h i hi j hj same
    obtain ⟨source, letter⟩ := Prod.mk.inj same
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact ((h i j hi hj lt).elim (fun ne => ne source) (fun ne => ne letter)).elim
    · exact eq
    · exact ((h j i hj hi gt).elim (fun ne => ne source.symm) (fun ne => ne letter.symm)).elim
  · intro h i j hi hj lt
    by_cases source : (row i).1 = (row j).1
    · exact .inr fun letter => lt.ne (h i hi j hj (Prod.ext source letter))
    · exact .inl source

/-- Both uniqueness tests have linear cost, even for inputs that fail
    the separate well-formedness check. -/
theorem decided_keys {α : Type} {input : α → List ℕ} {x : α → Input}
    (hx : Listed input (fun a => (x a).length) fun a => (x a).entries) :
    Decided input (fun a => (x a).length) fun a =>
      (decode (x a).entries).accepting.Nodup ∧
      (decode (x a).entries).transitions.Pairwise (fun e f => e.1 ≠ f.1 ∨ e.2.1 ≠ f.2.1) := by
  let n (a : α) := (x a).length
  have hn : Computed input n n := hx.length
  refine .and ?_ ?_
  · let l (a : α) := ((x a).entries.drop 5).take ((x a).entries.getD 4 0)
    have hl : Listed input n l := by const_time
    have few : Affords n fun a => (l a).length := .of_le fun a => by simp [l, n]
    have entry (a i) : (l a).getD i 0 < n a :=
      (x a).getD_lt ((List.take_sublist ..).trans (List.drop_sublist ..)).subset i
    exact (decided_determines (N := fun a => (l a).length) (B := n) hl.length few
      (fun _ i => i) (fun a i => (l a).getD i 0) (fun _ _ => 0) (fun _ i => i) hn
      (fun a i _ => ⟨entry a i, Nat.zero_lt_of_lt (x a).two_le⟩)
      hl.getD (by const_time) (by const_time)).congr fun q => accepting_positions (l q.1)
  · have count : Computed input n fun a => (rest (x a).entries).length / 3 := by const_time
    have few : Affords n fun a => (rest (x a).entries).length / 3 :=
      .of_le fun a => by simp [n, Input.length]; omega
    have entry (a i) : (rest (x a).entries).getD i 0 < n a :=
      (x a).getD_lt ((List.drop_sublist ..).trans (List.drop_sublist ..)).subset i
    exact (decided_determines count few (fun _ i => i)
      (fun a i => (triple (rest (x a).entries) i).1)
      (fun a i => (triple (rest (x a).entries) i).2.1) (fun _ i => i) hn
      (fun a _ _ => ⟨entry a _, entry a _⟩)
      (by dsimp only [triple]; const_time) (by dsimp only [triple]; const_time)
      (by const_time)).congr fun q => transition_positions _ (triple (rest (x q.1).entries))

#print axioms decided_keys
end RamLinearTime
