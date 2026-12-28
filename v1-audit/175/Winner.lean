-- Appended after the pinned Node, Game, WinningStrategy and dialogue definitions.
variable [DecidableEq V]

/-- Pruning the descendants of one target preserves the game axioms. -/
def Game.cut (G : Game V) (t : V) : Game V where
  positions := G.positions
  node p := if p = t then .terminal false else G.node p
  root := G.root
  root_mem := G.root_mem
  children_mem p hp q hq := by
    by_cases h : p = t
    · simp [h, Node.children] at hq
    · exact G.children_mem p hp q (by simpa [h] using hq)
  acyclic p hp path := by
    apply G.acyclic p hp
    refine Relation.TransGen.mono (fun x y step => ?_) p p path
    by_cases h : x = t
    · simp [h, Node.children] at step
    · simpa [h] using step

variable (ask : ℕ → V → List (V × Node V) → V)

theorem same_dialogue (G : Game V) (t : V) (d n : ℕ)
    (unasked : t ∉ (G.dialogue ask d n).map Prod.fst) :
    (G.cut t).dialogue ask d n = G.dialogue ask d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Game.dialogue, List.map_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_singleton, not_or] at unasked
    rw [Game.dialogue, Game.dialogue, ih unasked.1]
    simp [Game.cut, Ne.symm unasked.2]

/-- If each of more than n possible cuts gives Bob a small win, any
correct answer using n questions must be Alice. -/
theorem must_name_alice (G : Game V) (d n s : ℕ) (T : Finset V)
    (answer : ℕ → V → List (V × Node V) → Bool)
    (correct : ∀ (H : Game V) S, H.WinningStrategy false S → #S ≤ s →
      answer d H.root (H.dialogue ask d n) ≠ false)
    (many : n < #T)
    (strategy : ∀ t ∈ T, ∃ S, (G.cut t).WinningStrategy false S ∧ #S ≤ s) :
    answer d G.root (G.dialogue ask d n) = true := by
  have len : (G.dialogue ask d n).length = n := by
    clear many correct
    induction n with
    | zero => rfl
    | succ n ih => simp [Game.dialogue, ih]
  let asked := (G.dialogue ask d n).map Prod.fst
  have miss : ¬T ⊆ asked.toFinset := fun sub =>
    (not_le.mpr many) <| (card_le_card sub).trans <|
      (List.toFinset_card_le asked).trans (by simp [asked, len])
  obtain ⟨t, ht, hu⟩ := Finset.not_subset.mp miss
  obtain ⟨S, win, size⟩ := strategy t ht
  have ans := correct (G.cut t) S win size
  rw [same_dialogue ask G t d n (by simpa [asked] using hu)] at ans
  exact Bool.eq_true_of_not_eq_false ans

#print axioms Game.cut
#print axioms same_dialogue
#print axioms must_name_alice
end ParityInterpolation
