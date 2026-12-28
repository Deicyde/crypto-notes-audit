import Impact

namespace RamLinearTime.Missing
open IncompleteDFA

/- The invalid ID in addOne becomes a real accepting state if the state
   count alone is incremented. No prescribed transition mentions it. -/
private def larger (I : IncompleteDFA) : IncompleteDFA :=
  { addOne I with states := I.states + 1 }

private theorem larger_proper {I : IncompleteDFA} {k : ℕ} (h : Proper I k) :
    Proper (larger I) k := by
  refine ⟨⟨h.targetStates.1, Nat.le_succ_of_le h.targetStates.2⟩, h.alphabet,
    Nat.lt_succ_of_lt h.initial, ?_, (only_one I h).1, ?_, h.deterministic⟩
  · intro q mem
    rcases List.mem_cons.mp mem with eq | old
    · exact Nat.lt_succ_of_le eq.le
    · exact Nat.lt_succ_of_lt (h.finalStates q old)
  · intro e mem
    obtain ⟨src, a, dst⟩ := h.inRange e mem
    exact ⟨Nat.lt_succ_of_lt src, a, Nat.lt_succ_of_lt dst⟩

/-- Restricting the labels avoids assuming that an arbitrary completion
    leaves the extra state unreachable. In the other direction we can
    assign that state label k, outside the labels used by reachable states. -/
private theorem larger_iff {I : IncompleteDFA} {k : ℕ} (h : Proper I k) :
    (larger I).ReducesTo k ↔ I.ReducesTo k := by
  constructor
  · intro yes
    obtain ⟨f, _, works⟩ := yes.exists_labelled
    obtain ⟨start, inside, det, step, finals⟩ := works f (fun _ _ => rfl)
    apply Labelled.reducesTo (label := f)
    refine ⟨⟨h.initial, start.2⟩, ?_, det, step, ?_⟩
    · intro e mem
      obtain ⟨src, a, dst⟩ := h.inRange e mem
      exact ⟨src, a, dst, (inside e mem).2.2.2⟩
    · intro i hi j hj eq
      have li := List.mem_range.mp hi
      have lj := List.mem_range.mp hj
      have same := finals i (List.mem_range.mpr (Nat.lt_succ_of_lt li))
        j (List.mem_range.mpr (Nat.lt_succ_of_lt lj)) eq
      simpa [larger, addOne, Nat.ne_of_lt li, Nat.ne_of_lt lj] using same
  · intro yes
    obtain ⟨f, _, works⟩ := yes.exists_labelled
    let g (q : ℕ) := if q < I.states then f q else k
    have old (q : ℕ) (lt : g q < k) : q < I.states := by
      by_contra bad
      simp [g, bad] at lt
    obtain ⟨start, inside, det, step, finals⟩ := works g (fun _ lt => ite_eq_left lt)
    apply Labelled.reducesTo (label := g)
    refine ⟨⟨Nat.lt_succ_of_lt start.1, start.2⟩, ?_, det, step, ?_⟩
    · intro e mem
      obtain ⟨src, a, dst, closed⟩ := inside e mem
      exact ⟨Nat.lt_succ_of_lt src, a, Nat.lt_succ_of_lt dst, closed⟩
    · intro i _ j _ eq
      have same : g i = g j := (Prod.mk.inj eq).1
      by_cases small : g i < k
      · have li := old i small
        have lj := old j (same ▸ small)
        simpa [larger, addOne, Nat.ne_of_lt li, Nat.ne_of_lt lj] using
          finals i (List.mem_range.mpr li) j (List.mem_range.mpr lj) eq
      · have other : ¬g j < k := same ▸ small
        simp [small, other]

/-- At the same length, only the second word changes. The original
    language agrees on the two words. The range repair distinguishes
    them exactly for yes instances of the initial strict problem. -/
theorem adjacent (i : Good) :
    ∃ z : Input, StrictInput z ∧
      (∃ k s : ℕ, ∃ tail : List ℕ, (changeInput i).entries = k :: s :: tail ∧
        z.entries = k :: (s + 1) :: tail) ∧
      (changeInput i ∈ AutomatonReduction ↔ z ∈ AutomatonReduction) ∧
      (z ∈ AutomatonReduction ↔ i.val ∈ AutomatonReduction) ∧
      changeInput i ∉ Fixed ∧ (z ∈ Fixed ↔ i.val ∈ AutomatonReduction) ∧
      (¬(changeInput i ∈ Fixed ↔ z ∈ Fixed) ↔ i.val ∈ AutomatonReduction) := by
  obtain ⟨I, k, e, ok, keys⟩ := i.property
  obtain ⟨err, length, original⟩ := transfer i
  let tail := (addOne I).code.tail
  have raw : (changeInput i).entries = k :: I.states :: tail := by
    change insertID i.val.entries = k :: (addOne I).code
    rw [e, insert_code]
  have bound : I.states < i.val.length := by
    apply i.val.small
    rw [e]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have len : (k :: (I.states + 1) :: tail).length = (changeInput i).length := by
    unfold Input.length
    rw [raw]
    rfl
  have legal : ∀ a ∈ k :: (I.states + 1) :: tail, a < (k :: (I.states + 1) :: tail).length := by
    intro a mem
    rw [len]
    by_cases special : a = I.states + 1
    · rw [special, length]
      exact Nat.succ_lt_succ bound
    · apply (changeInput i).small
      rw [raw]
      simp only [List.mem_cons] at mem ⊢
      exact mem.imp_right (fun r => Or.inr (r.resolve_left special))
  let z : Input := ⟨k :: (I.states + 1) :: tail, by simp, legal⟩
  have codeZ : z.entries = k :: (larger I).code := rfl
  have strict : StrictInput z := ⟨larger I, k, codeZ, larger_proper ok, keys⟩
  have hz : z ∈ AutomatonReduction ↔ i.val ∈ AutomatonReduction :=
    (encoded codeZ).trans ((larger_iff ok).trans (encoded e).symm)
  have valid : InRange z := ((Clean.exact_code z).mp strict).2.2.1
  have fixedZ : z ∈ Fixed ↔ i.val ∈ AutomatonReduction :=
    ⟨fun h => hz.mp h.1, fun h => ⟨hz.mpr h, valid⟩⟩
  have no := (on_bad err).1
  refine ⟨z, strict, ⟨k, I.states, tail, raw, rfl⟩, original.trans hz.symm, hz, no, fixedZ, ?_⟩
  simp [no, fixedZ]

#print axioms adjacent
end RamLinearTime.Missing
