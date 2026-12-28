/- Run via sample.py with the pinned shift, hits and Upsets declarations. -/
theorem flip_hits {l N : ℕ} (F : List Bool → Prop) (z : Fin N → List Bool) (u : List Bool)
    (flip : ∀ j, F (shift u (z j) l) ↔ ¬ F (shift [] (z j) l)) :
    hits F l z [] + hits F l z u = N := by
  unfold hits
  rw [← sum_add_distrib]
  have each (j : Fin N) :
      (if F (shift [] (z j) l) then 1 else 0 : ℕ) +
      (if F (shift u (z j) l) then 1 else 0) = 1 := by
    by_cases h : F (shift [] (z j) l) <;> simp [flip, h]
  simp [each]

theorem flipped_cutoff {l d : ℕ} (F : List Bool → Prop) (z : Fin (6*(2*d)) → List Bool)
    (u : List Bool) (flip : ∀ j, F (shift u (z j) l) ↔ ¬ F (shift [] (z j) l)) :
    Upsets F l z u ↔ hits F l z [] ≤ 5*d ∨ 7*d ≤ hits F l z [] := by
  have := flip_hits F z u flip
  unfold Upsets
  omega

theorem constant_blocks :
    let f := fun a : List Bool => a = [false, false]
    let z := fun _ : Fin (6*96) => [false, false]
    Upsets f 2 z [true] ∧ 3*96 < hits f 2 z [] ∧
    Upsets (fun a => ¬ f a) 2 z [true] ∧ ¬ 3*96 < hits (fun a => ¬ f a) 2 z [] := by
  have a : shift [] [false, false] 2 = [false, false] := by decide
  have b : shift [true] [false, false] 2 = [true, false] := by decide
  simp [Upsets, hits, a, b]

end MALowerBound

#print axioms MALowerBound.flip_hits
#print axioms MALowerBound.flipped_cutoff
#print axioms MALowerBound.constant_blocks
