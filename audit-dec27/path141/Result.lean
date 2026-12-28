namespace Path141
open TractableCSP TractableCSP.PathTest

variable {k : ℕ}

theorem solvable (hk : 3 ≤ k) : HasSolution (game hk) := by
  obtain ⟨s,ok,_⟩ := nonzero_completion hk (fun _ => 1) ⟨1,le_rfl,by omega,by decide⟩
  exact ⟨s,(good_iff hk s).mpr ok⟩

theorem impossible (hk : 3 ≤ k) : ¬ ∃ s, good (game hk) s ∧ Contains s zeroLeaves := by
  rintro ⟨s,ok,pins⟩
  refine no_zero_completion hk s ((good_iff hk s).mp ok) ?_
  intro v b val
  have seen : v ∈ vars (zeroLeaves : Part k) := mem_vars.mpr (by simp [val])
  exact Option.some.inj ((pins v seen).symm.trans val)

theorem gap (hk : 3 ≤ k) (d : ℕ) (two : 2 ≤ d) :
    Tractable lang ∧ (∀ i, lang.arity i = 2) ∧ (game hk).length = 2*k-3 ∧
    HasSolution (game hk) ∧ (¬ ∃ s, good (game hk) s ∧ Contains s zeroLeaves) ∧
    (∀ j, zeroLeaves ∈ rounds (game hk) k d j) ∧
    zeroLeaves ∉ rounds (game hk) (k+1) d 1 :=
  ⟨tractable,arity_two,game_size hk,solvable hk,impossible hk,
    survives hk (game hk) (partial_iff hk) (good_iff hk) d,
    dropped hk (game hk) (partial_iff hk) d two⟩

/-- A first-round witness at a larger level restricts to one at any smaller
level containing the pinned tuple. -/
theorem first_higher (hk : 3 ≤ k) (m d : ℕ) (large : k+1 ≤ m) (two : 2 ≤ d) :
    zeroLeaves ∉ rounds (game hk) m d 1 := by
  intro mem
  obtain ⟨μ,h⟩ := mem.2 2 Nat.prime_two two
  apply no_extension (ZMod 2) (blocked hk (game hk) (partial_iff hk))
  refine ⟨μ,fun y v size free => h.marginal y v (size.trans_le large) free,
    fun y size outside => h.support y (size.trans large) (fun ok => outside ⟨size,ok.2⟩),h.fixes⟩

/-- The exact two levels in the comparison at d = 3, r = ℓ = 2. -/
theorem printed :
    (∀ j, zeroLeaves ∈ rounds (game (k := 33554756) (by decide)) 33554756 3 j) ∧
    zeroLeaves ∉ rounds (game (k := 33554756) (by decide)) 33554757 3 1 ∧
    zeroLeaves ∉ rounds (game (k := 33554756) (by decide)) 34971608 3 1 := by
  have pair := (gap (k := 33554756) (by decide) 3 (by decide)).2.2.2.2.2
  exact ⟨pair.1,pair.2,first_higher _ _ _ (by decide) (by decide)⟩

#print axioms solvable
#print axioms impossible
#print axioms gap
#print axioms first_higher
#print axioms printed
end Path141
