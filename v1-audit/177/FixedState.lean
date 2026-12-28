/-- Keep the specified state, return agreeing witnesses and retain safety on all old vertices. -/
theorem extend_fixed [NeZero G.L] (adm : G.Admissible) {X : Set G.Row} {Y : Set G.Column}
    {x₀ : G.Row} {y₀ : G.Column} {I : Finset G.Vertex}
    (hI : #I ≤ G.w) (safe : Safe x₀ y₀ I) (rooted : Rooted x₀ y₀ I)
    (rows : Spread X I x₀) (dense : G.θ < density Y (trueCopies x₀ I) y₀)
    (J : G.Row → Finset G.Vertex) (hJ : ∀ x, #(J x) ≤ 2 * G.w) :
    ∃ x ∈ X, ∃ y ∈ Y, EqOn x x₀ I ∧ EqOn y y₀ (trueCopies x₀ I) ∧ Safe x y (I ∪ J x) := by
  obtain ⟨S, ne, inside, spread⟩ := rows
  obtain ⟨z, hz⟩ := exists_newGaps safe rooted hI
  have small (x) : #(J x \ I) ≤ 2 * G.w := (card_le_card sdiff_subset).trans (hJ x)
  choose answer gaps answers_safe using fun x => hz.exists_answers adm safe hI (small x) x
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at spread
  have wishes := spreadWishes_answers (ν := unifOn S ne) (by positivity) spread small (fun _ => sdiff_disjoint) gaps
  obtain ⟨y, -, hy, grants⟩ := Law.exists_of_pr_lt _ ((adm.pr_not_grants_le wishes).trans_lt dense)
  obtain ⟨x, hx, granted⟩ := not_not.1 grants
  obtain ⟨hX, agree⟩ := inside x (by simpa only [support_unifOn] using hx)
  refine ⟨x, hX, _, hy, agree, fun _ hc => piecewise_eq_of_mem _ _ _ hc,
    (answers_safe x _ agree (fun u hu => ?_) fun v hv => ?_).mono (by grind)⟩
  · rw [entry, agree hu]
    exact piecewise_eq_of_mem _ _ _ (mem_image_of_mem _ hu)
  · rw [entry, piecewise_eq_of_notMem _ _ _ (by simp [trueCopies, (mem_sdiff.1 hv).2])]
    exact granted (mem_image_of_mem _ hv)
