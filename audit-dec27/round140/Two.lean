import Stop

/-! Exact price for determining whether a stop occurs within h steps. -/
noncomputable section
namespace Round140
open Finset AaronsonAmbainis Classical
variable {m h : ℕ} [NeZero m] {q : Law (Option (Fin m))}

theorem seen_before_stop {t : QueryTree (world h q) Bool} (sep : t.Separates (left q) (right q))
    (x : Input m h) (i : Fin h) : node (path x) i ∈ t.queried (some ∘ x) := by
  let k := path x
  let v := node k i
  let y : Signal m h := some ∘ x
  have a : alive y := ⟨k,fun j => congrArg some (follows_path x j)⟩
  by_contra miss
  let z : Signal m h := Function.update y v none
  have hz : z ∈ t.leaf y := by
    intro u hu
    exact Function.update_of_ne (show u ≠ v from fun he => miss (show v ∈ t.queried y from he ▸ hu)) _ _
  have bad : ¬ alive z := by
    rintro ⟨l,hl⟩
    have f : follows x l := by
      intro j
      have e := hl j
      by_cases eq : node l j = v
      · simp [z,eq] at e
      · simpa [z,y,eq] using e
    have he : l = k := unique_path f (follows_path x)
    subst l
    have e := hl i
    change Function.update y v none v = _ at e
    simp at e
  have out := (stop_separates q t).mp sep
  have e := same_eval t y z hz
  rw [out,out] at e
  simp [verdict,a,bad] at e

theorem simulate_down (p : Law (Fin m)) {t : QueryTree (world h q) Bool}
    (sep : t.Separates (left q) (right q)) :
    ∃ s : QueryTree (space h p) (Path m h), s.Separates (mark p) (mark p) ∧
      ∀ x, s.queries x = t.queries (some ∘ x) ∧ s.rounds x = t.rounds (some ∘ x) := by
  have safe (x z : Input m h) (same : ∀ i ∈ t.queried (some ∘ x), z i = x i) :
      path z = path x :=
    unique_path (follows_path z) (stable_path (follows_path x)
      (fun i => same _ (seen_before_stop sep x i)))
  obtain ⟨s,eq⟩ := relabel q p t some path safe
  refine ⟨s,?_,fun x => ⟨(eq x).1,(eq x).2.1⟩⟩
  rintro x k ⟨z,hz,hk⟩ _
  exact (same_eval s x z hz).trans
    ((eq z).2.2.trans (unique_path (follows_path z) ((mark_ne _ _ _).mp hk)))

theorem simulate_up (hm : 2 ≤ m) (q : Law (Option (Fin m))) {p : Law (Fin m)}
    {t : QueryTree (space h p) (Path m h)} (sep : t.Separates (mark p) (mark p)) :
    ∃ s : QueryTree (world h q) Bool, s.Separates (left q) (right q) ∧
      ∀ x, s.queries x = t.queries (strip ∘ x) ∧ s.rounds x = t.rounds (strip ∘ x) := by
  have safe (x z : Signal m h) (same : ∀ i ∈ t.queried (strip ∘ x), z i = x i) :
      verdict z = verdict x := by
    have e : alive z ↔ alive x := same_alive (follows_path (strip ∘ x))
      (fun i => same _ (all_seen hm sep _ (follows_path (strip ∘ x)) i))
    simp only [verdict,e]
  obtain ⟨s,eq⟩ := relabel p q (I:=Vertex m h) t strip verdict safe
  exact ⟨s,(stop_separates q s).mpr (fun x => (eq x).2.2),fun x => ⟨(eq x).1,(eq x).2.1⟩⟩

theorem two_profile (hm : 2 ≤ m) (q : Law (Option (Fin m))) (h r budget : ℕ) (hr : 0 < r) :
    (∃ t : QueryTree (world h q) Bool, t.Separates (left q) (right q) ∧
      ∀ x, t.queries x ≤ budget ∧ t.rounds x ≤ r) ↔ optimum m h r ≤ budget := by
  rw [← exact_profile hm (pointMass m) h r budget hr]
  constructor
  · rintro ⟨t,sep,bound⟩
    obtain ⟨s,hs,eq⟩ := simulate_down (pointMass m) sep
    exact ⟨s,hs,fun x => by rw [(eq x).1,(eq x).2];exact bound _⟩
  · rintro ⟨t,sep,bound⟩
    obtain ⟨s,hs,eq⟩ := simulate_up hm q sep
    exact ⟨s,hs,fun x => by rw [(eq x).1,(eq x).2];exact bound _⟩

theorem two_sharp (A B budget : ℕ) (hh : min A B ≤ budget) (pos : 0 < min A B) :
    ∃ (Ω : ProductSpace) (a b : Bool → Ω → ℝ),
      (∀ k, SupportIsUnionOfSubcubes A (a k)) ∧ (∀ k, DegreeAtMost B (b k)) ∧
      HaveDisjointSupports a b ∧
      (∃ t : QueryTree Ω Bool, t.Separates a b ∧
        ∀ x, t.queries x ≤ min A B ∧ t.rounds x ≤ min A B) ∧
      ∀ t : QueryTree Ω Bool, t.Separates a b → (∀ x, t.queries x ≤ budget) →
        ∃ x, min A B ≤ t.rounds x := by
  let h := min A B
  let m := budget - h + 2
  have hm : 2 ≤ m := Nat.le_add_left _ _
  let _ : NeZero m := ⟨by omega⟩
  let q : Law (Option (Fin m)) := ⟨fun f => f none,
    ⟨Unit,inferInstance,fun _ => 1,fun _ => none,by simp,by simp,by simp⟩⟩
  refine ⟨world h q,left q,right q,stop_certificates q (min_le_left _ _),
    stop_degrees q (min_le_right _ _),stop_disjoint q,?_,?_⟩
  · apply (two_profile hm q h h h pos).mpr
    simp [optimum,Nat.div_self (show 0 < h from pos),cost]
  · intro t sep lim
    obtain ⟨s,hs,eq⟩ := simulate_down (pointMass m) sep
    obtain ⟨x,hx⟩ := necessary (q:=budget) hm hs
      (fun x => (eq x).1.trans_le (lim _)) (by unfold m h;omega)
    exact ⟨some ∘ x,hx.trans (eq x).2.le⟩

#print axioms seen_before_stop
#print axioms simulate_down
#print axioms simulate_up
#print axioms two_profile
#print axioms two_sharp
end Round140
end
