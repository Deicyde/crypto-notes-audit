/- Use extract.py to prepend the exact gate, induction, liar and labeling declarations. -/
namespace MonotoneMatching
open Finset
namespace TightWalk

variable {V A C ι : Type} [AddCommGroup A] {bad : (V → A) → C → Prop}
  {k : ℕ} {H : Liar bad k} {P N : Set (V → A)}

/-- One fixed positive vector and a negative cube. -/
def Live (H : Liar bad k) (P N : Set (V → A)) : Prop :=
  ∃ (S : Finset V) (a b : V → A), #S ≤ k ∧ a ∈ P ∧ cube S b ⊆ N ∧ H.Allows S (a+b)

/-- To reverse the roles, retain only the common coordinates before asking
for the new ones. No question is asked with both supports in memory. -/
theorem Live.reverse (h : Live H P N) (narrow : IsDNF k P) : Live H N P := by
  classical
  obtain ⟨S,a,b,_,mem,sub,allowed⟩ := h
  obtain ⟨T,small,box⟩ := narrow a mem
  have held : H.Allows (S ∩ T) (a+b) :=
    H.forget allowed inter_subset_left (self_mem_cube _ _)
  obtain ⟨z,agrees,extend⟩ := H.answer T held inter_subset_right small
  let b' (u : V) := if u ∈ S then b u else z u - a u
  have stay : b' ∈ cube S b := fun u hu => if_pos hu
  refine ⟨T,b',a,small,sub stay,box,H.forget extend (Subset.refl T) ?_⟩
  intro u hu
  by_cases old : u ∈ S
  · rw [agrees u (mem_inter.mpr ⟨old,hu⟩)]
    simp [b',old,add_comm]
  · simp [b',old]

/-- OR descent needs no new answers. -/
theorem Live.descend {G : Type} {s : Set G} {P' N' : G → Set (V → A)}
    (h : Live H P N)
    (gate : (∀ a ∈ P, ∃ g ∈ s, a ∈ P' g) ∧ ∀ g ∈ s, N ⊆ N' g) :
    ∃ g ∈ s, Live H (P' g) (N' g) := by
  obtain ⟨S,a,b,small,mem,sub,allowed⟩ := h
  obtain ⟨g,hg,child⟩ := gate.1 a mem
  exact ⟨g,hg,S,a,b,small,child,fun _ h' => gate.2 g hg (sub h'),allowed⟩

theorem Live.stop (h : Live H P N)
    (leaf : ∀ a ∈ P, ∃ c, ∀ b ∈ N, bad (a+b) c) : False := by
  obtain ⟨S,a,b,small,mem,sub,allowed⟩ := h
  obtain ⟨c,hit⟩ := leaf a mem
  obtain ⟨z,agrees,safe⟩ := H.not_caught c allowed small
  have h' : z-a ∈ cube S b := fun u hu => by simp [agrees u hu,add_comm (a u) (b u)]
  exact safe (by simpa [add_comm a (z-a)] using hit (z-a) (sub h'))

/-- Same Labeling as upstream. The strategy here has capacity k. -/
theorem no_labels (H : Liar bad k) {circuit : MonotoneCircuit ι} (L : Labeling bad k circuit) :
    False := by
  have start : Live H (L.pos circuit.output) (L.neg circuit.output) :=
    ⟨∅,0,0,by simp,(L.output 0).1,fun b _ => (L.output b).2,H.start _⟩
  suffices ∀ g, ¬Live H (L.pos g) (L.neg g) from this _ start
  intro g
  induction g using circuit.gate_induction with
  | input g i eq => exact fun h => h.stop (L.input g i eq)
  | or g s eq ih =>
    intro h
    obtain ⟨j,hj,h'⟩ := h.descend (L.or g s eq)
    exact ih j hj h'
  | and g s eq ih =>
    intro h
    obtain ⟨j,hj,h'⟩ := (h.reverse (L.pos_dnf g)).descend (L.and g s eq)
    exact ih j hj (h'.reverse (L.neg_dnf j))

/-- A query budget can always be reduced. -/
def trim {w : ℕ} (H : Liar bad w) (le : k ≤ w) : Liar bad k where
  Allows := H.Allows
  start := H.start
  forget := H.forget
  answer T h sub small := H.answer T h sub (small.trans le)
  not_caught c h small := H.not_caught c h (small.trans le)

/-- Group all parallel colors together, including colors leading to the closed hole. -/
def pairBad {D : Type} (π : A → Equiv.Perm D) (h₀ : D) (z : D ⊕ D → A) (q : D × D) : Prop :=
  ∃ i, π i q.1 = q.2 ∧ Violates π h₀ z (q.1,i)

/-- On the actual colored graph, pair witnesses require no extra slots.
Use the same color on both open endpoints if either is free. -/
def pairStrategy {D : Type} {π : A → Equiv.Perm D} {h₀ : D}
    (H : Liar (Violates π h₀) k) (escape : ∀ p, ∃ i, π i p ≠ h₀) :
    Liar (pairBad π h₀) k where
  Allows := H.Allows
  start := H.start
  forget := H.forget
  answer := H.answer
  not_caught := by
    classical
    rintro S z ⟨p,h⟩ held small
    have fixed (hp : Sum.inl p ∈ S) (hh : h ≠ h₀ → Sum.inr h ∈ S) :
        ¬pairBad π h₀ z (p,h) := by
      rintro ⟨i,edge,violation⟩
      change π i p = h at edge
      obtain ⟨w,agree,safe⟩ := H.not_caught (p,i) held small
      apply safe
      by_cases openHole : h = h₀
      · simpa [Violates,edge,openHole,agree _ hp] using violation
      · simpa [Violates,edge,openHole,agree _ hp,agree _ (hh openHole)] using violation
    by_cases shut : h = h₀
    · by_cases hp : Sum.inl p ∈ S
      · exact ⟨z,self_mem_cube _ _,fixed hp (fun ne => (ne shut).elim)⟩
      obtain ⟨j,other⟩ := escape p
      refine ⟨Function.update z (.inl p) j,
        fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu hp) _ _,?_⟩
      rintro ⟨i,edge,violation⟩
      change π i p = h at edge
      have diff : j ≠ i := fun eq => other (eq.symm ▸ edge.trans shut)
      simpa [Violates,edge,shut,diff] using violation
    have safeEqual (w : D ⊕ D → A) (eq : w (.inl p) = w (.inr h)) :
        ¬pairBad π h₀ w (p,h) := by
      rintro ⟨i,edge,violation⟩
      change π i p = h at edge
      simpa [Violates,edge,shut,eq] using violation
    by_cases hp : Sum.inl p ∈ S
    · by_cases hh : Sum.inr h ∈ S
      · exact ⟨z,self_mem_cube _ _,fixed hp (fun _ => hh)⟩
      exact ⟨Function.update z (.inr h) (z (.inl p)),
        fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu hh) _ _,safeEqual _ (by simp)⟩
    exact ⟨Function.update z (.inl p) (z (.inr h)),
      fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu hp) _ _,safeEqual _ (by simp)⟩

/-- Answering one question implies an exit from every pigeon to an open hole. -/
theorem escape_of_one {D : Type} {π : A → Equiv.Perm D} {h₀ : D}
    (H : Liar (Violates π h₀) k) (pos : 1 ≤ k) (p : D) : ∃ i, π i p ≠ h₀ := by
  have small : #({Sum.inl p} : Finset (D ⊕ D)) ≤ k := by simpa using pos
  obtain ⟨z,_,held⟩ := H.answer {Sum.inl p} (H.start 0) (empty_subset _) small
  refine ⟨z (.inl p),?_⟩
  intro closed
  obtain ⟨w,eq,safe⟩ := H.not_caught (p,z (.inl p)) held small
  apply safe
  simp [Violates,closed,eq (.inl p) (mem_singleton_self _)]

/-- Even if only the pair of endpoints is fixed and the color may depend on
both vectors, the original k answers suffice whenever k is positive. -/
theorem no_pair_labels {D : Type} {π : A → Equiv.Perm D} {h₀ : D}
    (H : Liar (Violates π h₀) k) (pos : 1 ≤ k) {circuit : MonotoneCircuit ι}
    (L : Labeling (pairBad π h₀) k circuit) : False :=
  no_labels (pairStrategy H (escape_of_one H pos)) L

#print axioms no_pair_labels
#print axioms escape_of_one
#print axioms trim
#print axioms pairStrategy
#print axioms Live.reverse
#print axioms Live.descend
#print axioms Live.stop
#print axioms no_labels
end TightWalk
end MonotoneMatching
