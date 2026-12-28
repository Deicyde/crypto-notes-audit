import Switch

/-! Compile an ordinary resolution derivation with a shared preamble.
Every line below uses the original clause, weakening or resolution rule. -/
namespace Signs174
open ProofSystems Resolution
variable {V I : Type} {F P : CNF V}

theorem enter {C : Clause V} (p : Derivation (Infers F) P) (mem : C ∈ F) :
    Derivation (Infers F) (C :: P) := p.cons (.clause mem (.refl _)) (by simp)

theorem pivot {v : V} {b : Bool} {A B C : Clause V}
    (p : Derivation (Infers F) P) (ha : A ∈ P) (hb : B ∈ P)
    (a : A ⊆ (v,b) :: C) (e : B ⊆ (v,!b) :: C) :
    Derivation (Infers F) (C :: P) := by
  cases b
  · exact p.cons (.resolve v e a) (by simp [List.cons_subset,ha,hb])
  · exact p.cons (.resolve v a e) (by simp [List.cons_subset,ha,hb])

theorem start (z u : V) (h : lock z u ⊆ F) :
    ∃ P, Derivation (Infers F) P ∧ P.length = 3 ∧ [(z,false)] ∈ P := by
  have a := enter (.nil : Derivation (Infers F) []) (h (by
    show [(z,false),(u,true)] ∈ lock z u
    simp [lock]))
  have e := enter a (h (by
    show [(z,false),(u,false)] ∈ lock z u
    simp [lock]))
  have t := pivot (v := u) (b := true) (C := [(z,false)]) e
    (A := [(z,false),(u,true)]) (B := [(z,false),(u,false)]) (by simp) (by simp)
    (by simp [List.cons_subset]) (by simp [List.cons_subset])
  exact ⟨_,t,rfl,by simp⟩

theorem add_pin (z x y : V) (b : Bool) (h : pin z x y b ⊆ F)
    (p : Derivation (Infers F) P) (hz : [(z,false)] ∈ P) :
    ∃ Q, Derivation (Infers F) Q ∧ Q.length = P.length + 4 ∧ P ⊆ Q ∧ [(x,b)] ∈ Q := by
  have g : [(x,b),(y,!b),(z,true)] ∈ F := h (by simp [pin])
  have d := pivot (v := z) (b := true) (C := [(x,b),(y,!b)]) (enter p g)
    (A := [(x,b),(y,!b),(z,true)]) (B := [(z,false)]) (by simp) (by simp [hz])
    (by simp [List.cons_subset]) (by simp [List.cons_subset])
  have same : [(x,b),(y,b)] ∈ F := h (by cases b <;> simp [pin])
  have t := pivot (v := y) (b := b) (C := [(x,b)]) (enter d same)
    (A := [(x,b),(y,b)]) (B := [(x,b),(y,!b)]) (by simp) (by simp)
    (by simp [List.cons_subset]) (by simp [List.cons_subset])
  exact ⟨_,t,rfl,fun _ m => by simp [m],by simp⟩

variable (z u : V) (x y : I → V) (J : List I) (D : CNF V) (R : List (Row I V)) (b : I → Bool)

theorem pins (h : ∀ i ∈ J, pin z (x i) (y i) (b i) ⊆ F)
    (p : Derivation (Infers F) P) (hz : [(z,false)] ∈ P) :
    ∃ Q, Derivation (Infers F) Q ∧ Q.length = P.length + 4*J.length ∧ P ⊆ Q ∧
      ∀ i ∈ J, [(x i,b i)] ∈ Q := by
  induction J with
  | nil => exact ⟨P,p,by simp,.refl _,by simp⟩
  | cons i is ih =>
    obtain ⟨Q,d,l,m,w⟩ := ih (fun j hj => h j (by simp [hj]))
    obtain ⟨Q',d',l',m',w'⟩ := add_pin z _ _ _ (h i (by simp)) d (m hz)
    refine ⟨Q',d',by simp; omega,m.trans m',?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|r
    · exact w'
    · exact m' (w j r)

theorem add_row (r : Row I V) (h : guarded x r ⊆ F)
    (p : Derivation (Infers F) P) (hu : [(x r.1,b r.1)] ∈ P) :
    ∃ Q, Derivation (Infers F) Q ∧ Q.length = P.length + 2 ∧ P ⊆ Q ∧ r.2 (b r.1) ∈ Q := by
  have g : (x r.1,!b r.1) :: r.2 (b r.1) ∈ F := h (by cases b r.1 <;> simp [guarded])
  have t := pivot (v := x r.1) (b := b r.1) (C := r.2 (b r.1)) (enter p g)
    (A := [(x r.1,b r.1)]) (B := (x r.1,!b r.1) :: r.2 (b r.1))
    (by simp [hu]) (by simp) (by simp [List.cons_subset]) (.refl _)
  exact ⟨_,t,rfl,fun _ m => by simp [m],by simp⟩

theorem rows (h : ∀ r ∈ R, guarded x r ⊆ F) (p : Derivation (Infers F) P)
    (hu : ∀ r ∈ R, [(x r.1,b r.1)] ∈ P) :
    ∃ Q, Derivation (Infers F) Q ∧ Q.length = P.length + 2*R.length ∧ P ⊆ Q ∧
      ∀ r ∈ R, r.2 (b r.1) ∈ Q := by
  induction R with
  | nil => exact ⟨P,p,by simp,.refl _,by simp⟩
  | cons r rs ih =>
    obtain ⟨Q,d,l,m,w⟩ := ih (fun t ht => h t (by simp [ht])) (fun t ht => hu t (by simp [ht]))
    obtain ⟨Q',d',l',m',w'⟩ := add_row x b r (h r (by simp)) d (m (hu r (by simp)))
    refine ⟨Q',d',by simp; omega,m.trans m',?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|r
    · exact w'
    · exact m' (w t r)

theorem reuse {G L : CNF V} (q : Derivation (Infers F) P)
    (introductory : ∀ C ∈ G, C ∈ F ∨ C ∈ P) (oldProof : Derivation (Infers G) L) :
    Derivation (Infers F) (L ++ P) := by
  induction oldProof with
  | nil => exact q
  | @cons earlier premises C _ inf prev ih =>
    rw [List.cons_append]
    cases inf with
    | clause mem sub =>
      rcases introductory _ mem with m|m
      · exact ih.cons (.clause m sub) (by simp)
      · exact ih.cons (.weaken sub) (by simp [List.cons_subset,m])
    | weaken sub => exact ih.cons (.weaken sub) (prev.trans (List.subset_append_left _ _))
    | resolve v a e => exact ih.cons (.resolve v a e) (prev.trans (List.subset_append_left _ _))

theorem upper (used : ∀ r ∈ R, r.1 ∈ J) (L : CNF V) (q : Refutation (old D R b) L) :
    ∃ Q, Refutation (full z u x y J D R b) Q ∧
      Q.length = L.length + (3 + 4*J.length + 2*R.length) := by
  let G := full z u x y J D R b
  have init : lock z u ⊆ G := fun _ m => by simp [G,full,m]
  have data : ∀ i ∈ J, pin z (x i) (y i) (b i) ⊆ G := by
    intro i hi C hc
    have mem : C ∈ J.flatMap (fun i => pin z (x i) (y i) (b i)) := List.mem_flatMap.mpr ⟨i,hi,hc⟩
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))
  have bundle : ∀ r ∈ R, guarded x r ⊆ G :=
    fun r hr _ h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,hr,h⟩)
  obtain ⟨P,v,l,hz⟩ := start z u init
  obtain ⟨T,t,e,_,set⟩ := pins z x y J b data v hz
  obtain ⟨W,w,a,_,allRows⟩ := rows x R b bundle t (fun r hr => set _ (used r hr))
  have prep : ∀ C ∈ old D R b, C ∈ G ∨ C ∈ W := by
    intro C hc
    rcases List.mem_append.mp hc with m | m
    · exact .inl (List.mem_append_left _ (List.mem_append_right _ m))
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
      exact .inr (allRows r hr)
  exact ⟨L ++ W,⟨reuse w prep q.1,List.mem_append_left _ q.2⟩,by simp [a,e,l]⟩

#print axioms enter
#print axioms pivot
#print axioms start
#print axioms add_pin
#print axioms pins
#print axioms add_row
#print axioms rows
#print axioms reuse
#print axioms upper
end Signs174
