namespace PrivateCoinProtocol

def Supported (S : Fin n → R → Prop) (r : Fin n → R) := ∀ i, S i (r i)

theorem extends_run (P : PrivateCoinProtocol n M R) (A : Adversary n M)
    (r : Fin n → R) (h : List M) : ∃ t, (P.run A r h).1 = h ++ t := by
  induction P generalizing h with
  | output b => exact ⟨[], by simp [run]⟩
  | message i f next ih =>
    let a := if i ∈ A.corrupted h then A.send h else f (r i)
    obtain ⟨t,e⟩ := ih a (h ++ [a])
    refine ⟨a::t, ?_⟩
    change ((next a).run A r (h ++ [a])).1 = _
    simpa only [List.append_assoc, List.singleton_append] using e

theorem first_same {A B : Adversary n M} {u v : Fin n → R}
    {h : List M} {a b : M} {P Q : PrivateCoinProtocol n M R}
    (e : P.run A u (h ++ [a]) = Q.run B v (h ++ [b])) : a = b := by
  obtain ⟨s,hs⟩ := extends_run P A u (h ++ [a])
  obtain ⟨t,ht⟩ := extends_run Q B v (h ++ [b])
  have eq := hs.symm.trans ((congrArg Prod.fst e).trans ht)
  simpa using congrArg List.head? (List.append_cancel_left (as := h)
    (show h ++ (a :: s) = h ++ (b :: t) by simpa using eq))

theorem final_contains (A : Adversary n M) (h t : List M) :
    A.corrupted h ⊆ A.corrupted (h ++ t) := by
  induction t generalizing h with
  | nil => simp
  | cons a t ih =>
    intro i hi
    simpa using ih (h ++ [a]) (A.stays_corrupted h a hi)

variable [Nonempty M]
/-- Every coordinate can use a different explanation of the same entire record.
An uncontrolled coordinate can always use the actual tape directly. -/
theorem splice (P : PrivateCoinProtocol n M R) (A : Adversary n M)
    (r u : Fin n → R) (h : List M) (y : List M × Bool)
    (actual : P.run A r h = y)
    (ok : ∀ j, (j ∉ A.corrupted y.1 ∧ u j = r j) ∨
      ∃ w, P.run .idle w h = y ∧ w j = u j) :
    P.run .idle u h = y := by
  induction P generalizing h with
  | output b => exact actual
  | message i f next ih =>
    let a := if i ∈ A.corrupted h then A.send h else f (r i)
    change (next a).run A r (h ++ [a]) = y at actual
    have peel {w : Fin n → R} (e : (message i f next).run .idle w h = y) :
        f (w i) = a ∧ (next a).run .idle w (h ++ [a]) = y := by
      simp only [run, Adversary.idle, show (∅ : Finset (Fin n)) = [] from rfl,
        List.not_mem_nil, ite_false] at e
      have eq : f (w i) = a := first_same (e.trans actual.symm)
      exact ⟨eq, by rwa [eq] at e⟩
    have send : f (u i) = a := by
      rcases ok i with ⟨free, eq⟩ | ⟨w, hw, eq⟩
      · obtain ⟨t, ht⟩ := extends_run (next a) A r (h ++ [a])
        rw [actual, List.append_assoc] at ht
        rw [ht] at free
        have hi : i ∉ A.corrupted h := fun hx => free (final_contains A h _ hx)
        simp [a,hi,eq]
      · rw [← eq]
        exact (peel hw).1
    simp only [run, Adversary.idle, show (∅ : Finset (Fin n)) = [] from rfl,
      List.not_mem_nil, ite_false, send]
    apply ih a (h ++ [a]) actual
    intro j
    rcases ok j with le | ⟨w, hw, eq⟩
    · exact .inl le
    · exact .inr ⟨w, (peel hw).2, eq⟩

variable (P : PrivateCoinProtocol n M R) (S : Fin n → R → Prop)

def Explains (y : List M × Bool) (w : Fin n → R) : Prop :=
  Supported S w ∧ P.run .idle w [] = y

def Fits (y : List M × Bool) (j : Fin n) (x : R) : Prop :=
  ∃ w, P.Explains S y w ∧ w j = x

/-- Fix one anchor for the whole record. A player keeps its original tape
    whenever that tape is consistent with the entire visible record. -/
def repair (A : Adversary n M) (y : List M × Bool) (r anchor : Fin n → R) :=
  fun j => by
    classical
    exact if j ∉ A.corrupted y.1 ∨ P.Fits S y j (r j) then r j else anchor j

theorem repaired (A : Adversary n M) {y : List M × Bool} {r anchor : Fin n → R}
    (actual : P.run A r [] = y) (rs : Supported S r) (base : P.Explains S y anchor) :
    P.Explains S y (P.repair S A y r anchor) := by
  classical
  constructor
  · intro j
    unfold repair
    split
    · exact rs j
    · exact base.1 j
  · apply splice _ A r _ _ _ actual
    intro j
    unfold repair
    split
    next good =>
      rcases good with free | ⟨w,hw,e⟩
      · exact .inl ⟨free,rfl⟩
      · exact .inr ⟨w,hw.2,e⟩
    next => exact .inr ⟨anchor,base.2,rfl⟩

theorem optimal (A : Adversary n M) {y : List M × Bool} {r anchor : Fin n → R}
    (actual : P.run A r [] = y) (rs : Supported S r) (base : P.Explains S y anchor) (j : Fin n) :
    (P.repair S A y r anchor j = r j ↔ P.Fits S y j (r j)) ∧
    (j ∉ A.corrupted y.1 → P.repair S A y r anchor j = r j) := by
  classical
  exact ⟨⟨fun e => ⟨_,P.repaired S A actual rs base,e⟩,
    fun good => by simp [repair,good]⟩, fun free => by simp [repair,free]⟩

/-- At most the final controlled coordinates need to change, and
    every other explanation changes at least those same coordinates. -/
theorem minimum_changes (A : Adversary n M) (r : Fin n → R) (rs : Supported S r)
    (y : List M × Bool) (actual : P.run A r [] = y) :
    (∃ w, P.Explains S y w) ↔
    ∃ u, P.Explains S y u ∧
      ∀ i, u i ≠ r i → i ∈ A.corrupted y.1 ∧ ∀ w, P.Explains S y w → w i ≠ r i := by
  constructor
  · rintro ⟨anchor,h⟩
    refine ⟨_, P.repaired S A actual rs h, fun i changed => ?_⟩
    have spec := P.optimal S A actual rs h i
    exact ⟨Classical.byContradiction fun free => changed (spec.2 free),
      fun w hw eq => changed (spec.1.mpr ⟨w,hw,eq⟩)⟩
  · rintro ⟨u,hu,_⟩
    exact ⟨u,hu⟩

/-- Supported honest edges, defined using complete honest records at the root. -/
def Edge (h : List M) (a : M) : Prop :=
  ∃ w t, Supported S w ∧ (P.run .idle w []).1 = (h ++ [a]) ++ t

/-- Extend the message table even on branches never reached with this table.
    This operation leaves all controlled sets unchanged. -/
def complete (A : Adversary n M) : Adversary n M where
  corrupted := A.corrupted
  stays_corrupted := A.stays_corrupted
  send h := by
    classical
    exact if P.Edge S h (A.send h) then A.send h
      else if e : ∃ a, P.Edge S h a then Classical.choose e else A.send h

theorem complete_sets (A : Adversary n M) (h : List M) :
    (P.complete S A).corrupted h = A.corrupted h := rfl

theorem complete_edges (A : Adversary n M) (h : List M) (child : ∃ a, P.Edge S h a) :
    P.Edge S h ((P.complete S A).send h) := by
  classical
  by_cases e : P.Edge S h (A.send h)
  · simp only [complete, e, ite_true]
  · simpa only [complete,e,ite_false,child,dite_true] using Classical.choose_spec child

theorem preserve (A : Adversary n M) (Q : PrivateCoinProtocol n M R) (r : Fin n → R)
    (h : List M) (y : List M × Bool) (actual : Q.run A r h = y)
    (valid : ∃ w, P.Explains S y w) :
    Q.run (P.complete S A) r h = y := by
  classical
  induction Q generalizing h with
  | output b => exact actual
  | message i f next ih =>
    let a := if i ∈ A.corrupted h then A.send h else f (r i)
    change (next a).run A r (h ++ [a]) = y at actual
    obtain ⟨t,ht⟩ := extends_run (next a) A r (h ++ [a])
    rw [actual] at ht
    obtain ⟨w,hw,eh⟩ := valid
    have edge : P.Edge S h a := ⟨w,t,hw,by rw [eh,ht]⟩
    have same : (if i ∈ (P.complete S A).corrupted h then (P.complete S A).send h
          else f (r i)) = a := by
      by_cases hit : i ∈ A.corrupted h
      · have legal : P.Edge S h (A.send h) := by simpa [a,hit] using edge
        simp [a,hit,complete,legal]
      · simp [a,hit,complete_sets]
    simp only [run,same]
    exact ih a _ actual

theorem complete_records (A : Adversary n M)
    (accepted : ∀ r, Supported S r → ∃ w, P.Explains S (P.run A r []) w) :
    (∀ h, (P.complete S A).corrupted h = A.corrupted h) ∧
    (∀ h, (∃ a, P.Edge S h a) → P.Edge S h ((P.complete S A).send h)) ∧
    (∀ r, Supported S r → P.run (P.complete S A) r [] = P.run A r []) :=
  ⟨P.complete_sets S A, P.complete_edges S A,
   fun r hr => P.preserve S A P r [] _ rfl (accepted r hr)⟩

#print axioms extends_run
#print axioms first_same
#print axioms final_contains
#print axioms splice
#print axioms repaired
#print axioms optimal
#print axioms minimum_changes
#print axioms complete_sets
#print axioms complete_edges
#print axioms preserve
#print axioms complete_records
end PrivateCoinProtocol
