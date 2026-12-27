namespace PrivateCoinProtocol
variable [Nonempty M]

/-- Predicate on the support of each individual tape after observing a message. -/
def cut (X : Fin n → R → Prop) (i : Fin n) (f : R → M) (a : M) (j : Fin n) (v : R) :=
  X j v ∧ (j = i → f v = a)

def Populated (X : Fin n → R → Prop) := ∀ i, ∃ v, X i v

omit [Nonempty M] in
theorem supported_cut (X : Fin n → R → Prop) (i : Fin n) (f : R → M) (a : M) (w : Fin n → R) :
    Supported (cut X i f a) w ↔ Supported X w ∧ f (w i) = a :=
  ⟨fun h => ⟨fun j => (h j).1, (h i).2 rfl⟩,
   fun ⟨h, e⟩ j => ⟨h j, by rintro rfl; exact e⟩⟩

omit [Nonempty M] in
theorem populated_cut {X : Fin n → R → Prop} {i : Fin n} {f : R → M} {a : M}
    (pop : Populated X) (possible : ∃ v, X i v ∧ f v = a) : Populated (cut X i f a) := by
  intro j
  by_cases e : j = i
  · subst j
    obtain ⟨v, h, eq⟩ := possible
    exact ⟨v,h,fun _ => eq⟩
  · obtain ⟨v,h⟩ := pop j
    exact ⟨v,h,fun eq => False.elim (e eq)⟩

/-- Support projection of memoryless. Values outside the support
    never enter the recursive clauses of Allows. -/
def collapse : PrivateCoinProtocol n M R → (Fin n → R → Prop) → Protocol n M
  | output b, _ => .output b
  | message i f next, X => .message i ⟨⟨fun a => ∃ v, X i v ∧ f v = a⟩⟩
      fun a => collapse (next a) (cut X i f a)

variable (P : PrivateCoinProtocol n M R) (S : Fin n → R → Prop)

def Match (Q : PrivateCoinProtocol n M R) (X : Fin n → R → Prop) (h : List M) :=
  ∀ w t b, (Supported S w ∧ P.run .idle w [] = (h ++ t,b)) ↔
    (Supported X w ∧ Q.run .idle w h = (h ++ t,b))

theorem root_match : P.Match S P S [] := fun _ _ _ => Iff.rfl

theorem match_child {i : Fin n} {f : R → M} {next : M → PrivateCoinProtocol n M R}
    {X : Fin n → R → Prop} {h : List M}
    (e : P.Match S (message i f next) X h) (a : M) :
    P.Match S (next a) (cut X i f a) (h ++ [a]) := by
  intro w t b
  rw [List.append_assoc, e, supported_cut]
  simp only [run, Adversary.idle, show (∅ : Finset (Fin n)) = [] from rfl,
    List.not_mem_nil, ite_false]
  constructor
  · rintro ⟨hw,he⟩
    obtain ⟨u,hu⟩ := extends_run (next (f (w i))) (.idle) w (h ++ [f (w i)])
    have aux := (congrArg Prod.fst he).symm.trans hu
    have first : f (w i) = a := by
      have same : h ++ a::t = h ++ f (w i)::u := by simpa using aux
      simpa using congrArg List.head? (List.append_cancel_left (as := h) same.symm)
    exact ⟨⟨hw,first⟩,by rwa [first] at he⟩
  · rintro ⟨⟨hw,first⟩,he⟩
    exact ⟨hw,by rw [first]; exact he⟩

theorem edge_iff {i : Fin n} {f : R → M} {next : M → PrivateCoinProtocol n M R}
    {X : Fin n → R → Prop} {h : List M}
    (e : P.Match S (message i f next) X h) (pop : Populated X) (a : M) :
    P.Edge S h a ↔ ∃ v, X i v ∧ f v = a := by
  have child := P.match_child S e a
  constructor
  · rintro ⟨w,t,hw,ht⟩
    have whole : P.run .idle w [] = ((h ++ [a]) ++ t,(P.run .idle w []).2) :=
      Prod.ext ht rfl
    obtain ⟨hs,_⟩ := (child w t _).mp ⟨hw,whole⟩
    exact ⟨w i, (hs i).1,(hs i).2 rfl⟩
  · intro possible
    have ok := populated_cut pop possible
    let w := fun j => Classical.choose (ok j)
    have hw : Supported (cut X i f a) w := fun j => Classical.choose_spec (ok j)
    obtain ⟨t,ht⟩ := extends_run (next a) (.idle) w (h ++ [a])
    obtain ⟨hs,he⟩ := (child w t (((next a).run .idle w (h ++ [a])).2)).mpr
      ⟨hw,Prod.ext ht rfl⟩
    exact ⟨w,t,hs,congrArg Prod.fst he⟩

theorem complete_allows_at (A : Adversary n M)
    (Q : PrivateCoinProtocol n M R) (X : Fin n → R → Prop) (h : List M)
    (e : P.Match S Q X h) (pop : Populated X) :
    (Q.collapse X).Allows (P.complete S A) h := by
  induction Q generalizing X h with
  | output b => exact True.intro
  | message i f next ih =>
    rw [collapse, Protocol.Allows]
    constructor
    · intro _
      apply (P.edge_iff S e pop _).mp
      obtain ⟨x,hx⟩ := pop i
      exact P.complete_edges S A h ⟨f x, (P.edge_iff S e pop _).mpr ⟨x,hx,rfl⟩⟩
    · intro a ha
      exact ih a _ _ (P.match_child S e a) (populated_cut pop ha)

theorem explanation (A : Adversary n M) (r : Fin n → R) (h : List M)
    (pop : Populated S) (rs : ∀ j ∉ A.corrupted h, S j (r j))
    (legal : (P.collapse S).Allows A h) :
    ∃ w, Supported S w ∧ P.run .idle w h = P.run A r h := by
  induction P generalizing S h with
  | output b =>
    exact ⟨fun j => Classical.choose (pop j), fun j => Classical.choose_spec (pop j), rfl⟩
  | message i f next ih =>
    let a := if i ∈ A.corrupted h then A.send h else f (r i)
    rw [collapse, Protocol.Allows] at legal
    have edge : ∃ v, S i v ∧ f v = a := by
      by_cases hi : i ∈ A.corrupted h
      · change ∃ v, S i v ∧ f v = _
        rw [show a = A.send h by simp [a,hi]]
        exact legal.1 hi
      · exact ⟨r i,rs i hi,by simp [a,hi]⟩
    have rs' (j : Fin n) (hj : j ∉ A.corrupted (h ++ [a])) : cut S i f a j (r j) := by
      have old : j ∉ A.corrupted h := fun hit => hj (A.stays_corrupted h a hit)
      exact ⟨rs j old, by rintro rfl; simp [a,old]⟩
    obtain ⟨w, hw, eq⟩ := ih a _ _ (populated_cut pop edge) rs' (legal.2 a edge)
    obtain ⟨hs,he⟩ := (supported_cut _ _ _ _ _).mp hw
    refine ⟨w,hs,?_⟩
    simp only [run, Adversary.idle, show (∅ : Finset (Fin n)) = [] from rfl,
      List.not_mem_nil, ite_false, he]
    exact eq

theorem equivalent (A : Adversary n M) (pop : Populated S) :
    (∀ r, Supported S r → ∃ w, P.Explains S (P.run A r []) w) ↔
    ∃ B : Adversary n M,
      (∀ h, B.corrupted h = A.corrupted h) ∧ (P.collapse S).Allows B [] ∧
      ∀ r, Supported S r → P.run B r [] = P.run A r [] := by
  constructor
  · intro ok
    exact ⟨P.complete S A, P.complete_sets S A,
      P.complete_allows_at S A P S [] (P.root_match S) pop,
      fun r hr => P.preserve S A P r [] _ rfl (ok r hr)⟩
  · rintro ⟨B,_,legal,same⟩ r hr
    rw [← same r hr]
    obtain ⟨w,h,e⟩ := P.explanation S B r [] pop (fun j _ => hr j) legal
    exact ⟨w,h,e⟩

#print axioms supported_cut
#print axioms populated_cut
#print axioms root_match
#print axioms match_child
#print axioms edge_iff
#print axioms complete_allows_at
#print axioms explanation
#print axioms equivalent
end PrivateCoinProtocol

namespace Example200
open PrivateCoinProtocol

def twice : PrivateCoinProtocol 1 Bool Bool :=
  message 0 id fun _ => message 0 id fun b => output b

def allTapes : Fin 1 → Bool → Prop := fun _ _ => True

def constant : Adversary 1 Bool where
  corrupted _ := [0]
  stays_corrupted _ _ := subset_rfl
  send _ := false

theorem honest (r : Fin 1 → Bool) :
    twice.run .idle r [] = ([r 0,r 0], r 0) := by
  simp [twice,run,Adversary.idle,show (∅ : Finset (Fin 1)) = [] from rfl]

theorem observed (r : Fin 1 → Bool) :
    twice.run constant r [] = ([false,false], false) := by
  simp [twice,run,constant]

theorem possible : ∀ r, Supported allTapes r →
    ∃ w, twice.Explains allTapes (twice.run constant r []) w := by
  intro r _
  exact ⟨fun _ => false, fun _ => True.intro, by rw [honest,observed]⟩

theorem not_allowed : ¬ (twice.collapse allTapes).Allows constant [] := by
  intro h
  have step := h.2 true (show ∃ v, allTapes 0 v ∧ id v = true from ⟨true,True.intro,rfl⟩)
  have no : ∃ v, cut allTapes 0 id true 0 v ∧ id v = false :=
    step.1 (show (0 : Fin 1) ∈ constant.corrupted [true] by simp [constant])
  obtain ⟨v, hv, e⟩ := no
  exact Bool.noConfusion ((hv.2 rfl).symm.trans e)

theorem must_change (w : Fin 1 → Bool)
    (explains : twice.Explains allTapes (twice.run constant (fun _ => true) []) w) :
    w 0 = false := by
  have e := explains.2
  rw [observed,honest] at e
  exact congrArg Prod.snd e

#print axioms honest
#print axioms observed
#print axioms possible
#print axioms not_allowed
#print axioms must_change
end Example200
