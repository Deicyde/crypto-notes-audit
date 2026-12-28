import Base

namespace SubgroupMembership

open Complexity Function Gadget Sum

namespace Network

/-- At least n wires, possibly more inside each passage. -/
inductive Room (N : Network) : ℕ → N.Value → Prop
  | start {u v} : N.Passes u v → Room N 0 u
  | via {u x y k n} : N.Passes u (x, k) → N.Wire x y → Room N n (y, k) → Room N (n+1) u

variable {N M : Network} {n : ℕ} {u : N.Value}

theorem Room.map (r : N.Room n u) (f : N.Line → M.Line)
    (types : ∀ l, M.ins (f l) = N.ins l ∧ M.outs (f l) = N.outs l)
    (wires : ∀ x y, N.Wire x y → M.Wire (f x.1, x.2) (f y.1, y.2)) :
    M.Room n ((f u.1.1, u.1.2),u.2) := by
  induction r with
  | start h => exact .start (h.map f types wires)
  | via h w _ ih => exact .via (h.map f types wires) (wires _ _ w) ih

theorem Room.drop (r : N.Room (n+1) u) : N.Room n u := by
  induction n generalizing u with
  | zero => cases r with | via h _ _ => exact .start h
  | succ n ih => cases r with | via h w t => exact .via h w (ih t)

def Walk (N : Network) : ℕ → N.Point → Prop
  | 0, _ => True
  | n+1, x => ∃ y, N.Step x y ∧ Walk N n y

theorem Walk.back {x y : N.Point} (r : N.Reaches x y) (w : N.Walk n y) : N.Walk n x := by
  have prev {i : ℕ} {a : N.Point} (z : N.Walk (i+1) a) : N.Walk i a := by
    induction i generalizing a with
    | zero => trivial
    | succ i ih =>
      obtain ⟨b, s, t⟩ := z
      exact ⟨b, s, ih t⟩
  induction r with
  | refl => exact w
  | tail _ s ih => exact ih (prev ⟨_, s, w⟩)

theorem Room.walk (r : N.Room n u) : ∃ x, N.inValue x = u ∧ N.Walk n x := by
  induction r with
  | start h =>
    obtain ⟨x, _, hx, _, _⟩ := h.reaches
    exact ⟨x, hx, trivial⟩
  | via h w _ ih =>
    obtain ⟨x, y, hx, hy, route⟩ := h.reaches
    obtain ⟨z, hz, wz⟩ := ih
    exact ⟨x, hx, Walk.back route ⟨z, by simpa [Step, hy, hz] using w, wz⟩⟩

end Network

namespace Gadget

variable {I O U J K : Type} {g : Gadget I U} {h : Gadget U O} {i : I} {j : U} {k m n : ℕ}

def Long (G : Gadget I O) (i : I) (k n : ℕ) := G.Room n (G.entry i, k)

theorem Long.first (r : g.Long i k n) : (g ≫ h).Long i k n :=
  Network.Room.map (M := (g ≫ h).toNetwork) r inl (fun _ => ⟨rfl,rfl⟩) fun _ _ w => .inl w

theorem Long.right {G : Gadget J K} (r : g.Long i k n) : (G.beside g).Long (inr i) k n :=
  Network.Room.map (M := (G.beside g).toNetwork) r inr (fun _ => ⟨rfl,rfl⟩) fun _ _ w => w

theorem Takes.follow (a : g.Takes i k j m) (r : h.Long j m n) : (g ≫ h).Long i k n := by
  apply Network.Room.drop
  exact Network.Room.via (Network.Passes.map (net' := (g ≫ h).toNetwork) a inl
    (fun _ => ⟨rfl,rfl⟩) fun _ _ w => .inl w) (.inr ⟨j,rfl,rfl⟩)
    (Network.Room.map (M := (g ≫ h).toNetwork) r inr (fun _ => ⟨rfl,rfl⟩) fun _ _ w => .inl w)

end Gadget

namespace Gadget
variable {g : Gadget Two Two} {e : Two} {k k' n : ℕ}

theorem Long.inside (r : g.Long e k n) : g.loop.Room n (g.entry e, k) :=
  Network.Room.map (M := g.loop.toNetwork) r id (fun _ => ⟨rfl,rfl⟩) fun _ _ => .inl

theorem Takes.more (a : g.Takes e k yes k') (r : g.loop.Room n (g.entry yes, k')) :
    g.loop.Room (n+1) (g.entry e, k) :=
  .via (Network.Passes.map (net' := g.loop.toNetwork) a id (fun _ => ⟨rfl,rfl⟩) fun _ _ => .inl)
    (.inr ⟨(),rfl,rfl⟩) r
end Gadget

namespace Layout

theorem noRun (L : Layout) (P : WhileProgram) (s : ℕ → ℕ) (none : ∀ t, ¬P.Runs s t)
    (l : List ℕ) (hl : ∀ j, l.count j = s j) (h n : ℕ) :
    (L.simulate P).Long () (L.value l h 1) n := by
  have ok : L.Avoids 1 := ⟨by simp, by simp, by simp⟩
  induction P generalizing s l h n with
  | inc i => exact (none _ .inc).elim
  | dec i => exact (none _ .dec).elim
  | seq P Q hp hq =>
    rw [simulate]
    by_cases ex : ∃ t, P.Runs s t
    · obtain ⟨t, ht⟩ := ex
      obtain ⟨l',h',hl',step⟩ := L.performs_simulate ht l h hl
      exact (step 1 ok).follow (hq t (fun _ run => none _ (.seq ht run)) l' hl' h' n)
    · exact (hp s (fun _ r => ex ⟨_,r⟩) l hl h n).first
  | loop i P hp =>
    let g := join L.spare L.history ≫ test (L.counter i) ≫ skip.beside (inc (L.counter i) ≫ L.simulate P)
    rw [simulate]
    suffices ∀ e, g.loop.Room n (g.entry e, L.value l h 1) from this no
    induction n generalizing s l h with
    | zero =>
      intro e
      obtain ⟨_,_,_,j⟩ := L.performs_join e s l h hl
      have start : (join L.spare L.history).Long e (L.value l h 1) 0 :=
        Network.Room.start (j 1 ok)
      exact (show g.Long e _ 0 from start.first).inside
    | succ n ih =>
      intro e
      have pos : s i ≠ 0 := fun z => none s (.done z)
      have restore := L.performs_inc i (update s i (s i - 1))
      rw [update_self, update_idem, Nat.sub_add_cancel (by omega), update_eq_self] at restore
      obtain ⟨l₁,h₁,m₁,j⟩ := L.performs_join e s l h hl
      obtain ⟨l₂,h₂,m₂,t⟩ := L.performs_yes pos l₁ h₁ m₁
      obtain ⟨l₃,h₃,m₃,r⟩ := restore l₂ h₂ m₂
      by_cases ex : ∃ u, P.Runs s u
      · obtain ⟨u, hu⟩ := ex
        obtain ⟨l₄,h₄,m₄,b⟩ := L.performs_simulate hu l₃ h₃ m₃
        have trip : g.Takes e (L.value l h 1) yes (L.value l₄ h₄ 1) :=
          (j 1 ok).andThen ((t 1 ok).andThen ((r 1 ok).andThen (b 1 ok)).right)
        exact trip.more (ih u (fun _ run => none _ (.again pos hu run)) l₄ m₄ h₄ yes)
      · have inner := hp s (fun _ run => ex ⟨_,run⟩) l₃ m₃ h₃ (n+1)
        have long : g.Long e (L.value l h 1) (n+1) :=
          (j 1 ok).follow ((t 1 ok).follow ((r 1 ok).follow inner).right)
        exact long.inside

end Layout

namespace Network

def Forever (N : Network) (u : N.Value) : Prop :=
  ∃ x, N.inValue x = u ∧ ∀ y, N.Reaches x y → ∃ z, N.Step y z

theorem forever_of_room {N : Network} {u : N.Value} (r : ∀ n, N.Room n u) :
    N.Forever u := by
  have inj : Injective N.inValue :=
    LeftInverse.injective (g := fun v : N.Value => (v.1.1, v.1.2 + N.ins v.1.1 * v.2))
      fun x => by simp [inValue, Int.emod_add_mul_ediv]
  obtain ⟨x, hx, _⟩ := (r 0).walk
  have all : ∀ n, N.Walk n x := by
    intro n
    obtain ⟨x', hx', walk⟩ := (r n).walk
    rwa [inj (hx.trans hx'.symm)]
  refine ⟨x, hx, fun y path => ?_⟩
  have more : ∀ n, N.Walk n y := by
    induction path with
    | refl => exact all
    | tail _ s ih =>
      intro n
      obtain ⟨z, t, hz⟩ := ih (n+1)
      rwa [(s.unique t).mp rfl]
  obtain ⟨z, s, _⟩ := more 1
  exact ⟨z, s⟩

end Network

open WhileProgram (regs)

/-- A single machine realizes both clauses, even on the empty domain.
The while program hypothesis is the interface of IsEnumerable.exists_whileProgram. -/
theorem fullEval (f : ℕ → Option ℕ) (P : WhileProgram)
    (realizes : ∀ n v, P.Runs (regs [n]) v ↔ ∃ y, f n = some y ∧ v = regs [0,y])
    {p q : Counter} (ne : p ≠ q) :
    ∃ g : Gadget Unit Unit, (∀ x y, f x = some y → g.Takes () (p ^ x) () (p ^ x * q ^ y)) ∧
      ∀ x, f x = none → g.Forever (g.entry (), ((p.val ^ x : ℕ) : ℤ)) := by
  obtain ⟨L, hp, counter, history, spare⟩ := Layout.exists_avoids ne
  subst p
  let machine := L.simulate P
  let save := copy (L.counter 1) q L.spare
  refine ⟨machine ≫ save ≫ machine.reverse, ?_, ?_⟩
  · intro x y hy
    have done := (realizes x _).mpr ⟨y, hy, rfl⟩
    obtain ⟨h, out⟩ := L.simulate_takes done
    have clean (j : ℕ) : L.Avoids (q ^ j) :=
      ⟨by simp [counter], by simp [history], by simp [spare]⟩
    have saveY := copy_takes (w := L.history ^ h) (L.spare_ne 1).symm (counter 1) spare
      (by simp [(L.history_ne 1).symm]) (by simp [L.spare_ne_history]) y
    have first := (out _ (clean 0)).congr (l := L.counter 0 ^ x)
      (l' := L.counter 1 ^ y * L.history ^ h) (by simp) (by simp)
    exact first.andThen (saveY.andThen (out _ (clean y)).reverse)
  · intro x hx
    have diverges (t) : ¬P.Runs (regs [x]) t := by simp [realizes, hx]
    apply Network.forever_of_room
    intro n
    have steps := L.noRun P (regs [x]) diverges (.replicate x 0) (by
      rintro (_ | _) <;> simp [List.count_replicate]) 0 n
    have input : L.value (.replicate x 0) 0 1 = L.counter 0 ^ x := by simp [Layout.value]
    rw [input] at steps
    exact steps.first (h := save ≫ machine.reverse)

theorem forever_not_takes {g : Gadget Unit Unit} {k z : ℕ}
    (inf : g.Forever (g.entry (), k)) (takes : g.Takes () k () z) : False := by
  have inj : Injective g.inValue :=
    LeftInverse.injective (g := fun v : g.Value => (v.1.1, v.1.2 + g.ins v.1.1 * v.2))
      fun x => by simp [Network.inValue, Int.emod_add_mul_ediv]
  obtain ⟨x, hx, more⟩ := inf
  obtain ⟨x', y, hx', hy, path⟩ := Network.Passes.reaches takes
  have same := inj (hx.trans hx'.symm)
  subst x'
  obtain ⟨t, wire, _⟩ := more y path
  rw [hy] at wire
  exact g.exit_free () _ wire

/-- The one-line skip gadget meets the defined-input condition for the
partial constant zero with zero excluded, but stops at the excluded input. -/
theorem one_sided (p q : Counter) :
    (∀ x y : ℕ, (if x = 0 then none else some 0) = some y →
      skip.Takes () (p ^ x) () (p ^ x * q ^ y)) ∧
    ¬skip.Forever (skip.entry (), ((p.val ^ 0 : ℕ) : ℤ)) := by
  constructor
  · intro x y h
    split at h
    · contradiction
    · cases h
      simpa using (skip_takes (k := p ^ x))
  · exact fun h => forever_not_takes h skip_takes

#print axioms one_sided
#print axioms Layout.noRun
#print axioms Network.forever_of_room
#print axioms fullEval

end SubgroupMembership
