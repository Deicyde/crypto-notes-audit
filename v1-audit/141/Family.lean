import Std

namespace StableWitness
abbrev D := Fin 3
structure Row (P : Type) where
  pad : P → D
  a : D
  b : D
  c : D
structure Scope (P : Type) where
  pad : P → Prop
  a : Prop
  b : Prop
  c : Prop

variable {P : Type}

def proper (T : Scope P) := ¬ ((∀ i, T.pad i) ∧ T.a ∧ T.b ∧ T.c)
def same (T : Scope P) (x y : Row P) :=
  (∀ i, T.pad i → x.pad i = y.pad i) ∧ (T.a → x.a = y.a) ∧
  (T.b → x.b = y.b) ∧ (T.c → x.c = y.c)

def solution (x : Row P) := (x.a = 2 ↔ x.b = 2)
def selected (x : Row P) :=
  solution x ∧ ((∀ i, x.pad i = 0) →
    (x.a = 0 → x.c = 0) ∧ (x.b = 0 → x.c = 1))

def u : Row P := ⟨fun _ => 0, 0, 0, 0⟩
def v : Row P := ⟨fun _ => 0, 1, 0, 0⟩
def w : Row P := ⟨fun _ => 0, 1, 0, 1⟩

def member (T : Scope P) (z : Row P) :=
  (∃ x, selected x ∧ same T x z) ∨ (¬ T.c ∧ same T u z)

theorem partial_solution {T : Scope P} {z : Row P} (hz : member T z)
    (a : T.a) (b : T.b) : solution z := by
  rcases hz with ⟨x,h,s⟩ | ⟨_,s⟩
  · unfold solution
    rw [← s.2.1 a, ← s.2.2.1 b]
    exact h.1
  · unfold solution
    rw [← s.2.1 a, ← s.2.2.1 b]
    exact Iff.rfl

theorem selected_w : selected (w : Row P) := by
  exact ⟨(by decide : (1 : D) = 2 ↔ (0 : D) = 2), fun _ =>
    ⟨fun h => ((by decide : (1 : D) ≠ 0) h).elim, fun _ => rfl⟩⟩

private theorem complete (T : Scope P) (h : proper T) (a : T.a) (c : T.c)
    (x : Row P) (ha : x.a ≠ 2) (hb : x.b = 0) (hc : x.c = 0) :
    member T x := by
  classical
  let y : Row P := ⟨fun i => if T.pad i then x.pad i else 1, x.a,
    if T.b then 0 else 1, x.c⟩
  left
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · by_cases b : T.b <;> simp [solution, y, ha, b]
  · intro zero
    have all : ∀ i, T.pad i := by
      intro i
      apply Classical.byContradiction
      intro hi
      have bad := zero i
      simp [y, hi] at bad
    have off : ¬ T.b := fun b => h ⟨all, a, b, c⟩
    exact ⟨fun _ => hc, by simp [y, off]⟩
  · exact ⟨fun i keep => by simp [y, keep], fun _ => rfl,
      fun b => by simp [y, b, hb], fun _ => rfl⟩

/-- Marginal of the signed table [u] - [v] + [w]. Either all three
    rows are supported or the negative row cancels one positive row. -/
theorem signed_support (T : Scope P) (h : proper T) :
    (member T u ∧ member T v ∧ member T w) ∨
    (same T u v ∧ member T w) ∨ (same T v w ∧ member T u) := by
  have good : member T w := .inl ⟨w, selected_w, fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  by_cases c : T.c
  · by_cases a : T.a
    · exact .inl ⟨complete T h a c u (by decide : (0 : D) ≠ 2) rfl rfl,
        complete T h a c v (by decide : (1 : D) ≠ 2) rfl rfl, good⟩
    · exact .inr (.inl ⟨⟨fun _ _ => rfl, fun ha => (a ha).elim,
        fun _ => rfl, fun _ => rfl⟩, good⟩)
  · exact .inr (.inr ⟨⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun hc => (c hc).elim⟩, .inr ⟨c, fun _ _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩⟩)

/-- A singleton selected row fixes an ordinary tuple. On any extra tuple
    [v] and [w] cancel and [u] has exactly the required restriction. -/
theorem fixing {T : Scope P} {z : Row P} (hz : member T z) :
    (∃ x, selected x ∧ same T x z) ∨ (same T v w ∧ same T u z) := by
  rcases hz with h | ⟨c, s⟩
  · exact .inl h
  · exact .inr ⟨⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun hc => (c hc).elim⟩, s⟩

def ab : Scope P := ⟨fun _ => True, True, True, False⟩
def ac : Scope P := ⟨fun _ => True, True, False, True⟩
def bc : Scope P := ⟨fun _ => True, False, True, True⟩

theorem no_extension : member (ab : Scope P) u ∧
    ¬ ∃ x : Row P, same ab u x ∧ member ac x ∧ member bc x := by
  refine ⟨.inr ⟨id, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  rintro ⟨x, eq, h, g⟩
  obtain ⟨y, hy, sy⟩ := h.resolve_right (fun hc => hc.1 True.intro)
  obtain ⟨z, hz, sz⟩ := g.resolve_right (fun hc => hc.1 True.intro)
  have yp : ∀ i, y.pad i = 0 := fun i => (sy.1 i trivial).trans (eq.1 i trivial).symm
  have zp : ∀ i, z.pad i = 0 := fun i => (sz.1 i trivial).trans (eq.1 i trivial).symm
  have yc := (hy.2 yp).1 ((sy.2.1 trivial).trans (eq.2.1 trivial).symm)
  have zc := (hz.2 zp).2 ((sz.2.2.1 trivial).trans (eq.2.2.1 trivial).symm)
  have bad : (0 : D) = 1 :=
    yc.symm.trans ((sy.2.2.2 trivial).trans ((sz.2.2.2 trivial).symm.trans zc))
  exact (by decide : (0 : D) ≠ 1) bad

#print axioms partial_solution
#print axioms signed_support
#print axioms fixing
#print axioms no_extension
end StableWitness
