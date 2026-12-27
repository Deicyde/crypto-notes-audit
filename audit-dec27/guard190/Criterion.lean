import Std

/-!
Note 190. Abstract orbit criterion and projection lemmas, checked with Std only.
The line can be queried at arbitrary points (mark : D → X), for instance at
all integers or just the powers of two. No new network is constructed here.
-/

namespace Orbit190

variable {X D : Type} {T : X → X → Prop} {x y z o : X}

def PartialInjection (T : X → X → Prop) : Prop :=
  ∀ ⦃x y z w⦄, T x y → T z w → (x = z ↔ y = w)

inductive Path (T : X → X → Prop) (x : X) : X → Prop
  | refl : Path T x x
  | tail {y z : X} : Path T x y → T y z → Path T x z

def Rev (T : X → X → Prop) (x y : X) := T y x
def Adj (T : X → X → Prop) (x y : X) := T x y ∨ T y x
abbrev Conn (T : X → X → Prop) (x y : X) := Path (Adj T) x y

theorem Path.cons (e : T x y) (p : Path T y z) : Path T x z := by
  induction p with
  | refl => exact .tail .refl e
  | tail _ h ih => exact .tail ih h

theorem Path.trans (p : Path T x y) (q : Path T y z) : Path T x z := by
  induction q with
  | refl => exact p
  | tail _ h ih => exact .tail ih h

theorem Path.reverse (p : Path T x y) : Path (Rev T) y x := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact Path.cons (T := Rev T) e ih

theorem Path.mono {U : X → X → Prop} (p : Path T x y)
    (sub : ∀ a b, T a b → U a b) : Path U x y := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (sub _ _ e)

private theorem advance (inj : PartialInjection T) (p : Path T x y)
    (e : T z y) : Path T x z ∨ Path T z x := by
  cases p with
  | refl => exact .inr (.tail .refl e)
  | tail h back =>
    obtain rfl := (inj back e).mpr rfl
    exact .inl h

/-- Every change of direction cancels, unless the directed path was empty. -/
theorem component_iff (inj : PartialInjection T) :
    Conn T x y ↔ Path T x y ∨ Path T y x := by
  constructor
  · intro p
    induction p with
    | refl => exact .inl .refl
    | @tail u v _ e ih =>
      change T u v ∨ T v u at e
      rcases ih with a | b
      · rcases e with h | h
        · exact .inl (a.tail h)
        · exact advance inj a h
      · rcases e with h | h
        · have rev : PartialInjection (Rev T) := by
            intro _ _ _ _ s t
            exact (inj s t).symm
          rcases advance rev b.reverse h with q | q
          · exact .inr q.reverse
          · exact .inl q.reverse
        · exact .inr (Path.cons h b)
  · rintro (h | h)
    · exact h.mono (fun _ _ e => .inl e)
    · exact h.reverse.mono (fun _ _ e => .inr e)

/-- The exact additional condition when the desired specification is forward. -/
def Guard (T : X → X → Prop) (o : X) (mark : D → X) : Prop :=
  ∀ d, Path T (mark d) o → Path T o (mark d)

variable {mark : D → X} {test wanted : D → Prop}

theorem guard_iff (inj : PartialInjection T)
    (hit : ∀ d, test d ↔ Conn T o (mark d))
    (listed : ∀ d, Path T o (mark d) ↔ wanted d) :
    (∀ d, test d ↔ wanted d) ↔ Guard T o mark := by
  constructor
  · intro correct d p
    exact (listed d).mpr ((correct d).mp ((hit d).mpr ((component_iff inj).mpr (.inr p))))
  · intro safe d
    rw [hit d, component_iff inj, ← listed d]
    exact ⟨fun h => h.elim id (safe d), Or.inl⟩

/-- For a two-sided specification there is no need to specify a split of the hits. -/
theorem two_sided (inj : PartialInjection T)
    (hit : ∀ d, test d ↔ Conn T o (mark d))
    (listed : ∀ d, (Path T o (mark d) ∨ Path T (mark d) o) ↔ wanted d) :
    ∀ d, test d ↔ wanted d :=
  fun d => (hit d).trans ((component_iff inj).trans (listed d))

theorem guard_of_begins (begins : ∀ u, ¬ T u o) : Guard T o mark := by
  have first (u : X) (p : Path T u o) : u = o := by
    cases p with
    | refl => rfl
    | tail _ h => exact (begins _ h).elim
  intro d p
  rw [first _ p]
  exact .refl

theorem guard_of_past (inj : PartialInjection T) (past : Nat → X)
    (zero : past 0 = o) (step : ∀ n, T (past (n+1)) (past n))
    (avoid : ∀ n d, past (n+1) ≠ mark d) : Guard T o mark := by
  have allPast (u : X) (p : Path (Rev T) o u) : ∃ n, u = past n := by
    induction p with
    | refl => exact ⟨0, zero.symm⟩
    | tail _ back ih =>
      obtain ⟨n, eq⟩ := ih
      exact ⟨n+1, (inj back (step n)).mpr eq⟩
  intro d p
  obtain ⟨n, eq⟩ := allPast _ p.reverse
  cases n with
  | zero => rw [eq, zero]; exact .refl
  | succ n => exact (avoid n d eq.symm).elim

/- A strict backward hit is a nonempty path into the base. The definition
   does not require a test that the two endpoints differ. -/
def StrictBack (T : X → X → Prop) (o z : X) : Prop :=
  ∃ y, Path T z y ∧ T y o

def InfiniteForward (T : X → X → Prop) (o : X) : Prop :=
  ∀ l : List X, ∃ z, Path T o z ∧ z ∉ l

/-- An injective list of forward hits suffices. In the paper application
    use the points of coordinates 2 ^ (x i), with x an injective enumerator. -/
theorem infinite_of_sequence (s : Nat → X)
    (inj : ∀ i j, s i = s j → i = j)
    (appears : ∀ i, Path T o (s i)) : InfiniteForward T o := by
  have bound (l : List X) : ∃ n : Nat, ∀ i, s i ∈ l → i < n := by
    induction l with
    | nil => exact ⟨0, fun i h => (List.not_mem_nil h).elim⟩
    | cons u l ih =>
      obtain ⟨n, before⟩ := ih
      by_cases hu : ∃ j, s j = u
      · obtain ⟨j, hj⟩ := hu
        refine ⟨n+j+1, ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with eq | mem
        · have := inj i j (eq.trans hj.symm)
          omega
        · have := before i mem
          omega
      · refine ⟨n, ?_⟩
        intro i hi
        exact before i ((List.mem_cons.mp hi).resolve_left (fun e => hu ⟨i, e⟩))
  intro l
  obtain ⟨n, before⟩ := bound l
  exact ⟨s n, appears n, fun mem => Nat.lt_irrefl _ (before n mem)⟩

theorem component_split (inj : PartialInjection T) :
    Conn T o z ↔ Path T o z ∨ StrictBack T o z := by
  rw [component_iff inj]
  constructor
  · rintro (p | p)
    · exact .inl p
    · cases p with
      | refl => exact .inl .refl
      | tail path e => exact .inr ⟨_, path, e⟩
  · rintro (p | ⟨_, path, e⟩)
    · exact .inl p
    · exact .inr (.tail path e)

/-- A finite directed path is closed under successors away from its endpoint. -/
private theorem finite_path (inj : PartialInjection T) (p : Path T o y) :
    ∃ l : List X, o ∈ l ∧ ∀ u ∈ l, u ≠ y → ∀ v, T u v → v ∈ l := by
  induction p with
  | refl =>
    refine ⟨[o], by simp, ?_⟩
    intro u hu hne
    exact (hne (by simpa using hu)).elim
  | @tail a b _ e ih =>
    obtain ⟨l, ho, closed⟩ := ih
    refine ⟨b :: l, List.mem_cons.mpr (.inr ho), ?_⟩
    intro u hu hub v uv
    have ul := (List.mem_cons.mp hu).resolve_left hub
    by_cases ua : u = a
    · exact List.mem_cons.mpr (.inl ((inj uv e).mp ua))
    · exact List.mem_cons.mpr (.inr (closed u ul ua v uv))

theorem cycle_bounds_forward (inj : PartialInjection T) (cycle : StrictBack T o o) :
    ∃ l : List X, ∀ z, Path T o z → z ∈ l := by
  obtain ⟨y, p, e⟩ := cycle
  obtain ⟨l, ho, closed⟩ := finite_path inj p
  refine ⟨l, ?_⟩
  intro z h
  induction h with
  | refl => exact ho
  | @tail u v _ uv ih =>
    by_cases uy : u = y
    · rw [(inj uv e).mp uy]
      exact ho
    · exact closed u ih uy v uv

theorem disjoint (inj : PartialInjection T) (inf : InfiniteForward T o)
    (f : Path T o z) (b : StrictBack T o z) : False := by
  obtain ⟨y, p, e⟩ := b
  obtain ⟨l, covers⟩ := cycle_bounds_forward inj (o := o) ⟨y, f.trans p, e⟩
  obtain ⟨v, q, outside⟩ := inf l
  exact outside (covers v q)

theorem infinite_split (inj : PartialInjection T) (inf : InfiniteForward T o)
    (hit : ∀ d, test d ↔ Conn T o (mark d))
    (listed : ∀ d, Path T o (mark d) ↔ wanted d) :
    (∀ d, test d ↔ wanted d ∨ StrictBack T o (mark d)) ∧
    (∀ d, wanted d → StrictBack T o (mark d) → False) := by
  constructor
  · intro d
    rw [hit d, component_split inj, listed d]
  · exact fun d h => disjoint inj inf ((listed d).mpr h)

/-!
Abstract version of the two directions of the double-coset calculation.
For Note 190, pow j = t ^ j, K is the loop subgroup, π sends a group element
to the point obtained by acting on the base and projecting, and F u j v is
Forced u (t ^ j) v. This file assumes the relevant drawing and action laws.
It neither constructs that action nor imports the note's group theory.
-/

theorem signed_trace (walk : Int → X)
    (steps : ∀ j, T (walk j) (walk (j+1)) ∨ walk (j+1) = walk j)
    (j : Int) : Conn T (walk 0) (walk j) := by
  have positive (n : Nat) : Conn T (walk 0) (walk n) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rw [show ((n+1 : Nat) : Int) = (n : Int)+1 by omega]
      rcases steps n with step | stay
      · exact .tail ih (.inl step)
      · rw [stay]
        exact ih
  have negative (n : Nat) : Conn T (walk 0) (walk (-(n : Int))) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      have next := steps (-((n+1 : Nat) : Int))
      rw [show -((n+1 : Nat) : Int)+1 = -(n : Int) by omega] at next
      rcases next with step | stay
      · exact .tail ih (.inr step)
      · rw [← stay]
        exact ih
  cases j with
  | ofNat n => exact positive n
  | negSucc n => exact negative (n+1)

variable {G : Type} [Mul G] {K : G → Prop} {pow : Int → G} {w : G}

def InDouble (K : G → Prop) (pow : Int → G) (w : G) : Prop :=
  ∃ h, K h ∧ ∃ j, w = h * pow j

/-- Projection inclusion. No predecessor restriction or functionality is needed. -/
theorem projects (π : G → X) (start : π (pow 0) = o)
    (steps : ∀ j, T (π (pow j)) (π (pow (j+1))) ∨ π (pow (j+1)) = π (pow j))
    (loops : ∀ h, K h → ∀ j, π (h * pow j) = π (pow j))
    (mem : InDouble K pow w) : Conn T o (π w) := by
  obtain ⟨h, hk, j, rfl⟩ := mem
  rw [loops h hk j, ← start]
  exact signed_trace (fun i => π (pow i)) steps j

/-- Drawing inclusion. A backwards step contributes exponent −1. -/
theorem path_forces (F : X → Int → X → Prop)
    (zero : ∀ u, F u 0 u) (unit : ∀ u v, T u v → F u 1 v)
    (invert : ∀ u v i, F u i v → F v (-i) u)
    (concat : ∀ u v r i j, F u i v → F v j r → F u (i+j) r)
    (p : Conn T x y) : ∃ j, F x j y := by
  induction p with
  | refl => exact ⟨0, zero _⟩
  | @tail u v _ e ih =>
    obtain ⟨j, h⟩ := ih
    rcases e with step | back
    · exact ⟨j+1, concat _ _ _ _ _ h (unit _ _ step)⟩
    · exact ⟨j+(-1), concat _ _ _ _ _ h (invert _ _ _ (unit _ _ back))⟩

/-- The endpoint must be read on the base line, encoded here by 'close'.
    No orbit assumption is used to identify the group test with connectivity. -/
theorem double_iff_component (π : G → X) (start : π (pow 0) = o)
    (steps : ∀ j, T (π (pow j)) (π (pow (j+1))) ∨ π (pow (j+1)) = π (pow j))
    (loops : ∀ h, K h → ∀ j, π (h * pow j) = π (pow j))
    (F : X → Int → X → Prop)
    (zero : ∀ u, F u 0 u) (unit : ∀ u v, T u v → F u 1 v)
    (invert : ∀ u v i, F u i v → F v (-i) u)
    (concat : ∀ u v r i j, F u i v → F v j r → F u (i+j) r)
    (close : ∀ j, F (π w) j o → K (w * pow j))
    (cancel : ∀ g j, (g * pow j) * pow (-j) = g) :
    InDouble K pow w ↔ Conn T o (π w) := by
  refine ⟨projects π start steps loops, ?_⟩
  intro p
  obtain ⟨j, h⟩ := path_forces F zero unit invert concat p
  exact ⟨_, close (-j) (invert _ _ _ h), -(-j), (cancel w (-j)).symm⟩

#print axioms Path.cons
#print axioms Path.trans
#print axioms Path.reverse
#print axioms Path.mono
#print axioms advance
#print axioms finite_path
#print axioms infinite_of_sequence
#print axioms signed_trace
#print axioms projects
#print axioms path_forces
#print axioms double_iff_component
#print axioms component_split
#print axioms cycle_bounds_forward
#print axioms disjoint
#print axioms infinite_split
#print axioms component_iff
#print axioms guard_iff
#print axioms two_sided
#print axioms guard_of_begins
#print axioms guard_of_past
end Orbit190
