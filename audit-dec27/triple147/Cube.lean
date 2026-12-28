import Blocks

namespace Triple147
inductive Axis where | a | b | c | d
  deriving DecidableEq, Repr
open Axis

structure Row where
  r : Nat
  s : Nat
  t : Nat
  u : Nat

def Row.get (z : Row) : Axis → Nat
  | a => z.r
  | b => z.s
  | c => z.t
  | d => z.u

def Row.put (z : Row) (j : Axis) (x : Nat) : Row :=
  match j with
  | a => { z with r := x }
  | b => { z with s := x }
  | c => { z with t := x }
  | d => { z with u := x }

variable {ι : Type}
abbrev Pt (ι : Type) := ι → Bool
structure Gate (ι : Type) where
  test : Pt ι → Prop
  sign : Pt ι
  mono : ∀ x y, (∀ i, x i = sign i → y i = sign i) → test x → test y

structure Layout (ι : Type) where
  part : ι → Axis
  valAt : ι → Nat → Bool

def Layout.read (L : Layout ι) (z : Row) : Pt ι :=
  fun i => L.valAt i (z.get (L.part i))

def Outside (L : Layout ι) (j : Axis) (x y : Pt ι) : Prop :=
  ∀ i, L.part i ≠ j → y i = x i

def FixedOn (L : Layout ι) (f : Gate ι) (j : Axis) (x : Pt ι) : Prop :=
  ∀ y, Outside L j x y → (f.test y ↔ f.test x)

def Wins (L : Layout ι) (f g h : Gate ι) : Prop :=
  ∃ j x, FixedOn L f j x ∧ FixedOn L g j x ∧ FixedOn L h j x

def Ends (L : Layout ι) (f : Gate ι) (lo hi : Row) : Prop :=
  ∀ i, L.valAt i (lo.get (L.part i)) = !(f.sign i) ∧ L.valAt i (hi.get (L.part i)) = f.sign i

variable {L : Layout ι} {f g h : Gate ι} {lo hi lo' hi' lo'' hi'' : Row}

theorem outside (L : Layout ι) (z : Row) (j : Axis) (x : Nat) :
    Outside L j (L.read z) (L.read (z.put j x)) := by
  intro i hj
  unfold Layout.read
  cases j <;> cases eq : L.part i <;> simp_all [Row.get,Row.put]

theorem Ends.bounds (e : Ends L f lo hi) (z : Row) (j : Axis)
    (y : Pt ι) (hy : Outside L j (L.read z) y) :
    (f.test (L.read (z.put j (lo.get j))) → f.test y) ∧
    (f.test y → f.test (L.read (z.put j (hi.get j)))) := by
  have atj (i : ι) (eq : L.part i = j) (v : Row) :
      L.read (z.put j (v.get j)) i = L.valAt i (v.get (L.part i)) := by
    unfold Layout.read
    rw [eq]
    cases j <;> rfl
  constructor
  · apply f.mono
    intro i hx
    by_cases eq : L.part i = j
    · rw [atj i eq, (e i).1] at hx
      cases hh : f.sign i <;> simp [hh] at hx
    · rw [hy i eq, ← outside L z j (lo.get j) i eq]
      exact hx
  · apply f.mono
    intro i hx
    by_cases eq : L.part i = j
    · rw [atj i eq, (e i).2]
    · rw [outside L z j (hi.get j) i eq, ← hy i eq]
      exact hx

theorem Ends.left (e : Ends L f lo hi) (z : Row) (j : Axis) :
    f.test (L.read (z.put j (lo.get j))) → f.test (L.read z) :=
  (e.bounds z j _ fun _ _ => rfl).1

theorem Ends.right (e : Ends L f lo hi) (z : Row) (j : Axis) :
    f.test (L.read z) → f.test (L.read (z.put j (hi.get j))) :=
  (e.bounds z j _ fun _ _ => rfl).2

theorem Ends.steady (e : Ends L f lo hi) (z : Row) (j : Axis)
    (no : ¬(¬f.test (L.read (z.put j (lo.get j))) ∧ f.test (L.read (z.put j (hi.get j))))) :
    FixedOn L f j (L.read z) := by
  have rev : f.test (L.read (z.put j (hi.get j))) → f.test (L.read (z.put j (lo.get j))) :=
    fun u => Classical.byContradiction fun v => no ⟨v,u⟩
  intro y hy
  obtain ⟨low,high⟩ := e.bounds z j y hy
  exact ⟨fun t => e.left z j (rev (high t)), fun t => low (rev (e.right z j t))⟩

theorem vary (no : ¬Wins L f g h)
    (ef : Ends L f lo hi) (eg : Ends L g lo' hi') (eh : Ends L h lo'' hi'') (z : Row) (j : Axis) :
    Cut (f.test (L.read (z.put j (lo.get j)))) (f.test (L.read (z.put j (hi.get j))))
        (g.test (L.read (z.put j (lo'.get j)))) (g.test (L.read (z.put j (hi'.get j))))
        (h.test (L.read (z.put j (lo''.get j)))) (h.test (L.read (z.put j (hi''.get j)))) := by
  apply Classical.byContradiction
  intro ht
  exact no ⟨j,L.read z,ef.steady z j (fun t => ht (.inl t)),
    eg.steady z j (fun t => ht (.inr (.inl t))),eh.steady z j (fun t => ht (.inr (.inr t)))⟩

def tbl (L : Layout ι) (f : Gate ι) (r s t u : Nat) := f.test (L.read ⟨r,s,t,u⟩)

theorem pairFace
    (ef : Ends L f ⟨0,1,0,0⟩ ⟨1,0,1,1⟩)
    (eg : Ends L g ⟨0,0,2,2⟩ ⟨1,1,3,3⟩)
    (eh : Ends L h ⟨0,0,4,4⟩ ⟨1,1,5,5⟩)
    : Wins L f g h := by
  apply Classical.byContradiction
  intro no
  exact pair (tbl L f) (tbl L g) (tbl L h)
    (fun s t u r => ef.left ⟨r,s,t,u⟩ .a) (fun s t u r => ef.right ⟨r,s,t,u⟩ .a)
    (fun s t u r => eg.left ⟨r,s,t,u⟩ .a) (fun s t u r => eg.right ⟨r,s,t,u⟩ .a)
    (fun s t u r => eh.left ⟨r,s,t,u⟩ .a) (fun s t u r => eh.right ⟨r,s,t,u⟩ .a)
    (fun s t u => vary no ef eg eh ⟨0,s,t,u⟩ .a)
    (fun r t u s => ef.left ⟨r,s,t,u⟩ .b) (fun r t u s => ef.right ⟨r,s,t,u⟩ .b)
    (fun r t u s => eg.left ⟨r,s,t,u⟩ .b) (fun r t u s => eg.right ⟨r,s,t,u⟩ .b)
    (fun r t u s => eh.left ⟨r,s,t,u⟩ .b) (fun r t u s => eh.right ⟨r,s,t,u⟩ .b)
    (fun r t u => vary no ef eg eh ⟨r,0,t,u⟩ .b)
    (fun r s u t => ef.left ⟨r,s,t,u⟩ .c) (fun r s u t => ef.right ⟨r,s,t,u⟩ .c)
    (fun r s u t => eg.left ⟨r,s,t,u⟩ .c) (fun r s u t => eg.right ⟨r,s,t,u⟩ .c)
    (fun r s u t => eh.left ⟨r,s,t,u⟩ .c) (fun r s u t => eh.right ⟨r,s,t,u⟩ .c)
    (fun r s u => vary no ef eg eh ⟨r,s,0,u⟩ .c)
    (fun r s t u => ef.left ⟨r,s,t,u⟩ .d) (fun r s t u => ef.right ⟨r,s,t,u⟩ .d)
    (fun r s t u => eg.left ⟨r,s,t,u⟩ .d) (fun r s t u => eg.right ⟨r,s,t,u⟩ .d)
    (fun r s t u => eh.left ⟨r,s,t,u⟩ .d) (fun r s t u => eh.right ⟨r,s,t,u⟩ .d)
    (fun r s t => vary no ef eg eh ⟨r,s,t,0⟩ .d)

theorem starFace
    (ef : Ends L f ⟨0,2,0,0⟩ ⟨1,3,1,1⟩)
    (eg : Ends L g ⟨0,0,2,0⟩ ⟨1,1,3,1⟩)
    (eh : Ends L h ⟨0,0,0,2⟩ ⟨1,1,1,3⟩)
    : Wins L f g h := by
  apply Classical.byContradiction
  intro no
  exact star (tbl L f) (tbl L g) (tbl L h)
    (fun s t u r => ef.left ⟨r,s,t,u⟩ .a) (fun s t u r => ef.right ⟨r,s,t,u⟩ .a)
    (fun s t u r => eg.left ⟨r,s,t,u⟩ .a) (fun s t u r => eg.right ⟨r,s,t,u⟩ .a)
    (fun s t u r => eh.left ⟨r,s,t,u⟩ .a) (fun s t u r => eh.right ⟨r,s,t,u⟩ .a)
    (fun s t u => vary no ef eg eh ⟨0,s,t,u⟩ .a)
    (fun r t u s => ef.left ⟨r,s,t,u⟩ .b) (fun r t u s => ef.right ⟨r,s,t,u⟩ .b)
    (fun r t u s => eg.left ⟨r,s,t,u⟩ .b) (fun r t u s => eg.right ⟨r,s,t,u⟩ .b)
    (fun r t u s => eh.left ⟨r,s,t,u⟩ .b) (fun r t u s => eh.right ⟨r,s,t,u⟩ .b)
    (fun r t u => vary no ef eg eh ⟨r,0,t,u⟩ .b)
    (fun r s u t => ef.left ⟨r,s,t,u⟩ .c) (fun r s u t => ef.right ⟨r,s,t,u⟩ .c)
    (fun r s u t => eg.left ⟨r,s,t,u⟩ .c) (fun r s u t => eg.right ⟨r,s,t,u⟩ .c)
    (fun r s u t => eh.left ⟨r,s,t,u⟩ .c) (fun r s u t => eh.right ⟨r,s,t,u⟩ .c)
    (fun r s u => vary no ef eg eh ⟨r,s,0,u⟩ .c)
    (fun r s t u => ef.left ⟨r,s,t,u⟩ .d) (fun r s t u => ef.right ⟨r,s,t,u⟩ .d)
    (fun r s t u => eg.left ⟨r,s,t,u⟩ .d) (fun r s t u => eg.right ⟨r,s,t,u⟩ .d)
    (fun r s t u => eh.left ⟨r,s,t,u⟩ .d) (fun r s t u => eh.right ⟨r,s,t,u⟩ .d)
    (fun r s t => vary no ef eg eh ⟨r,s,t,0⟩ .d)
#print axioms Ends.bounds
#print axioms vary
#print axioms pairFace
#print axioms starFace
end Triple147
