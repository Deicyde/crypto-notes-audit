import Std

/-!
A propagation bound for ring covers. This file uses only local interpolation
uniqueness and edge equalities. It does not assume a linear code, a finite
sheet set, regularity of a deck group, or the existence of a polynomial
extension for arbitrary seed data.

An x-indexed row is a function of y. A y-indexed column is a function of x.
The link at (x,y,j) runs from the column fiber to the row fiber. The latter
is at angle j+1 on A × A and at angle j elsewhere. Away from A × A we can
even omit all links except those incident to a designated B sample.
-/
namespace Audit195.Ring

def turn {n : Nat} (j : Fin n) : Fin n :=
  ⟨(j.val + 1) % n, Nat.mod_lt _ (by have := j.isLt; omega)⟩

theorem all_angles {n : Nat} [NeZero n] (P : Fin n → Prop)
    (first : P 0) (advance : ∀ j, P j → P (turn j)) : ∀ j, P j := by
  suffices ∀ i : Nat, ∀ h : i < n, P ⟨i, h⟩ from fun j => this j.val j.isLt
  intro i
  induction i with
  | zero => intro h; exact first
  | succ i ih =>
    intro h
    have hi : i < n := by omega
    have p := advance ⟨i, hi⟩ (ih hi)
    have e : turn ⟨i, hi⟩ = ⟨i+1, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
    rw [e] at p
    exact p

structure Cover (X Y S : Type) (n : Nat) where
  ax : X → Prop
  ay : Y → Prop
  available : X → Y → Prop
  link : X → Y → Fin n → S → S
  one : ∀ x y j, Function.Injective (link x y j)
  onto : ∀ x y j, Function.Surjective (link x y j)

def Separates {Z F I : Type} (code : (Z → F) → Prop) (test : I → Z) : Prop :=
  ∀ f g, code f → code g → (∀ i, f (test i) = g (test i)) → f = g

variable {X Y S F K L I J : Type} {n : Nat}

structure Samples (G : Cover X Y S n) (R : (Y → F) → Prop) (C : (X → F) → Prop)
    (K L : Type) where
  xA : K → X
  xB : K → X
  yA : L → Y
  yB : L → Y
  xA_in : ∀ i, G.ax (xA i)
  xB_in : ∀ i, ¬G.ax (xB i)
  yA_in : ∀ l, G.ay (yA l)
  yB_in : ∀ l, ¬G.ay (yB l)
  xA_sep : Separates C xA
  xB_sep : Separates C xB
  yA_sep : Separates R yA
  yB_sep : Separates R yB
  xB_avail : ∀ i y, G.available (xB i) y
  yB_avail : ∀ x l, G.available x (yB l)

structure Word (G : Cover X Y S n) (R : (Y → F) → Prop) (C : (X → F) → Prop) where
  row : X → Fin n → S → Y → F
  col : Y → Fin n → S → X → F
  rows : ∀ x j r, R (row x j r)
  cols : ∀ y j s, C (col y j s)
  straight : ∀ x y j s, G.available x y → ¬(G.ax x ∧ G.ay y) →
    col y j s x = row x j (G.link x y j s) y
  crossing : ∀ x y j s, G.ax x → G.ay y →
    col y j s x = row x (turn j) (G.link x y j s) y

variable {G : Cover X Y S n} {R : (Y → F) → Prop} {C : (X → F) → Prop}

theorem Word.ext {u v : Word G R C} (hr : u.row = v.row) (hc : u.col = v.col) :
    u = v := by
  cases u
  cases v
  simp only at hr hc
  cases hr
  cases hc
  rfl

def Agree (u v : Word G R C) (j : Fin n) : Prop :=
  (∀ x r, u.row x j r = v.row x j r) ∧ (∀ y s, u.col y j s = v.col y j s)

/-- Interpolating rows determine the B sample columns. Those determine all
rows, which in turn determine all columns using only the B sample rows. -/
theorem from_rows (T : Samples G R C K L) (u v : Word G R C) (j : Fin n)
    (xs : I → X) (sep : Separates C xs)
    (known : ∀ i r, u.row (xs i) j r = v.row (xs i) j r) : Agree u v j := by
  have bcols (l : L) (s : S) : u.col (T.yB l) j s = v.col (T.yB l) j s := by
    apply sep _ _ (u.cols _ _ _) (v.cols _ _ _)
    intro i
    have st : ¬(G.ax (xs i) ∧ G.ay (T.yB l)) := fun h => T.yB_in l h.2
    rw [u.straight _ _ _ _ (T.yB_avail _ l) st,
        v.straight _ _ _ _ (T.yB_avail _ l) st, known i]
  have rows (x : X) (r : S) : u.row x j r = v.row x j r := by
    apply T.yB_sep _ _ (u.rows _ _ _) (v.rows _ _ _)
    intro l
    obtain ⟨s, e⟩ := G.onto x (T.yB l) j r
    have st : ¬(G.ax x ∧ G.ay (T.yB l)) := fun h => T.yB_in l h.2
    rw [← e, ← u.straight x (T.yB l) j s (T.yB_avail x l) st,
             ← v.straight x (T.yB l) j s (T.yB_avail x l) st, bcols l s]
  refine ⟨rows, ?_⟩
  intro y s
  apply T.xB_sep _ _ (u.cols _ _ _) (v.cols _ _ _)
  intro i
  have st : ¬(G.ax (T.xB i) ∧ G.ay y) := fun h => T.xB_in i h.1
  rw [u.straight _ _ _ _ (T.xB_avail i y) st,
      v.straight _ _ _ _ (T.xB_avail i y) st, rows]

/-- Agreement on A sample columns now gives the A sample rows one angle later.
Each crossing uses its own surjectivity witness. -/
theorem advance (T : Samples G R C K L) (u v : Word G R C) (j : Fin n)
    (h : Agree u v j) : Agree u v (turn j) := by
  apply from_rows T u v (turn j) T.xA T.xA_sep
  intro i r
  apply T.yA_sep _ _ (u.rows _ _ _) (v.rows _ _ _)
  intro l
  obtain ⟨s, e⟩ := G.onto (T.xA i) (T.yA l) j r
  rw [← e, ← u.crossing _ _ j s (T.xA_in i) (T.yA_in l),
           ← v.crossing _ _ j s (T.xA_in i) (T.yA_in l), h.2]

variable [NeZero n]

theorem of_agree_zero (T : Samples G R C K L) (u v : Word G R C) (h : Agree u v 0) :
    u = v := by
  have a := all_angles (Agree u v) h (advance T u v)
  apply Word.ext
  · exact funext fun x => funext fun j => funext fun r => (a j).1 x r
  · exact funext fun y => funext fun j => funext fun s => (a j).2 y s

def restrictRows (xs : I → X) (ys : J → Y) (u : Word G R C) : I → J → S → F :=
  fun i l r => u.row (xs i) 0 r (ys l)

def restrictCols (xs : I → X) (ys : J → Y) (u : Word G R C) : I → J → S → F :=
  fun i l s => u.col (ys l) 0 s (xs i)

/-- The row seed need not be placed on the B sample grid. -/
theorem restrictRows_injective (T : Samples G R C K L) (xs : I → X) (ys : J → Y)
    (xSep : Separates C xs) (ySep : Separates R ys) :
    Function.Injective (restrictRows (G := G) (R := R) (C := C) xs ys) := by
  intro u v eq
  apply of_agree_zero T
  apply from_rows T u v 0 xs xSep
  intro i r
  apply ySep _ _ (u.rows _ _ _) (v.rows _ _ _)
  intro l
  exact congrFun (congrFun (congrFun eq i) l) r

/-- The column seed works independently of the choice of sheet numbering. -/
theorem restrictCols_injective (T : Samples G R C K L) (xs : I → X) (ys : J → Y)
    (xSep : Separates C xs) (ySep : Separates R ys) :
    Function.Injective (restrictCols (G := G) (R := R) (C := C) xs ys) := by
  intro u v eq
  have cols (l : J) (s : S) : u.col (ys l) 0 s = v.col (ys l) 0 s := by
    apply xSep _ _ (u.cols _ _ _) (v.cols _ _ _)
    intro i
    exact congrFun (congrFun (congrFun eq i) l) s
  apply of_agree_zero T
  apply from_rows T u v 0 T.xB T.xB_sep
  intro i r
  apply ySep _ _ (u.rows _ _ _) (v.rows _ _ _)
  intro l
  obtain ⟨s, e⟩ := G.onto (T.xB i) (ys l) 0 r
  have st : ¬(G.ax (T.xB i) ∧ G.ay (ys l)) := fun h => T.xB_in i h.1
  rw [← e, ← u.straight _ _ 0 s (T.xB_avail i (ys l)) st,
           ← v.straight _ _ 0 s (T.xB_avail i (ys l)) st, cols l s]

def seed (T : Samples G R C K L) (u : Word G R C) : K → L → S → F :=
  restrictRows T.xB T.yB u

theorem seed_injective (T : Samples G R C K L) : Function.Injective (seed T) :=
  restrictRows_injective T T.xB T.yB T.xB_sep T.yB_sep

theorem seventeen (T : Samples G R C (Fin 17) (Fin 17)) (u v : Word G R C)
    (h : ∀ i l r, u.row (T.xB i) 0 r (T.yB l) = v.row (T.xB i) 0 r (T.yB l)) :
    u = v :=
  seed_injective T (funext fun i => funext fun l => funext (h i l))

#print axioms all_angles
#print axioms from_rows
#print axioms advance
#print axioms of_agree_zero
#print axioms restrictRows_injective
#print axioms restrictCols_injective
#print axioms seed_injective
#print axioms seventeen

end Audit195.Ring
