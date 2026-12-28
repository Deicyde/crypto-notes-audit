import Std

/-! Finite signed-edge bound for parity agreement. Coordinates are read
    from the head of a list. Each edge is listed once, from zero to one.
    Each gate can orient all coordinates independently. -/
namespace Signed147

abbrev X := List Bool
abbrev Mark := X → X → Bool

def val (b : Bool) : Int := if b then 1 else 0

def vertices : Nat → (X → Int) → Int
  | 0, f => f []
  | n+1, f => vertices n (fun x => f (false :: x)) + vertices n (fun x => f (true :: x))

def edges : Nat → (X → X → Int) → Int
  | 0, _ => 0
  | n+1, f => edges n (fun x y => f (false :: x) (false :: y)) +
    edges n (fun x y => f (true :: x) (true :: y)) +
    vertices n (fun x => f (false :: x) (true :: x))

inductive Edge : X → X → Prop
  | flip (x : X) : Edge (false :: x) (true :: x)
  | keep {x y : X} (b : Bool) : Edge x y → Edge (b :: x) (b :: y)

theorem vmono (n : Nat) (f g : X → Int) (h : ∀ x, f x ≤ g x) :
    vertices n f ≤ vertices n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    simp only [vertices]
    exact Int.add_le_add (ih _ _ (fun x => h (false :: x))) (ih _ _ (fun x => h (true :: x)))

theorem vadd (n : Nat) (f g : X → Int) :
    vertices n (fun x => f x + g x) = vertices n f + vertices n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [vertices]
    rw [ih (fun x => f (false :: x)) (fun x => g (false :: x)),
      ih (fun x => f (true :: x)) (fun x => g (true :: x))]
    omega

theorem vsub (n : Nat) (f g : X → Int) :
    vertices n (fun x => f x - g x) = vertices n f - vertices n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [vertices]
    rw [ih (fun x => f (false :: x)) (fun x => g (false :: x)),
      ih (fun x => f (true :: x)) (fun x => g (true :: x))]
    omega

theorem emono (n : Nat) (f g : X → X → Int) (h : ∀ x y, Edge x y → f x y ≤ g x y) :
    edges n f ≤ edges n g := by
  induction n generalizing f g with
  | zero => exact Int.le_refl _
  | succ n ih =>
    simp only [edges]
    exact Int.add_le_add (Int.add_le_add
      (ih _ _ (fun _ _ e => h _ _ (.keep false e)))
      (ih _ _ (fun _ _ e => h _ _ (.keep true e))))
      (vmono _ _ _ (fun x => h _ _ (.flip x)))

theorem eadd (n : Nat) (f g : X → X → Int) :
    edges n (fun x y => f x y + g x y) = edges n f + edges n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [edges]
    rw [ih (fun x y => f (false :: x) (false :: y)) (fun x y => g (false :: x) (false :: y)),
      ih (fun x y => f (true :: x) (true :: y)) (fun x y => g (true :: x) (true :: y)),
      vadd n (fun x => f (false :: x) (true :: x)) (fun x => g (false :: x) (true :: x))]
    omega

/-- Missing mask positions default to a positive coefficient. -/
def pos (m : X) := m.headD true

def direction (m : X) : X → X → Bool
  | a :: x, b :: y => if a = b then direction m.tail x y else pos m
  | _, _ => true

def signed (m : X) (g : X → Bool) (x y : X) : Int :=
  if direction m x y then val (g y) - val (g x) else val (g x) - val (g y)

def flux (n : Nat) (m : X) (g : X → Bool) : Int := edges n (signed m g)

def mass (n : Nat) (g : X → Bool) : Int := vertices n (fun x => val (g x))

def sub (g : X → Bool) (b : Bool) (x : X) := g (b :: x)

theorem flux_step (n : Nat) (m : X) (g : X → Bool) :
    flux (n+1) m g =
    flux n m.tail (sub g (pos m)) + flux n m.tail (sub g (!pos m)) +
    (mass n (sub g (pos m)) - mass n (sub g (!pos m))) := by
  unfold flux mass signed sub
  rw [edges]
  cases h : pos m <;> simp only [direction, h, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
    Bool.not_false] <;>
    rw [vsub n (fun x => val (g (_ :: x))) (fun x => val (g (_ :: x)))] <;> omega

theorem mass_step (n : Nat) (m : X) (g : X → Bool) :
    mass (n+1) g = mass n (sub g (pos m)) + mass n (sub g (!pos m)) := by
  unfold mass sub
  rw [vertices]
  cases pos m <;> simp only [Bool.not_true, Bool.not_false] <;> omega

def score (m : X) : X → Int
  | [] => 0
  | b :: x => score m.tail x + val (b == pos m)

def majority (m : X) (k : Int) (x : X) := decide (k < score m x)

theorem sub_pos (m : X) (k : Int) :
    sub (majority m k) (pos m) = majority m.tail (k-1) := by
  funext x
  simp [sub, majority, score, val]
  omega

theorem sub_neg (m : X) (k : Int) :
    sub (majority m k) (!pos m) = majority m.tail k := by
  funext x
  cases h : pos m <;> simp [sub, majority, score, val, h]

/-- A linear penalty lets the maximization separate across the halves
    of the cube. The desired signed sum uses t = 0. -/
def objective (n : Nat) (m : X) (g : X → Bool) (t : Int) := flux n m g + t * mass n g

theorem objective_step (n : Nat) (m : X) (g : X → Bool) (t : Int) :
    objective (n+1) m g t =
    objective n m.tail (sub g (pos m)) (t+1) +
    objective n m.tail (sub g (!pos m)) (t-1) := by
  unfold objective
  rw [flux_step, mass_step n m g, Int.add_mul, Int.sub_mul, Int.one_mul, Int.one_mul, Int.mul_add]
  omega

theorem best (n : Nat) (m : X) (g : X → Bool) (t k : Int)
    (h : 0 ≤ (n : Int) - 2*k - t) (h' : (n : Int) - 2*k - t ≤ 1) :
    objective n m g t ≤ objective n m (majority m k) t := by
  induction n generalizing m g t k with
  | zero =>
    by_cases e : k < 0 <;> cases h0 : g [] <;>
      simp [objective, flux, edges, mass, vertices, majority, score, val, e, h0] <;> omega
  | succ n ih =>
    rw [objective_step, objective_step, sub_pos, sub_neg]
    exact Int.add_le_add (ih _ _ _ _ (by omega) (by omega)) (ih _ _ _ _ (by omega) (by omega))

/-- Pascal's recursion with zero extension to negative indices. -/
def choose : Nat → Int → Int
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => choose n (k-1) + choose n k

theorem consecutive (n : Nat) (m : X) (k : Int) :
    mass n (majority m (k-1)) - mass n (majority m k) = choose n k := by
  induction n generalizing m k with
  | zero =>
    by_cases a : k - 1 < 0 <;> by_cases b : k < 0 <;> by_cases c : k = 0 <;>
      simp [mass, vertices, majority, score, val, choose, a, b, c] <;> omega
  | succ n ih =>
    rw [mass_step n m, mass_step n m (majority m k), sub_pos, sub_neg, sub_pos, sub_neg, choose]
    have := ih m.tail k
    have := ih m.tail (k-1)
    omega

theorem major_flux (n : Nat) (m : X) (k : Int) :
    flux (n+1) m (majority m k) = ((n : Int)+1) * choose n k := by
  induction n generalizing m k with
  | zero =>
    rw [flux_step, sub_pos, sub_neg, consecutive]
    simp [flux, edges]
  | succ n ih =>
    rw [flux_step, sub_pos, sub_neg, consecutive, ih, ih, choose, ← Int.mul_add]
    rw [Int.natCast_succ, Int.add_mul ((n : Int)+1) 1, Int.one_mul]

def peak (n : Nat) : Int := (n : Int) * choose (n-1) ((↑n : Int) / 2)

theorem flux_bound (n : Nat) (m : X) (g : X → Bool) : flux n m g ≤ peak n := by
  cases n with
  | zero => simp [flux, edges, peak]
  | succ n =>
    have h := best (n+1) m g 0 (↑(n+1) / 2) (by omega) (by omega)
    simpa [objective, major_flux, peak] using h

/-- If no earlier gate changes, the current gate can only change in
    its preferred direction. The mask is local to this gate. -/
structure Gate (prev : Mark) where
  output : X → Bool
  mask : X
  positive : ∀ x y, Edge x y → prev x y = false → 0 ≤ signed mask output x y

def count (n : Nat) (p : Mark) : Int := edges n (fun x y => val (p x y))

def expose (p : Mark) : List (Gate p) → Mark
  | [] => p
  | g :: gs => fun x y => (g.output x != g.output y) || expose p gs x y

theorem keep_old (p : Mark) (gs : List (Gate p)) (x y : X) (h : p x y = true) :
    expose p gs x y = true := by
  induction gs with
  | nil => exact h
  | cons g gs ih => simp [expose, ih]

theorem one_edge (p : Mark) (g : Gate p) (gs : List (Gate p)) (x y : X) (e : Edge x y) :
    val (expose p (g :: gs) x y) ≤
      val (expose p gs x y) + (signed g.mask g.output x y + val (p x y)) := by
  have a := g.positive x y e
  have b := keep_old p gs x y
  cases hp : p x y <;> cases hg : expose p gs x y <;> cases h₁ : g.output x <;>
    cases h₂ : g.output y <;> cases hd : direction g.mask x y <;>
    simp [signed, val, expose, hp, hg, h₁, h₂, hd] at a b ⊢

theorem one_more (n : Nat) (p : Mark) (g : Gate p) (gs : List (Gate p)) :
    count n (expose p (g :: gs)) ≤ count n (expose p gs) + (peak n + count n p) := by
  have h := emono n _ _ (one_edge p g gs)
  rw [eadd n (fun x y => val (expose p gs x y)) (fun x y => signed g.mask g.output x y + val (p x y)),
      eadd n (signed g.mask g.output) (fun x y => val (p x y))] at h
  exact Int.le_trans h (Int.add_le_add (Int.le_refl _)
    (Int.add_le_add (flux_bound n g.mask g.output) (Int.le_refl _)))

theorem layer (n : Nat) (p : Mark) (gs : List (Gate p)) :
    count n (expose p gs) + peak n ≤ (gs.length + 1 : Int) * (count n p + peak n) := by
  induction gs with
  | nil => simp [expose]
  | cons g gs ih =>
    have h := one_more n p g gs
    rw [List.length_cons, Int.natCast_succ, Int.add_mul ((gs.length : Int)+1) 1, Int.one_mul]
    omega

inductive Layers : List Nat → Mark → Prop
  | start : Layers [] (fun _ _ => false)
  | next {ws : List Nat} {p : Mark} (earlier : Layers ws p) (gs : List (Gate p)) :
      Layers (gs.length :: ws) (expose p gs)

def capacity : List Nat → Int
  | [] => 1
  | w :: ws => ((w : Int)+1) * capacity ws

theorem zero_edges (n : Nat) : count n (fun _ _ => false) = 0 := by
  have z : ∀ t, vertices t (fun _ => 0) = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [vertices, ih]
  simp only [count, val, Bool.false_eq_true, ↓reduceIte]
  induction n with
  | zero => rfl
  | succ n ih => simp [edges, ih, z]

theorem cut_bound (n : Nat) {ws : List Nat} {p : Mark} (ls : Layers ws p) :
    count n p + peak n ≤ capacity ws * peak n := by
  induction ls with
  | start => simp [zero_edges, capacity]
  | @next ws p earlier gs ih =>
    rw [capacity, Int.mul_assoc]
    exact Int.le_trans (layer n p gs)
      (Int.mul_le_mul_of_nonneg_left ih (by omega))

def parity : X → Bool
  | [] => false
  | b :: x => b ^^ parity x

theorem opposite (x y : X) (e : Edge x y) : parity x ≠ parity y := by
  induction e with
  | flip x => simp [parity]
  | keep b _ ih => cases b <;> simp [parity, ih]

theorem incidence (n : Nat) (f : X → Int) :
    edges n (fun x y => f x + f y) = (n : Int) * vertices n f := by
  induction n generalizing f with
  | zero => simp [edges]
  | succ n ih =>
    rw [edges, ih (fun x => f (false :: x)), ih (fun x => f (true :: x)),
      vadd n (fun x => f (false :: x)) (fun x => f (true :: x)),
      vertices, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.mul_add]

theorem cube_size (n : Nat) : vertices n (fun _ => 1) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vertices, ih, Int.pow_succ] <;> omega

def right (f : X → Bool) (x : X) : Int := val (f x == parity x)

def gain (f : X → Bool) (x : X) : Int := right f x + right f x - 1

theorem gain_sum (n : Nat) (f : X → Bool) :
    vertices n (gain f) = 2 * vertices n (right f) - 2^n := by
  unfold gain
  rw [vsub n (fun x => right f x + right f x) (fun _ => 1), vadd, cube_size]
  omega

/-- A preserved edge has exactly one correct endpoint. A changed edge
    has at most two. The final output's changes must all be exposed. -/
theorem agreement (n : Nat) {ws : List Nat} {p : Mark} (ls : Layers ws p) (f : X → Bool)
    (included : ∀ x y, Edge x y → p x y = false → f x = f y) :
    (n : Int) * (2 * vertices n (right f) - 2^n) ≤ 2 * ((capacity ws - 1) * peak n) := by
  have h : ∀ x y, Edge x y → gain f x + gain f y ≤ val (p x y) + val (p x y) := by
    intro x y e
    have a := opposite x y e
    have b := included x y e
    cases hx : parity x <;> cases hy : parity y <;> cases hp : p x y <;>
      cases h₁ : f x <;> cases h₂ : f y <;>
      simp [gain, right, val, hx, hy, hp, h₁, h₂] at a b ⊢
  have h' := emono n _ _ h
  rw [incidence, gain_sum, eadd n (fun x y => val (p x y)) (fun x y => val (p x y))] at h'
  have hc := cut_bound n ls
  unfold count at hc
  rw [Int.sub_mul, Int.one_mul]
  omega

#print axioms best
#print axioms major_flux
#print axioms flux_bound
#print axioms one_more
#print axioms layer
#print axioms cut_bound
#print axioms incidence
#print axioms agreement

end Signed147
