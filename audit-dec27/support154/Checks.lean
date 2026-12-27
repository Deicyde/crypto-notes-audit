import Std

namespace FullSupport

variable {A B V : Type}

def total (xs : List A) (f : A → Nat) : Nat := (xs.map f).sum

theorem t_nil (f : A → Nat) : total [] f = 0 := rfl
theorem t_cons (a : A) (xs : List A) (f : A → Nat) :
    total (a::xs) f = f a + total xs f := rfl

theorem t_const (xs : List A) (n : Nat) : total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => rw [t_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem t_add (xs : List A) (f g : A → Nat) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [t_cons, t_cons, t_cons, ih]; omega

theorem t_mul (xs : List A) (n : Nat) (f : A → Nat) :
    total xs (fun a => n * f a) = n * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => rw [t_cons, t_cons, ih, Nat.mul_add]

theorem t_mono (xs : List A) (f g : A → Nat) (h : ∀ a, f a ≤ g a) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => rw [t_cons, t_cons]; exact Nat.add_le_add (h a) ih

theorem swap (xs : List A) (ys : List B) (f : A → B → Nat) :
    total xs (fun a => total ys (f a)) = total ys (fun b => total xs (fun a => f a b)) := by
  induction xs with
  | nil => simp only [t_nil, t_const, Nat.mul_zero]
  | cons a xs ih => simp only [t_cons, ih, t_add]

variable [DecidableEq V]

def draw (slots : List B) (v : V) (f : (V → B) → Nat) (x : V → B) : Nat :=
  total slots fun b => f (fun u => if u = v then b else x u)

def sample (slots : List B) : List V → ((V → B) → Nat) → (V → B) → Nat
  | [], f => f
  | v::vs, f => draw slots v (sample slots vs f)

theorem commute (slots : List B) (u v : V) (f : (V → B) → Nat) :
    draw slots u (draw slots v f) = draw slots v (draw slots u f) := by
  by_cases h : u = v
  · rw [h]
  funext x
  unfold draw
  rw [swap]
  congr 1
  funext b
  congr 1
  funext a
  congr 1
  funext w
  split <;> split <;> grind

theorem redraw (slots : List B) (u : V) (f : (V → B) → Nat) (x : V → B) :
    draw slots u (draw slots u f) x = slots.length * draw slots u f x := by
  unfold draw
  rw [← t_const]
  congr 1
  funext b
  congr 1
  funext a
  congr 1
  funext w
  split <;> simp_all

theorem move (slots : List B) (vs : List V) (u : V) (f : (V → B) → Nat) :
    sample slots vs (draw slots u f) = draw slots u (sample slots vs f) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [sample, sample, ih, commute]

theorem extract (slots : List B) (vs : List V) (m : Nat) (f : (V → B) → Nat) (x : V → B) :
    sample slots vs (fun y => m * f y) x = m * sample slots vs f x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [sample, draw, ih, t_mul]

theorem refresh (slots : List B) (vs : List V) (u : V) (h : u ∈ vs)
    (f : (V → B) → Nat) (x : V → B) :
    sample slots vs (draw slots u f) x = slots.length * sample slots vs f x := by
  induction vs generalizing x with
  | nil => simp at h
  | cons v vs ih =>
    rcases List.mem_cons.mp h with hx|hx
    · subst v; rw [sample, sample, move, redraw]
    · simp only [sample, draw, ih hx, t_mul]

theorem mass (slots : List B) (vs : List V) (n : Nat) (x : V → B) :
    sample slots vs (fun _ => n) x = slots.length ^ vs.length * n := by
  induction vs generalizing x with
  | nil => simp [sample]
  | cons v vs ih =>
    simp only [sample, draw, ih, t_const, List.length_cons, Nat.pow_succ]
    grind

theorem bounded (slots : List B) (vs : List V) (n : Nat) (f : (V → B) → Nat) (h : ∀ y, f y ≤ n)
    (x : V → B) : sample slots vs f x ≤ slots.length ^ vs.length * n := by
  induction vs generalizing x with
  | nil => simpa [sample] using h x
  | cons v vs ih =>
    rw [sample, draw]
    apply Nat.le_trans (t_mono _ _ (fun _ => slots.length ^ vs.length * n) (fun _ => ih _))
    rw [t_const, List.length_cons, Nat.pow_succ]
    exact Nat.le_of_eq (by grind)

theorem across (slots : List B) (vs : List V) (cs : List A) (f : A → (V → B) → Nat)
    (x : V → B) :
    sample slots vs (fun y => total cs (fun c => f c y)) x =
      total cs (fun c => sample slots vs (f c) x) := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp only [sample, draw, ih]
    rw [swap]

/-- The signs and predicate have already been folded into the truth table. -/
structure Triple (V : Type) where
  i : V
  j : V
  k : V
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  test : Bool → Bool → Bool → Bool

def mark (c : Triple V) (x : V → Bool) : Nat := (c.test (x c.i) (x c.j) (x c.k)).toNat

def score (x : V → B → Bool) (c : Triple V) (y : V → B) : Nat :=
  mark c (fun v => x v (y v))

def copies (slots : List B) (x : V → B → Bool) (c : Triple V) : Nat :=
  total slots fun a => total slots fun b => total slots fun e =>
    (c.test (x c.i a) (x c.j b) (x c.k e)).toNat

theorem three (slots : List B) (x : V → B → Bool) (c : Triple V) :
    draw slots c.i (draw slots c.j (draw slots c.k (score x c))) =
      fun _ => copies slots x c := by
  funext y
  simp only [draw, copies, score, mark, c.ij, c.ik, c.jk, ↓reduceIte]

theorem triple_count (slots : List B) (vs : List V) (all : ∀ v, v ∈ vs)
    (x : V → B → Bool) (c : Triple V) (y : V → B) :
    slots.length ^ vs.length * copies slots x c =
      slots.length ^ 3 * sample slots vs (score x c) y := by
  rw [← mass slots vs _ y, ← three, refresh _ _ _ (all _), refresh _ _ _ (all _),
    refresh _ _ _ (all _)]
  grind

/-- An arbitrary assignment on the expanded variables cannot improve the optimum. -/
theorem sound (slots : List B) (pos : 0 < slots.length) (vs : List V) (all : ∀ v, v ∈ vs)
    (cs : List (Triple V)) (p q : Nat) (bound : ∀ z, q * total cs (fun c => mark c z) ≤ p * cs.length)
    (x : V → B → Bool) :
    q * total cs (copies slots x) ≤ p * (cs.length * slots.length ^ 3) := by
  obtain ⟨b, _⟩ := List.exists_mem_of_ne_nil slots (show slots ≠ [] by intro h; simp [h] at pos)
  let seed := fun _ : V => b
  have bound' (y : V → B) : q * total cs (fun c => score x c y) ≤ p * cs.length :=
    bound fun v => x v (y v)
  have h := bounded slots vs _ _ bound' seed
  rw [extract, across] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := vs.length) pos)
  calc
    _ = q * total cs (fun c => slots.length ^ vs.length * copies slots x c) := by
      rw [t_mul]; grind
    _ = q * (slots.length ^ 3 * total cs (fun c => sample slots vs (score x c) seed)) := by
      simp only [triple_count slots vs all x _ seed, t_mul]
    _ = slots.length ^ 3 * (q * total cs (fun c => sample slots vs (score x c) seed)) := by grind
    _ ≤ slots.length ^ 3 * (slots.length ^ vs.length * (p * cs.length)) :=
      Nat.mul_le_mul_left _ h
    _ = _ := by grind

omit [DecidableEq V] in
theorem row (slots : List B) (cs : List (Triple V)) (z : V → Bool) :
    total cs (copies slots (fun v _ => z v)) =
      slots.length ^ 3 * total cs (fun c => mark c z) := by
  have e (c : Triple V) : copies slots (fun v _ => z v) c = slots.length ^ 3 * mark c z := by
    simp only [copies, mark, t_const]
    grind
  rw [funext e, t_mul]

/-- A padding triple on two copies and a fixed true anchor passes both predicates. -/
theorem filler (bit : Bool) : ((bit ^^ bit ^^ true) = true) ∧
    ((bit || bit || true) = true) := by cases bit <;> decide

/-- At least B^3 v core triples and at most BL(v+1) + 3 fillers, where v ≥ 4.
For the application B is the number of clones and L is the table width. -/
theorem budget (m B L v R D : Nat) (large : 4 ≤ v) (dense : v ≤ m) (wide : 1 ≤ L) (big : 1 ≤ B)
    (pad : D ≤ B * L * v + (B * L + 3)) (enough : 2 * R * L ≤ B ^ 2) :
    R * D ≤ m * B ^ 3 := by
  have fits : B * L + 3 ≤ B * L * v := by
    have pos : 1 ≤ B * L := Nat.mul_pos big wide
    have := Nat.mul_le_mul_left (B * L) large
    omega
  calc
    _ ≤ R * (B * L * v + B * L * v) := Nat.mul_le_mul_left _ (by omega)
    _ = v * B * (2 * R * L) := by grind
    _ ≤ v * B * B ^ 2 := Nat.mul_le_mul_left _ enough
    _ = v * B ^ 3 := by grind
    _ ≤ _ := Nat.mul_le_mul_right _ dense

/-- If the hard core reaches at most d/8 + 1/R, even perfect fillers
keep the score at most d/8 + 2/R. -/
theorem slack (wins T D d R : Nat) (small : R * D ≤ T)
    (core : 8 * R * wins ≤ (d * R + 8) * T) :
    8 * R * (wins + D) ≤ (d * R + 16) * (T + D) := by
  have eq : 8 * R * (wins + D) = 8 * R * wins + 8 * (R * D) := by grind
  have rhs : (d * R + 16) * (T + D) = (d * R + 8) * T + 8 * T + (d * R + 16) * D := by grind
  rw [eq, rhs]
  omega

/-- Support of a cloned constraint, with slots carrying both table
column and clone index. Two equal triples project to the same original
support and have the same labels on all three variables. -/
def uses (c : Triple V) (v : V) : Prop := v = c.i ∨ v = c.j ∨ v = c.k
def member (c : Triple V) (a : V → B) (v : V) (b : B) : Prop :=
  uses c v ∧ b = a v

omit [DecidableEq V] in
theorem distinct (c d : Triple V) (a b : V → B)
    (same : ∀ v label, member c a v label ↔ member d b v label) :
    (∀ v, uses c v ↔ uses d v) ∧ (∀ v, uses c v → a v = b v) := by
  exact ⟨fun v => ⟨fun h => ((same v (a v)).mp ⟨h, rfl⟩).1,
    fun h => ((same v (b v)).mpr ⟨h, rfl⟩).1⟩,
    fun v h => ((same v (a v)).mp ⟨h, rfl⟩).2⟩

/-- At every sufficiently large requested size N there are at least
three anchors. The core uses B L v variables, and the construction
adds one constraint per pair of clones and one per extra anchor. -/
theorem layout (N B L : Nat) (large : 4 * (B * L) + 3 ≤ N)
    (width : 0 < B * L) :
    let v := (N - 3) / (B * L)
    let r := N - B * L * v
    4 ≤ v ∧ 3 ≤ r ∧ r ≤ B * L + 2 ∧ B * L * v + r = N ∧
      B * L * v / 2 + (r - 2) ≤ B * L * v + (B * L + 3) := by
  let v := (N - 3) / (B * L)
  have lo : 4 ≤ v := (Nat.le_div_iff_mul_le width).mpr (by omega)
  have mid : B * L * v ≤ N - 3 := Nat.mul_div_le _ _
  have hi : N - 3 < B * L * (v+1) := Nat.lt_mul_div_succ _ width
  rw [Nat.mul_succ] at hi
  dsimp only
  unfold v at lo mid hi
  omega

#print axioms distinct
#print axioms layout
#print axioms redraw
#print axioms refresh
#print axioms triple_count
#print axioms sound
#print axioms row
#print axioms filler
#print axioms budget
#print axioms slack
end FullSupport
