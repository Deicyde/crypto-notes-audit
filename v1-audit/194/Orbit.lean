namespace CyclicLayers
open RelationGap

/-- Each lifted pair of braid equations transfers the square to
the next layer. No commutativity between different levels. -/
theorem propagate {Γ : Type} [Group Γ] {a b u v next : Γ}
    (ha : Braid a b) (hu : Braid u v) (link : u = a * b⁻¹)
    (step : next = (u * v) ^ 3) (start : a ^ 2 = 1) : next ^ 2 = 1 := by
  rw [step]
  apply hu.cube_sq
  rw [link, ha.plait, start]
  simp [commutatorElement_def]

theorem one_square {Γ : Type} [Group Γ] (d : ℕ) (a b u v : ℕ → Γ)
    (ha : ∀ i < d, Braid (a i) (b i)) (hu : ∀ i < d, Braid (u i) (v i))
    (link : ∀ i < d, u i = a i * (b i)⁻¹)
    (step : ∀ i, i + 1 < d → a (i+1) = (u i * v i) ^ 3)
    (start : a 0 ^ 2 = 1) (i : ℕ) (hi : i < d) : a i ^ 2 = 1 := by
  induction i with
  | zero => exact start
  | succ j ih =>
    have hj : j < d := by omega
    exact propagate (ha j hj) (hu j hj) (link j hj) (step j hi) (ih hj)

/-- Equality of the two restrictions at u. -/
theorem edge3 {M : Type} [AddCommGroup M] (u : M ≃+ M) (x y : M) :
    x - u x = y - u y ↔ u (x - y) = x - y := by
  rw [map_sub]
  constructor
  · intro h
    calc
      _ = x - y + (y - u y - (x - u x)) := by abel
      _ = _ := by rw [h]; simp
  · intro h
    calc
      _ = y - u y + (x - y - (u x - u y)) := by abel
      _ = _ := by rw [h]; simp

/-- A derivation on the two finite groups with potentials x and y
satisfies t a = z t precisely at these values p for the stable letter. -/
theorem edge2 {M : Type} [AddCommGroup M] (a t z : M ≃+ M) (x y p : M)
    (conj : t (a x) = z (t x)) :
    p + t (x - a x) = y - z y + z p ↔ z (p + t x - y) = p + t x - y := by
  rw [map_sub, conj, map_sub, map_add]
  constructor
  · intro h
    calc
      _ = p + t x - y + ((y - z y + z p) - (p + (t x - z (t x)))) := by abel
      _ = _ := by rw [h]; simp
  · intro h
    calc
      _ = y - z y + z p + ((p + t x - y) - (z p + z (t x) - z y)) := by abel
      _ = _ := by rw [h]; simp

/-- m points, c three-cycles of u, r independent rational two-cycles,
and j moved points of z. Add up finite orbit contributions. -/
def Budget (m c r j : ℕ) : Prop := 8*r ≤ 5*m ∧ 5*j ≤ 8*r ∧ c ≤ r

theorem block (m c j : ℕ)
    (cases : (m = 1 ∧ c = 0 ∧ j = 0) ∨ (m = 3 ∧ c = 1 ∧ j = 0) ∨
      (m = 4 ∧ c = 1 ∧ j = 0) ∨ (m = 6 ∧ c = 2 ∧ j = 0) ∨
      (m = 12 ∧ c = 4 ∧ j = 0) ∨ (m = 8 ∧ c = 2 ∧ j = 8) ∨
      (m = 24 ∧ c = 8 ∧ j = 24)) :
    Budget m c (m - 1 - c) j ∧ ((m-1-c = 0) ↔ m = 1) := by
  unfold Budget
  omega

theorem combine (m c r j m' c' r' j' : ℕ)
    (x : Budget m c r j) (y : Budget m' c' r' j') :
    Budget (m+m') (c+c') (r+r') (j+j') := by
  unfold Budget at *
  omega

#print axioms propagate
#print axioms one_square
#print axioms edge3
#print axioms edge2
#print axioms block
#print axioms combine
end CyclicLayers
