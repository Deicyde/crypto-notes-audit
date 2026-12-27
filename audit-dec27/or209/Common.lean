import Std

/- A deterministic comparison for note 209. These statements isolate the
   score calculation and the finite-difference identity from the probability
   and polynomial lemmas cited in README.md. -/

namespace Common209

def discard (k m : Nat) (deg maxR : Nat → Nat) (bad : Nat → Bool) (j : Nat) : Bool :=
  decide (k ≤ deg j) && (bad j || decide (k * (m-j) < maxR j))

def count (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count f n + if f (n+1) then 1 else 0

/-- The potential is the smaller of the score and the cost of all remaining rounds. -/
theorem charge (k h prev cur d r : Nat) (bad : Bool)
    (mono : cur ≤ prev) (badDrop : bad = true → cur + k ≤ prev)
    (hs : d ≤ cur) (hr : 2*r ≤ cur)
    (marked : k ≤ d ∧ (bad = true ∨ k*h < r)) :
    min cur (k*h) + k ≤ min prev (k*(h+1)) := by
  rw [Nat.mul_succ]
  obtain ⟨_, hb | hc⟩ := marked
  · have := badDrop hb
    omega
  · cases h with
    | zero => simp only [Nat.mul_zero] at *; omega
    | succ h =>
      have lower : k ≤ k * (h + 1) := by rw [Nat.mul_succ]; omega
      omega

/-- The input inequalities follow from the ordinary uncapped scores only.
    The maximum durability can be attained by a different monomial from the degree. -/
theorem shared_count (k m d : Nat) (deg maxR phi : Nat → Nat) (bad : Nat → Bool)
    (start : phi 0 ≤ 2*d) (low : 20*d ≤ k*m) (positive : 0 < k)
    (mono : ∀ j, j < m → phi (j+1) ≤ phi j)
    (drop : ∀ j, j < m → bad (j+1) = true → phi (j+1) + k ≤ phi j)
    (hs : ∀ j, j ≤ m → deg j ≤ phi j)
    (hr : ∀ j, j ≤ m → 2 * maxR j ≤ phi j) :
    10 * count (discard k m deg maxR bad) m ≤ m := by
  let f := discard k m deg maxR bad
  have budget (n : Nat) (hn : n ≤ m) :
      k * count f n + min (phi n) (k*(m-n)) ≤ 2*d := by
    induction n with
    | zero => simp only [count, Nat.mul_zero, Nat.zero_add]; omega
    | succ j ih =>
      have hj : j < m := hn
      have ih' := ih (by omega)
      have eq : m - j = (m - (j+1)) + 1 := by omega
      rw [eq, Nat.mul_succ] at ih'
      rw [count]
      by_cases hf : f (j+1) = true
      · rw [ite_eq_left hf, Nat.mul_succ]
        simp only [f, discard, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
        have step := charge k (m-(j+1)) (phi j) (phi (j+1)) (deg (j+1)) (maxR (j+1))
          (bad (j+1)) (mono j hj) (drop j hj) (hs _ hn) (hr _ hn) hf
        rw [Nat.mul_succ] at step
        omega
      · rw [ite_eq_right hf, Nat.add_zero]
        have := mono j hj
        omega
  have final := budget m (Nat.le_refl m)
  apply Nat.le_of_mul_le_mul_left _ positive
  change k * (10 * count f m) ≤ k*m
  rw [Nat.mul_left_comm]
  omega

theorem kept (k m : Nat) (deg maxR : Nat → Nat) (bad : Nat → Bool) (j : Nat)
    (ok : discard k m deg maxR bad j = false) :
    deg j < k ∨ (bad j = false ∧ maxR j ≤ k * (m-j)) := by
  by_cases hd : k ≤ deg j
  · right
    simpa [discard, hd] using ok
  · exact Or.inl (Nat.lt_of_not_ge hd)

/-- The eligibility constraints in (5.2), with u = c - 1. -/
def eligible (k b D : Nat) (sizes : Nat → Nat) : Prop :=
  ∀ u : Nat, b ≤ u → D ≤ sizes u + k*u

/-- No constraints beyond the cap can matter to this guess. -/
theorem same_guess (k b h D : Nat) (a a' : Nat → Nat)
    (early : ∀ u, u < h → a u = a' u) (bound : D ≤ k*h) :
    eligible k b D a ↔ eligible k b D a' := by
  constructor
  · intro e u hu
    by_cases hu' : u < h
    · rw [← early u hu']; exact e u hu
    · have := Nat.mul_le_mul_left k (Nat.le_of_not_gt hu')
      omega
  · intro e u hu
    by_cases hu' : u < h
    · rw [early u hu']; exact e u hu
    · have := Nat.mul_le_mul_left k (Nat.le_of_not_gt hu')
      omega

/-- The cap preserves precisely the original lower bounds up to k*h.
    At b=0 these are lower bounds for monomial durability. -/
theorem capped_threshold (k b h D : Nat) (a capped : Nat → Nat) (before : b ≤ h)
    (early : ∀ u, u < h → a u = capped u) (atCap : capped h = 0) :
    eligible k b D capped ↔ eligible k b D a ∧ D ≤ k*h := by
  constructor
  · intro hc
    have bound := hc h before
    rw [atCap, Nat.zero_add] at bound
    exact ⟨(same_guess k b h D a capped early bound).2 hc, bound⟩
  · rintro ⟨e, bound⟩
    exact (same_guess k b h D a capped early bound).1 e

/-- For a good winner of durability D and a common score bound we
    recover the degree test at the terminal step. -/
theorem terminal_degree (k h deg D score : Nat) (hs : deg ≤ score)
    (winner : score < 2*D + k) (bound : D ≤ k*h) :
    (h = 0 ∧ deg < k) ∨ (0 < h ∧ deg ≤ 3 * (k*h)) := by
  cases h with
  | zero => left; constructor; · rfl
            simp only [Nat.mul_zero] at bound; omega
  | succ h => rw [Nat.mul_succ] at *; omega

theorem shifted_window (D largest kb : Nat)
    (near : largest < D + 2 * kb) :
    largest - kb < D - kb + 2 * kb := by omega

/-- One free coordinate. Assignment to zero or one includes the unchanged point. -/
structure Bit (X : Type) where
  lo : X → X
  hi : X → X
  stays : ∀ x, x = lo x ∨ x = hi x

variable {X V : Type}

def reaches : List (Bit X) → X → X → Prop
  | [], x, y => y = x
  | t :: ts, x, y => ∃ z, reaches ts x z ∧ (y = t.lo z ∨ y = t.hi z)

/-- For each bit, either omit it or take the difference. All subsets occur. -/
def derivativeHit (zero : V) (sub : V → V → V) : List (Bit X) → (X → V) → X → Prop
  | [], f, x => f x ≠ zero
  | t :: ts, f, x => derivativeHit zero sub ts f x ∨
      derivativeHit zero sub ts (fun z => sub (f (t.hi z)) (f (t.lo z))) x

/-- The union of *all* derivative supports in a block is the full cylinder.
    No order or arithmetic on the coefficient domain is required. -/
theorem all_derivatives (zero : V) (sub : V → V → V)
    (subtract : ∀ a b, sub a b = zero ↔ a = b)
    (ts : List (Bit X)) (f : X → V) (x : X) :
    derivativeHit zero sub ts f x ↔ ∃ y, reaches ts x y ∧ f y ≠ zero := by
  induction ts generalizing f with
  | nil => simp [derivativeHit, reaches]
  | cons t ts ih =>
    rw [derivativeHit, ih, ih]
    constructor
    · rintro (⟨z, hz, hit⟩ | ⟨z, hz, hit⟩)
      · exact ⟨z, ⟨z, hz, t.stays z⟩, hit⟩
      · by_cases lo : f (t.lo z) = zero
        · exact ⟨t.hi z, ⟨z, hz, Or.inr rfl⟩,
            fun hi => hit ((subtract _ _).2 (hi.trans lo.symm))⟩
        · exact ⟨t.lo z, ⟨z, hz, Or.inl rfl⟩, lo⟩
    · rintro ⟨y, ⟨z, hz, hy⟩, hit⟩
      by_cases same : f (t.hi z) = f (t.lo z)
      · left
        refine ⟨z, hz, ?_⟩
        have val : f z = f (t.lo z) := (t.stays z).elim
          (fun e => congrArg f e) (fun e => (congrArg f e).trans same)
        have val' : f y = f (t.lo z) := hy.elim
          (fun e => congrArg f e) (fun e => (congrArg f e).trans same)
        exact fun h => hit (val'.trans (val.symm.trans h))
      · exact Or.inr ⟨z, hz, fun e => same ((subtract _ _).1 e)⟩

def prod (a : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => prod a n * a n

/-- Telescope ratios of cylinder cardinalities after clearing the denominators. -/
theorem tail_product (a : Nat → Nat) (n : Nat) :
    prod a n * a n = a 0 * prod (fun i => a (i+1)) n := by
  induction n with
  | zero => simp [prod]
  | succ i ih => rw [prod, prod, ih, Nat.mul_assoc]

/-- Independent counts on the 15-bit example with k=2 and six freed bits.
    The first argument counts assignments of X, the second those of Z,
    the third those of R, and the fourth those of the freed bits. -/
def supportCount (x z r t : Nat) : Nat :=
  x*z*r + (t-1)*(x + r - 1)
def expandedCount (x z r t : Nat) : Nat :=
  x*z*r + (t-1)*x*r

theorem witness_counts :
    supportCount 4 2 64 64 = 4733 ∧
    expandedCount 4 2 64 64 = 16640 ∧
    65 * (4*2*64*64) = 128 * expandedCount 4 2 64 64 := by decide

#print axioms charge
#print axioms shared_count
#print axioms kept
#print axioms same_guess
#print axioms capped_threshold
#print axioms terminal_degree
#print axioms shifted_window
#print axioms all_derivatives
#print axioms tail_product
#print axioms witness_counts

end Common209
