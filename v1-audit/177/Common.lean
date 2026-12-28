import Std

namespace CommonRows

/- A pin is an allowed set of remembered vertices. J i lists every subset to
be lowered, including the empty set. A test on a proposed support B includes
the score, shifted labels and probability conditions. The membership check
against the incoming survivors is kept separate. -/
abbrev Test (G R P : Type) (J : P → Type) :=
  G → R → (i : P) → J i → (R → Prop) → Prop

variable {G R P : Type} {J : P → Type}
abbrev Included (X Y : R → Prop) := ∀ x, X x → Y x
abbrev Weaker (q h : Test G R P J) :=
  ∀ g x i c B, q g x i c B → h g x i c B

def step (q : Test G R P J) (g : G) (X : R → Prop) (x : R) :=
  X x ∧ ∃ i, ∀ c : J i, ∃ B, q g x i c B ∧ Included B X

/-- Most recent node first, so the tail contains the earlier nodes. -/
def run (q : Test G R P J) : List G → R → Prop
  | [] => fun _ => True
  | g :: gs => step q g (run q gs)

theorem compareRuns {q h : Test G R P J} (rel : Weaker q h) (gs : List G) :
    Included (run q gs) (run h gs) := by
  induction gs with
  | nil => exact fun _ hx => hx
  | cons g gs ih =>
    intro x hx
    obtain ⟨mem,i,ok⟩ := hx
    refine ⟨ih x mem, i, fun c => ?_⟩
    obtain ⟨B,good,inside⟩ := ok c
    exact ⟨B,rel g x i c B good,fun z hz => ih z (inside z hz)⟩

/-- The all-uniform run is the exact intersection, even allowing a different
choice of convention for each pin, shift, support and row. -/
theorem common {u p : Test G R P J} (rel : Weaker u p) (gs : List G) (x : R) :
    run u gs x ↔ ∀ q : Test G R P J, Weaker u q → Weaker q p → run q gs x := by
  constructor
  · exact fun hx _ first _ => compareRuns first gs x hx
  · exact fun h => h u (fun _ _ _ _ _ ok => ok) rel

open Classical in
noncomputable def count (rows : List R) (X : R → Prop) :=
  (rows.filter fun x => decide (X x)).length

/-- Sum the one-step losses using a single denominator and the original rows. -/
theorem cumulative (q : Test G R P J) (rows : List R) (A B : Nat) (gs : List G)
    (loss : ∀ g ∈ gs, ∀ X : R → Prop,
       A * count rows X ≤ A * count rows (step q g X) + B * rows.length) :
    A * rows.length ≤ A * count rows (run q gs) + gs.length * (B * rows.length) := by
  induction gs with
  | nil =>
    classical
    have e : count rows (run q []) = rows.length := by
      unfold count
      exact congrArg List.length (List.filter_eq_self.mpr fun x _ => decide_eq_true (show run q [] x from True.intro))
    simp [e]
  | cons g gs ih =>
    have h := ih (fun j hj => loss j (List.mem_cons_of_mem _ hj))
    have k := loss g (List.mem_cons_self ..) (run q gs)
    rw [run, List.length_cons, Nat.succ_mul]
    omega

/-- The incidence bound fits the actual score denominator after clearing
the factor M. No divisibility or rounding of the score bound is needed. -/
theorem incidence {w N : Nat} (hw : 4 ≤ w) :
    16 * 2^(w-3) * w * (N * (2*N+1)^(w-1)) ≤ w * (4*N+2)^w := by
  have sixteen : 16 * 2^(w-3) = 2 * 2^w := by
    calc
      _ = 2 * (2^(w-3) * 2^3) := by omega
      _ = _ := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : 3 ≤ w)]
  have ord : 2*N * (2*N+1)^(w-1) ≤ (2*N+1)^w := by
    calc
      _ ≤ (2*N+1) * (2*N+1)^(w-1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = _ := by rw [Nat.mul_comm, ← Nat.pow_succ, show (w-1).succ = w by omega]
  calc
    _ = (w * 2^w) * (2*N * (2*N+1)^(w-1)) := by rw [sixteen]; ac_rfl
    _ ≤ (w * 2^w) * (2*N+1)^w := Nat.mul_le_mul_left _ ord
    _ = _ := by rw [Nat.mul_assoc, ← Nat.mul_pow, show 2*(2*N+1) = 4*N+2 by omega]

/-- A counts failures of attainment and B counts the extra failures of shifting.
The stated budgets use m = 2^(w-3) and T original rows. -/
theorem node_bound {w m T A B : Nat} (hw : 4 ≤ w)
    (attain : 16 * m * A ≤ T) (shift : 16 * m * B * w ≤ T) :
    64 * m * (A + B) ≤ 5 * T := by
  have h := Nat.le_trans (Nat.mul_le_mul_left (16 * m * B) hw) shift
  rw [Nat.mul_comm _ 4, Nat.mul_assoc 16 m B] at h
  rw [Nat.mul_assoc 16 m A] at attain
  rw [Nat.mul_assoc 64 m, Nat.mul_add m]
  omega

/-- With w at least four, (1/2 + 1/(2w)) / 2^w is at most
5/(8 * 2^w). Use 64 times the node budget as a common denominator. -/
theorem retained (q : Test G R P J) (rows : List R) (m : Nat) (gs : List G)
    (pos : 0 < m) (few : gs.length ≤ m)
    (loss : ∀ g ∈ gs, ∀ X : R → Prop,
       (64 * m) * count rows X ≤ (64 * m) * count rows (step q g X) + 5 * rows.length) :
    59 * rows.length ≤ 64 * count rows (run q gs) := by
  have h := cumulative q rows (64 * m) 5 gs loss
  have k := Nat.mul_le_mul_right (5 * rows.length) few
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm m 59, Nat.mul_left_comm m 64]
  rw [Nat.mul_assoc, Nat.mul_assoc 64 m] at h
  rw [Nat.mul_left_comm m 5] at k
  omega

#print axioms compareRuns
#print axioms common
#print axioms cumulative
#print axioms incidence
#print axioms node_bound
#print axioms retained
end CommonRows
