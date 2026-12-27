import Std

/-! The first two bisection costs in Note 185's cubic construction.
A profile records all d cycles of a cloud after choosing the majority
among its unsplit cycles. The graph-to-count inequalities and the
geometric restoration of the two ports are justified in the report. -/

namespace SecondCost

structure Cloud (d : Nat) where
  a : Nat
  b : Nat
  u : Nat
  total : a + b + u = d
  majority : b ≤ a

variable {d : Nat}

def stray (c : Cloud d) := c.u + c.b
def charge (c : Cloud d) := 2*c.u + c.a*c.b
def extra (c : Cloud d) := if 3 ≤ c.a then c.b else 0
def exception (c : Cloud d) := if c.a = 1 ∧ c.b = 1 then 1 else 0

theorem localCost (c : Cloud d) :
    2*stray c + extra c ≤ charge c + exception c ∧
      (d-1)*exception c ≤ stray c := by
  have size := c.total
  have order := c.majority
  unfold stray extra charge exception
  by_cases ha : 3 ≤ c.a
  · have pay := Nat.mul_le_mul_right c.b ha
    rw [ite_eq_left ha, ite_eq_right (by omega : ¬(c.a = 1 ∧ c.b = 1)), Nat.mul_zero]
    omega
  rw [ite_eq_right ha]
  by_cases hb : c.a = 2
  · simp [hb]; omega
  by_cases hb0 : c.b = 0
  · simp [hb0]
  rw [show c.a = 1 by omega, show c.b = 1 by omega]
  simp
  omega

def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum

theorem pay (cs : List (Cloud d)) :
    2*total cs stray + total cs extra ≤ total cs charge + total cs exception ∧
      (d-1)*total cs exception ≤ total cs stray := by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    obtain ⟨h,g⟩ := localCost c
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    omega

theorem member_le {X : Type} (xs : List X) (f : X → Nat) (x : X) (h : x ∈ xs) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.mem_cons] at h
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rcases h with rfl | h'
    · omega
    · have := ih h'
      omega

/-- At excess at most two there is no need to flip a whole cloud.
p is the old cost after initial rounding, o the old optimum,
z the remaining internal edges beyond the local charges. -/
theorem noFlip (cs : List (Cloud d)) (Δ f o p z links cost : Nat)
    (large : 6 ≤ d) (room : 2*Δ + 4 ≤ d)
    (balance : d*f ≤ total cs stray)
    (repair : 2*o ≤ 2*p + (2*Δ)*f)
    (ports : 2*p ≤ links + total cs stray)
    (ledger : cost = total cs charge + z + links)
    (close : cost ≤ 2*o + 2) :
    f = 0 ∧ total cs exception = 0 ∧ total cs stray ≤ 2 ∧
      2*p + total cs stray + total cs extra + z ≤ cost := by
  obtain ⟨payoff, rare⟩ := pay cs
  have budget := Nat.mul_le_mul_right f room
  rw [Nat.add_mul] at budget
  have f0 : f = 0 := by
    by_cases zero : f = 0
    · exact zero
    have above : f+1 ≤ total cs exception := by omega
    have grow := Nat.mul_le_mul_left (d-2) above
    rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul] at grow
    rw [show d-1 = d-2+1 by omega, Nat.add_mul, Nat.one_mul] at rare
    omega
  subst f
  have pos := Nat.mul_le_mul_right (total cs exception) (show 5 ≤ d-1 by omega)
  rw [Nat.mul_zero] at repair
  omega

theorem firstSplit (cs : List (Cloud d)) (Δ f o p z links cost l r : Nat)
    (large : 6 ≤ d) (room : 2*Δ + 4 ≤ d)
    (balance : d*f ≤ total cs stray)
    (repair : 2*o ≤ 2*p + (2*Δ)*f)
    (ports : 2*p ≤ links + total cs stray)
    (ledger : cost = total cs charge + z + links)
    (close : cost ≤ 2*o + 2)
    (sides : total cs stray = l + r)
    (moved : 0 < l + r)
    (both : f = 0 → (0 < l ∧ 0 < r)) :
    f = 0 ∧ p = o ∧ l = 1 ∧ r = 1 ∧ z = 0 ∧ links + 2 = 2*p ∧
      cost = 2*o+2 ∧ ∀ c ∈ cs, c.b = 0 ∧ c.u = stray c := by
  obtain ⟨hf, he, few, bound⟩ := noFlip cs Δ f o p z links cost large room balance repair ports ledger close
  have movedBoth := both hf
  rw [hf, Nat.mul_zero] at repair
  have := (pay cs).1
  refine ⟨hf, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro c hc
  have short := member_le cs stray c hc
  have tight := member_le cs extra c hc
  have size := c.total
  change c.u + c.b ≤ total cs stray at short
  have min : 3 ≤ c.a := by omega
  change (if 3 ≤ c.a then c.b else 0) ≤ total cs extra at tight
  rw [ite_eq_left min] at tight
  unfold stray
  omega

structure Link where
  x : Bool
  y : Bool
  leftMoved : Bool
  rightMoved : Bool

def before (l : Link) := (l.x != l.y).toNat
def after (l : Link) := ((l.x ^^ l.leftMoved) != (l.y ^^ l.rightMoved)).toNat
def flips (l : Link) := l.leftMoved.toNat + l.rightMoved.toNat
def saves (l : Link) := flips l = 0 ∨ (flips l = 1 ∧ before l = 1)

theorem linkCase (l : Link) : before l ≤ after l + flips l ∧
    (before l = after l + flips l ↔ saves l) := by
  rcases l with ⟨a,b,c,e⟩
  unfold saves
  cases a <;> cases b <;> cases c <;> cases e <;> decide

theorem matching (ls : List Link) :
    total ls before ≤ total ls after + total ls flips ∧
    (total ls before = total ls after + total ls flips ↔ ∀ l ∈ ls, saves l) := by
  induction ls with
  | nil => simp [total]
  | cons l ls ih =>
    obtain ⟨cost,good⟩ := linkCase l
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [List.forall_mem_cons, ← good, ← ih.2]
    omega

theorem noDouble {o p : Nat} (same : p % 2 = o % 2) : 2*p ≠ 2*o + 2 := by omega

/-- The second crossing link is selected by skipping the first index. -/
def skip {n : Nat} (i : Fin n) (j : Fin (n-1)) : Fin n :=
  ⟨if j.val < i.val then j.val else j.val+1, by split <;> omega⟩

def remove {n : Nat} (i j : Fin n) (h : j ≠ i) : Fin (n-1) :=
  ⟨if j.val < i.val then j.val else j.val-1, by
    have ne : j.val ≠ i.val := fun e => h (Fin.ext e)
    split <;> omega⟩

theorem skip_ne {n : Nat} (i : Fin n) (j : Fin (n-1)) : skip i j ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [skip] at this
  split at this <;> omega

theorem remove_skip {n : Nat} (i : Fin n) (j : Fin (n-1)) :
    remove i (skip i j) (skip_ne i j) = j := by
  apply Fin.ext
  simp only [remove, skip]
  split <;> (try split) <;> omega

theorem skip_remove {n : Nat} (i j : Fin n) (h : j ≠ i) : skip i (remove i j h) = j := by
  have ne : j.val ≠ i.val := fun e => h (Fin.ext e)
  apply Fin.ext
  simp only [remove, skip]
  split <;> (try split) <;> omega


/-- One record per auxiliary. 'zero' is its number of links to
anchor zero. 'ones' counts incident variable positions on side one,
with multiplicity. The other anchor is on side one. -/
structure Auxiliary where
  n : Nat
  zero : Nat
  ones : Nat
  side : Bool
  valid : zero ≤ n
  validInputs : ones ≤ n

def fixed (x : Auxiliary) := x.n - x.zero
def paid (x : Auxiliary) :=
  if x.side then x.n - x.ones + x.zero else x.ones + fixed x

theorem auxiliaryParity (xs : List Auxiliary) :
    total xs paid % 2 = (total xs fixed + total xs Auxiliary.ones) % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := x.valid
    have := x.validInputs
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    change ((if x.side then x.n - x.ones + x.zero else x.ones + (x.n-x.zero)) +
      (xs.map paid).sum) % 2 = ((x.n-x.zero) + (xs.map fixed).sum +
      (x.ones + (xs.map Auxiliary.ones).sum)) % 2
    split <;> omega

/-- The paired marginal counts for each arity, right side, and
corner contribute two copies of the same integer to the sum. -/
theorem pairedParity (xs ys : List Auxiliary) (u v : Nat)
    (same : total xs fixed = total ys fixed)
    (pairedX : total xs Auxiliary.ones = 2*u)
    (pairedY : total ys Auxiliary.ones = 2*v) :
    total xs paid % 2 = total ys paid % 2 := by
  rw [auxiliaryParity, auxiliaryParity, same, pairedX, pairedY]
  omega

theorem split_too_costly (J o : Nat) (positive : 0 < J)
    (upper : o ≤ 15741660*J) : o+1 < 31472100*J-1 := by omega

theorem upstream_size (v b Δ : Nat) (simple : Δ < v) :
    6 ≤ 2*(v+4*b+2) ∧ 2*Δ+4 ≤ 2*(v+4*b+2) := by omega

#print axioms auxiliaryParity
#print axioms pairedParity
#print axioms split_too_costly
#print axioms upstream_size

#print axioms localCost
#print axioms pay
#print axioms member_le
#print axioms noFlip
#print axioms firstSplit
#print axioms linkCase
#print axioms matching
#print axioms noDouble
#print axioms skip_ne
#print axioms remove_skip
#print axioms skip_remove
end SecondCost
