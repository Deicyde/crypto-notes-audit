import Std

/-! Two locations, four vanishing constraints and two consistency constraints.
All computations use the displayed field operations, with the signs already
specialized to characteristic two. No low-degree hypotheses on the symbols. -/
namespace Common184
variable {K : Type} [Zero K] [One K] [Add K] [Mul K]

/-- Only the elementary field identities used in this argument. -/
class Laws (K : Type) [Zero K] [One K] [Add K] [Mul K] : Prop where
  nz : (1 : K) ≠ 0
  twice : (1 : K) + 1 = 0
  zero_add : ∀ a : K, 0+a = a
  add_zero : ∀ a : K, a+0 = a
  zero_mul : ∀ a : K, 0*a = 0
  mul_zero : ∀ a : K, a*0 = 0
  mul_one : ∀ a : K, a*1 = a
  comm : ∀ a b : K, a+b = b+a
  cancel : ∀ {a b c : K}, a+c = b+c → a = b
  divide : ∀ {k a b : K}, k ≠ 0 → k*a = k*b → a = b

variable [Laws K]
attribute [simp] Laws.zero_add Laws.add_zero Laws.zero_mul Laws.mul_zero Laws.mul_one Laws.twice

theorem nonzero_product {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 :=
  fun e => hy (Laws.divide hx (e.trans (Laws.mul_zero x).symm))

/-- The indicator of a Boolean corner evaluated at t times the identity. -/
def weight (t : K) (bits : List Bool) : K :=
  (bits.map fun bit => if bit then t else 1+t).prod

theorem weight_nonzero {t : K} (h0 : t ≠ 0) (h1 : t ≠ 1) (bits : List Bool) :
    weight t bits ≠ 0 := by
  have other : 1+t ≠ 0 := by
    intro e
    exact h1 (Laws.cancel (((Laws.comm t 1).trans e).trans Laws.twice.symm))
  induction bits with
  | nil => exact Laws.nz
  | cons b bs ih =>
    unfold weight
    rw [List.map_cons,List.prod_cons]
    exact nonzero_product (by cases b; exact other; exact h0) ih

theorem shift_nonzero {t : K} (h0 : t ≠ 0) (h1 : t ≠ 1) : t*t ≠ t :=
  fun e => h1 (Laws.divide h0 (e.trans (Laws.mul_one t).symm))

structure Three (K : Type) where
  x : K
  y : K
  z : K

structure Row (N K : Type) where
  i : N
  j : N
  k : N
  val : Three K → K

variable {N : Type} [DecidableEq N]

def corner (u : N) (i : N) : K := if i=u then 1 else 0

/-- Trilinear weights on the three blocks. Each row carries the polynomial
in the three symbol components, already evaluated at the queried symbol. -/
def readRows (a b c : N → K) (v : Three K) : List (Row N K) → K
  | [] => 0
  | r::rs => a r.i * b r.j * c r.k * r.val v + readRows a b c v rs

def printed (b c : N) (rest : List (Row N K)) : List (Row N K) :=
  ⟨b,b,b,fun w => w.x*w.y+w.z⟩ :: ⟨c,c,c,fun w => w.x*w.y+w.z⟩ :: rest

def formal (b c o : N) (rest : List (Row N K)) : List (Row N K) :=
  ⟨b,b,b,fun w => w.z⟩ :: ⟨c,c,c,fun w => w.z+1⟩ :: ⟨o,b,c,fun w => w.x+1⟩ :: rest

theorem vanish_rest (a d : N → K) (v : Three K) (u : N) (rs : List (Row N K))
    (avoid : ∀ r ∈ rs, r.k ≠ u) : readRows a d (corner u) v rs = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨ne,h⟩ := List.forall_mem_cons.mp avoid
    rw [readRows,ih h]
    simp [corner,ne]

/-- The tails can be different and their coefficients are unrestricted.
Only the possible third indices matter. -/
theorem slices (a : N → K) (b c o : N) (ne : b ≠ c)
    (p q : Three K) (rs ss : List (Row N K))
    (hp : ∀ r ∈ rs, r.k ≠ b ∧ r.k ≠ c) (hf : ∀ r ∈ ss, r.k ≠ b ∧ r.k ≠ c) :
    readRows a a (corner b) p (printed b c rs) = (a b * a b) * (p.x*p.y+p.z) ∧
    readRows a a (corner b) p (formal b c o ss) = (a b * a b) * p.z ∧
    readRows a (corner c) (corner c) q (printed b c rs) = a c * (q.x*q.y+q.z) ∧
    readRows a (corner c) (corner c) q (formal b c o ss) = a c * (q.z+1) := by
  have prb := vanish_rest a a p b rs (fun r h => (hp r h).1)
  have frb := vanish_rest a a p b ss (fun r h => (hf r h).1)
  have prc := vanish_rest a (corner c) q c rs (fun r h => (hp r h).2)
  have frc := vanish_rest a (corner c) q c ss (fun r h => (hf r h).2)
  simp only [printed,formal,readRows,prb,frb,prc,frc]
  simp [corner,ne,ne.symm]

inductive Test
  | pPaper | pLean | qPaper | qLean | first | second
  deriving DecidableEq

structure Data (K : Type) where
  p : Three K
  q : Three K
  dp : K
  dq : K

/-- dp,dq are the two differences of fourth coordinates. -/
def holds (β γ : K) (f : Data K) : Test → Prop
  | .pPaper => β * (f.p.x*f.p.y+f.p.z) = f.dp
  | .pLean => β * f.p.z = f.dp
  | .qPaper => γ * (f.q.x*f.q.y+f.q.z) = f.dq
  | .qLean => γ * (f.q.z+1) = f.dq
  | .first => f.p.x = f.q.x
  | .second => f.p.y = f.q.x

theorem inconsistent {β γ : K} (hb : β ≠ 0) (hc : γ ≠ 0) (f : Data K) :
    ¬∀ i, holds β γ f i := by
  intro h
  have left : f.p.x*f.p.y = 0 := by
    have heq : f.p.x*f.p.y+f.p.z = f.p.z :=
      Laws.divide hb ((h .pPaper).trans (h .pLean).symm)
    exact Laws.cancel (heq.trans (Laws.zero_add f.p.z).symm)
  have right : f.q.x*f.q.y = 1 := by
    have heq : f.q.x*f.q.y+f.q.z = f.q.z+1 :=
      Laws.divide hc ((h .qPaper).trans (h .qLean).symm)
    exact Laws.cancel (heq.trans (Laws.comm f.q.z 1))
  have nz : f.q.x ≠ 0 := fun e =>
    Laws.nz (right.symm.trans ((congrArg (·*f.q.y) e).trans (Laws.zero_mul _)))
  have eq1 : f.p.x = f.q.x := h .first
  have eq2 : f.p.y = f.q.x := h .second
  rw [eq1,eq2] at left
  exact nonzero_product nz nz left

theorem diagonal_conflict {t : K} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (b c : List Bool) (f : Data K) :
    ¬∀ i, holds (weight t b * weight t b) (weight t c) f i :=
  inconsistent (nonzero_product (weight_nonzero h0 h1 b) (weight_nonzero h0 h1 b))
    (weight_nonzero h0 h1 c) f

/-- Each omitted test has its own assignment to the remaining five. -/
def afterDeleting (β γ : K) : Test → Data K
  | .pPaper => ⟨⟨1,1,0⟩,⟨1,1,0⟩,0,γ⟩
  | .pLean => ⟨⟨1,1,0⟩,⟨1,1,0⟩,β,γ⟩
  | .qPaper => ⟨⟨0,0,0⟩,⟨0,0,0⟩,0,γ⟩
  | .qLean => ⟨⟨0,0,0⟩,⟨0,0,0⟩,0,0⟩
  | .first => ⟨⟨0,1,0⟩,⟨1,1,0⟩,0,γ⟩
  | .second => ⟨⟨1,0,0⟩,⟨1,1,0⟩,0,γ⟩

theorem proper_subset (β γ : K) (drop i : Test) (h : i ≠ drop) :
    holds β γ (afterDeleting β γ drop) i := by
  cases drop <;> cases i <;> simp_all [holds,afterDeleting]

theorem minimal {β γ : K} (hb : β ≠ 0) (hc : γ ≠ 0) (drop i : Test) :
    holds β γ (afterDeleting β γ drop) i ↔ i ≠ drop := by
  refine ⟨?_,proper_subset β γ drop i⟩
  intro ok same
  apply inconsistent hb hc (afterDeleting β γ drop)
  intro j
  by_cases e : j = drop
  · exact (e.trans same.symm) ▸ ok
  · exact proper_subset _ _ _ _ e

end Common184
#print axioms Common184.nonzero_product
#print axioms Common184.weight_nonzero
#print axioms Common184.shift_nonzero
#print axioms Common184.vanish_rest
#print axioms Common184.slices
#print axioms Common184.inconsistent
#print axioms Common184.diagonal_conflict
#print axioms Common184.proper_subset
#print axioms Common184.minimal
