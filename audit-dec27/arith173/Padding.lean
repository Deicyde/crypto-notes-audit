import TrimArith

/- Distinct ordered clause triples for the arithmetic family over the
standard natural numbers. These are the actual predicates in the note. -/
namespace ArithCheck173
open DepthHierarchy.Arithmetic.Provable

/-- A set of ordered triples. Repetitions of a triple count only once. -/
abbrev Triples (η : Family) (a : ℕ) := { C : Fin 3 → ℕ // η.Has a C }

theorem triples_finite (η : Family) (a : ℕ) : Finite (Triples η a) := by
  let pack : Triples η a → (Fin 3 → Fin (η.bound a + 1)) :=
    fun c j => ⟨c.val j, Nat.lt_succ_of_le (η.le_bound c.property j)⟩
  apply Finite.of_injective pack
  exact fun _ _ e => Subtype.ext (funext fun j => congrArg Fin.val (congrFun e j))

/-- Initial split piece of link zero in the chain to y, with direction
false and row zero. All three literal slots carry the same negative literal. -/
def endpoint (y : ℕ) : Fin 3 → ℕ :=
  unitClause (literal (pair 0 (tuple [(varChain y).name, 0, 0, 0])) false)

theorem endpoint_mem (η : Family) {a y : ℕ} (ha : 0 < a) (hy : y ≤ η.bound a) :
    η.lift.Has a (endpoint y) := by
  change LiftClause η a (endpoint y)
  exact .inr (.inl ⟨y, hy, 0, ha, 0, Nat.succ_pos _, false, .inl (.inl rfl)⟩)

theorem endpoint_injective : Function.Injective endpoint := by
  intro y z e
  have h : 2 * pair 0 (tuple [tuple [y], 0, 0, 0]) =
      2 * pair 0 (tuple [tuple [z], 0, 0, 0]) := congrFun e 0
  have inner := (pair_injective (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)).2
  exact (List.cons.inj (tuple_injective (List.cons.inj (tuple_injective inner)).1)).1

theorem lift_count (η : Family) {a : ℕ} (ha : 0 < a) :
    η.bound a + 1 ≤ Nat.card (Triples η.lift a) := by
  let embed : Fin (η.bound a + 1) → Triples η.lift a :=
    fun y => ⟨endpoint y.val, endpoint_mem η ha (Nat.le_of_lt_succ y.isLt)⟩
  have inj : Function.Injective embed :=
    fun _ _ e => Fin.ext (endpoint_injective (congrArg Subtype.val e))
  let _ := triples_finite η.lift a
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective embed inj

theorem eta_count (d : ℕ) {a : ℕ} (ha : 0 < a) :
    (etaFamily d).bound a + 1 ≤ Nat.card (Triples (etaFamily (d+1)) a) :=
  lift_count (etaFamily d) ha

/-- Multiplying by eight makes the recurrence dominate squaring. -/
theorem squaring (V a j : ℕ) :
    (8 * (V + (rows a + a))) ^ (2 ^ j) ≤ 8 * builtBound V a j := by
  induction j with
  | zero => simp only [pow_zero, pow_one, builtBound, le_refl]
  | succ j ih =>
    rw [pow_succ 2, pow_mul, builtBound]
    apply (Nat.pow_le_pow_left ih 2).trans
    unfold pair
    nlinarith

private theorem accumulated (e d a : ℕ) (he : e = 2 ^ 10) :
    (64 * a ^ 2) ^ (e ^ (d + 1)) ≤ 8 * (etaFamily d).bound a := by
  have step (V : ℕ) :
      (8 * (V + (rows a + a))) ^ e ≤ 8 * builtBound V a 10 := by
    rw [he]
    exact squaring V a 10
  induction d with
  | zero =>
    have le : 64 * a ^ 2 ≤ 8 * (0 + (rows a + a)) := by unfold rows; nlinarith
    rw [Nat.zero_add, pow_one]
    exact (Nat.pow_le_pow_left le e).trans (step 0)
  | succ d ih =>
    rw [pow_succ e, pow_mul]
    have le := ih.trans (Nat.mul_le_mul_left 8 (Nat.le_add_right _ (rows a + a)))
    exact (Nat.pow_le_pow_left le e).trans (step _)

theorem eta_growth (d a : ℕ) :
    (64 * a ^ 2) ^ (1024 ^ (d + 1)) ≤ 8 * (etaFamily d).bound a :=
  accumulated 1024 d a (by decide)

/-- A bound with an arbitrary bit threshold to avoid evaluating the
large numeric codes in any concrete instance. -/
theorem eta_bits {a d b : ℕ} (ha : 0 < a) (hb : 3 + b < 6 * 1024 ^ (d+1)) :
    2 ^ b < (etaFamily d).bound a := by
  have le : 2^6 ≤ 64 * a^2 :=
    Nat.le_mul_of_pos_right 64 (Nat.pow_pos ha)
  apply Nat.lt_of_mul_lt_mul_left (a := 8)
  calc
    8 * 2^b = 2^(3+b) := (pow_add 2 3 b).symm
    _ < 2^(6 * 1024^(d+1)) := Nat.pow_lt_pow_right (by decide) hb
    _ = (2^6) ^ (1024^(d+1)) := pow_mul 2 6 _
    _ ≤ _ := (Nat.pow_le_pow_left le _).trans (eta_growth d a)

theorem first_bound : 2 ^ 6000 < (etaFamily 0).bound (1 : ℕ) :=
  eta_bits (by decide) (by decide)

theorem first_count : 2 ^ 6000 < Nat.card (Triples (etaFamily 1) 1) :=
  first_bound.trans ((Nat.lt_succ_self _).trans_le (eta_count 0 (by decide : 0 < 1)))

#print axioms triples_finite
#print axioms endpoint_mem
#print axioms endpoint_injective
#print axioms lift_count
#print axioms eta_count
#print axioms squaring
#print axioms eta_growth
#print axioms eta_bits
#print axioms first_bound
#print axioms first_count
end ArithCheck173
