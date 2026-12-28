import Length

/-! The coefficient module K and a permutation of its nonzero elements
both witness failure of the same attachment. -/
namespace WallFinite
variable {K M : Type} [Field K] [AddCommGroup M]

theorem intertwine_pow (T : AddMonoid.End M) (v : K →+ M) (a : K)
    (step : ∀ y, T (v y) = v (a*y)) (k : ℕ) (y : K) :
    (T^k) (v y) = v (a^k*y) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_mul];rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_assoc]
    change T ((T^k) (v y)) = _
    rw [ih,step]

theorem intertwine_block (T : AddMonoid.End M) (v : K →+ M) (a : K)
    (step : ∀ y, T (v y) = v (a*y)) (k : ℕ) (y : K) :
    block T k (v y) = v (block a k * y) := by
  induction k generalizing y with
  | zero => change v y = v (1 * y); rw [one_mul]
  | succ k ih =>
    change block T k ((T^(k+1)) (v y) - v y) = v (block a (k+1) * y)
    rw [intertwine_pow T v a step,← map_sub,ih,block, mul_assoc,sub_mul,one_mul]

theorem intertwine_change (T : AddMonoid.End M) (v : K →+ M) (a : K)
    (step : ∀ y, T (v y) = v (a*y)) (r : ℕ) (y : K) :
    change T r (v y) = v (change a r * y) := by
  change v y - (block T (r-1)^r) (v y) = v ((1 - block a (r-1)^r)*y)
  rw [intertwine_pow _ v _ (intertwine_block T v a step _),sub_mul,one_mul,map_sub]

def scalar (a : K) : AddMonoid.End K where
  toFun x := a*x
  map_zero' := mul_zero a
  map_add' := mul_add a

def shift (a : Kˣ) : AddMonoid.End (Kˣ → K) where
  toFun v i := v (a*i)
  map_zero' := rfl
  map_add' _ _ := rfl

def column (K : Type) [Field K] : K →+ (Kˣ → K) where
  toFun x i := (i:K)*x
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

theorem at_threshold [Fintype K] {r : ℕ} (size : Fintype.card K = r+1) :
    ∃ a : Kˣ, orderOf a = r ∧ change (scalar (a:K)) r = 0 ∧
      ¬ Function.Injective (⇑(change (shift a) r : AddMonoid.End (Kˣ → K))) := by
  obtain ⟨a,ord,h⟩ := field_zero r size
  refine ⟨a,ord,?_,?_⟩
  · ext y
    have e := intertwine_change (scalar (a:K)) (AddMonoidHom.id K) (a:K) (fun _ => rfl) r y
    rw [h,zero_mul] at e
    exact e
  · have e := intertwine_change (shift a) (column K) (a:K)
        (fun y => funext fun i => by
          change ((a*i : Kˣ) : K)*y = (i:K)*((a:K)*y)
          rw [Units.val_mul,mul_comm (a:K),mul_assoc]) r 1
    rw [h,zero_mul,map_zero] at e
    intro inj
    have bad := congrFun (inj (e.trans (map_zero (change (shift a) r)).symm)) (1 : Kˣ)
    simp [column] at bad

#print axioms intertwine_pow
#print axioms intertwine_block
#print axioms intertwine_change
#print axioms at_threshold
end WallFinite
