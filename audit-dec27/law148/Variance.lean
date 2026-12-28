import Std

/-! A signed two-test identity and finite second-moment estimate.
    No independence of the machine's errors is assumed. -/
namespace Variance148
open Lean.Grind

variable {R Ω : Type} [CommRing R]

def val (z : Bool) : R := if z then 1 else 0

def sign (a b : Bool) : R := if a == b then 1 else -1

/-- An abstract normalized linear expectation. -/
structure Mean (Ω R : Type) [CommRing R] where
  eval : (Ω → R) → R
  const : ∀ c, eval (fun _ => c) = c
  add : ∀ f g, eval (fun x => f x + g x) = eval f + eval g
  scale : ∀ c f, eval (fun x => c * f x) = c * eval f

/-- The first true answer is fixed, but both predictions can change
    when the larger table is changed. -/
theorem combine (a b r t : Bool) :
    (sign a r : R) * sign b t = sign (a ^^ b ^^ r) t := by
  cases a <;> cases b <;> cases r <;> cases t <;> simp [sign] <;> grind

theorem pair_yes (Y : Mean Ω R) (a b : Ω → Bool) (r : Bool) :
    Y.eval (fun x => sign (a x) r * sign (b x) true) =
      2 * Y.eval (fun x => val (a x ^^ b x ^^ r)) + (-1) := by
  let c (x : Ω) := a x ^^ b x ^^ r
  have e : (fun x => (sign (a x) r : R) * sign (b x) true) =
      fun x => 2 * (val (c x) : R) + (-1) := by
    funext x
    rw [combine]
    change sign (c x) true = _
    cases c x <;> simp [val, sign] <;> grind
  rw [e, Y.add (fun x => 2 * val (c x)) (fun _ => -1),
    Y.scale 2 (fun x => val (c x)), Y.const]

theorem pair_no (B : Mean Ω R) (a b : Ω → Bool) (r : Bool) :
    B.eval (fun x => sign (a x) r * sign (b x) false) =
      (-2) * B.eval (fun x => val (a x ^^ b x ^^ r)) + 1 := by
  let c (x : Ω) := a x ^^ b x ^^ r
  have e : (fun x => (sign (a x) r : R) * sign (b x) false) =
      fun x => (-2) * (val (c x) : R) + 1 := by
    funext x
    rw [combine]
    change sign (c x) false = _
    cases c x <;> simp [val, sign] <;> grind
  rw [e, B.add (fun x => (-2) * val (c x)) (fun _ => 1),
    B.scale (-2) (fun x => val (c x)), B.const]

/-- Twice the balanced expectation of the product equals twice the
    YES minus NO acceptance gap of a single XOR test. -/
theorem pair_gap (Y B : Mean Ω R) (a b : Ω → Bool) (r : Bool) :
    Y.eval (fun x => sign (a x) r * sign (b x) true) +
    B.eval (fun x => sign (a x) r * sign (b x) false) =
    2 * (Y.eval (fun x => val (a x ^^ b x ^^ r)) -
         B.eval (fun x => val (a x ^^ b x ^^ r))) := by
  rw [pair_yes, pair_no]
  grind

def total (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => total f n + f n

def copies (n : Nat) (a : R) := total (fun _ => a) n

def partialSum (X : Nat → Ω → R) (n : Nat) (x : Ω) := total (fun j => X j x) n

def prod (E : Mean Ω R) (f g : Ω → R) := E.eval (fun x => f x * g x)

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

/-- A finite convex mixture of tests, allowing arbitrary real weights. -/
inductive Mix (base : (Ω → R) → Prop) : (Ω → R) → Prop
  | single {f} (h : base f) : Mix base f
  | join {f g} (u v : R) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v = 1)
      (hf : Mix base f) (hg : Mix base g) : Mix base (fun x => u*f x + v*g x)

theorem convex (a b c u v : R) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v=1) (ha : a≤c) (hb : b≤c) :
    u*a + v*b ≤ c := by
  have x := OrderedRing.mul_le_mul_of_nonneg_left ha hu
  have y := OrderedRing.mul_le_mul_of_nonneg_left hb hv
  have z : u*c + v*c = c := by rw [← Semiring.right_distrib, h, Semiring.one_mul]
  grind

theorem mix_left (E : Mean Ω R) {A : (Ω → R) → Prop} {f : Ω → R} (hf : Mix A f)
    (g : Ω → R) (c : R) (h : ∀ a, A a → prod E a g ≤ c) : prod E f g ≤ c := by
  induction hf with
  | single ha => exact h _ ha
  | @join f f' u v hu hv huv _ _ ih ih' =>
    have id : (fun x => (u * f x + v * f' x) * g x) =
        fun x => u * (f x * g x) + v * (f' x * g x) := by
      funext x
      grind
    unfold prod
    rw [id, E.add (fun x => u * (f x * g x)) (fun x => v * (f' x * g x)),
      E.scale u (fun x => f x * g x), E.scale v (fun x => f' x * g x)]
    exact convex _ _ _ _ _ hu hv huv ih ih'

theorem mix_pair (E : Mean Ω R) {A B : (Ω → R) → Prop} {f g : Ω → R}
    (hf : Mix A f) (hg : Mix B g) (c : R)
    (h : ∀ a b, A a → B b → prod E a b ≤ c) : prod E f g ≤ c := by
  have symm (s t : Ω → R) : prod E s t = prod E t s := by
    unfold prod
    congr 1
    funext x
    grind
  apply mix_left E hf
  intro a ha
  rw [symm]
  apply mix_left E hg
  intro b hb
  rw [symm]
  exact h a b ha hb

omit [Std.LawfulOrderLT R] in
theorem column (E : Mean Ω R) (X : Nat → Ω → R) (δ : Nat → R)
    (k : Nat) (h : ∀ j, j < k → prod E (X j) (X k) ≤ δ k) :
    prod E (partialSum X k) (X k) ≤ copies k (δ k) := by
  suffices ∀ m, m ≤ k → prod E (partialSum X m) (X k) ≤ copies m (δ k) from this k (by omega)
  intro m
  induction m with
  | zero =>
    intro _
    simp [prod, partialSum, total, copies, Semiring.zero_mul, E.const, Std.le_refl]
  | succ m ih =>
    intro hm
    have eq : prod E (partialSum X (m+1)) (X k) =
        prod E (partialSum X m) (X k) + prod E (X m) (X k) := by
      unfold prod
      simp only [partialSum, total, Semiring.right_distrib]
      rw [E.add (fun x => total (fun j => X j x) m * X k x) (fun x => X m x * X k x)]
    rw [eq]
    exact OrderedAdd.add_le_add (ih (by omega)) (h m (by omega))

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem expand (E : Mean Ω R) (X : Nat → Ω → R) (n : Nat) :
    prod E (partialSum X (n+1)) (partialSum X (n+1)) =
    prod E (partialSum X n) (partialSum X n) + prod E (X n) (X n) +
    2 * prod E (partialSum X n) (X n) := by
  let a := partialSum X n
  let b := X n
  have eq : (fun x => partialSum X (n+1) x * partialSum X (n+1) x) =
      fun x => (a x*a x + b x*b x) + 2 * (a x*b x) := by
    funext x
    change (a x+b x)*(a x+b x) = _
    grind
  unfold prod
  rw [eq, E.add (fun x => a x*a x + b x*b x) (fun x => 2 * (a x*b x)),
    E.add (fun x => a x*a x) (fun x => b x*b x), E.scale 2 (fun x => a x*b x)]

/-- No assumption of independence, nor that each signed test has zero mean. -/
theorem moment (E : Mean Ω R) (X : Nat → Ω → R) (δ : Nat → R)
    (n : Nat) (diag : ∀ k, k < n → prod E (X k) (X k) ≤ 1)
    (cross : ∀ j k, j < k → k < n → prod E (X j) (X k) ≤ δ k) :
    prod E (partialSum X n) (partialSum X n) ≤
      copies n 1 + 2 * total (fun k => copies k (δ k)) n := by
  induction n with
  | zero =>
    simp [prod, partialSum, total, copies, Semiring.mul_zero,
      Semiring.add_zero, E.const, Std.le_refl]
  | succ n ih =>
    rw [expand]
    specialize ih (fun k hk => diag k (by omega)) (fun j k hj hk => cross j k hj (by omega))
    have d := diag n (by omega)
    have c := column E X δ n (fun j hj => cross j n hj (by omega))
    change _ ≤ copies n 1 + 1 + 2 * (total (fun k => copies k (δ k)) n + copies n (δ n))
    grind

/-- Pass from estimates on pairs of fixed-input tests to any finite
    input mixtures at each length, on the same finite oracle marginal. -/
theorem mixed_moment (E : Mean Ω R) (X : Nat → Ω → R) (δ : Nat → R) (n : Nat)
    (base : Nat → (Ω → R) → Prop)
    (mixed : ∀ k, k < n → Mix (base k) (X k))
    (diag : ∀ k, k < n → ∀ a b, base k a → base k b → prod E a b ≤ 1)
    (cross : ∀ j k, j < k → k < n → ∀ a b, base j a → base k b → prod E a b ≤ δ k) :
    prod E (partialSum X n) (partialSum X n) ≤
      copies n 1 + 2 * total (fun k => copies k (δ k)) n := by
  apply moment
  · intro k hk
    exact mix_pair E (mixed k hk) (mixed k hk) 1 (diag k hk)
  · intro j k hj hk
    exact mix_pair E (mixed j (by omega)) (mixed k hk) (δ k) (cross j k hj hk)

#print axioms combine
#print axioms pair_gap
#print axioms mix_pair
#print axioms column
#print axioms expand
#print axioms moment
#print axioms mixed_moment
end Variance148
