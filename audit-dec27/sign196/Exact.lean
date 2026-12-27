import Std

/-!
An integer calculation for a walk on the odd permutations. This file
uses only Std. A move is a permutation given by mutually inverse maps.
The caller supplies a multiplicative parity function with τ even and a
duplicate-free enumeration of the odd permutations. Neither the sign
homomorphism nor the cardinality n!/2 is assumed to follow from Std.
-/

namespace ExactWalk

section Sums
variable {α : Type}

def total (xs : List α) (f : α → Int) : Int := (xs.map f).sum

theorem total_perm {xs ys : List α} (p : xs.Perm ys) (f : α → Int) :
    total xs f = total ys f := by
  induction p with
  | nil => rfl
  | cons a _ ih => change f a + _ = f a + _; exact congrArg (f a + ·) ih
  | swap a b l =>
    change f b + (f a + total l f) = f a + (f b + total l f)
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem total_congr {xs : List α} {f g : α → Int} (eq : ∀ a ∈ xs, f a = g a) :
    total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left eq]

theorem total_add (xs : List α) (f g : α → Int) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem total_ones (xs : List α) : total xs (fun _ => 1) = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem permute {xs : List α} (nd : xs.Nodup) (u : α → α)
    (inv : ∀ a, u (u a) = a) (closed : ∀ a ∈ xs, u a ∈ xs) :
    (xs.map u).Perm xs := by
  have nodup (ys : List α) (d : ys.Nodup) : (ys.map u).Nodup := by
    induction ys with
    | nil => exact List.nodup_nil
    | cons a ys ih =>
      rw [List.nodup_cons] at d
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih d.2⟩
      intro bad
      obtain ⟨b, hb, h⟩ := List.mem_map.mp bad
      have eq := congrArg u h
      rw [inv, inv] at eq
      exact d.1 (eq ▸ hb)
  apply (List.perm_ext_iff_of_nodup (nodup xs nd) nd).mpr
  intro a
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact closed b hb
  · intro h
    exact List.mem_map.mpr ⟨u a, closed a h, inv a⟩

theorem cancels {xs : List α} (u : α → α) (p : (xs.map u).Perm xs)
    (f : α → Int) (flip : ∀ a, f (u a) = -f a) : total xs f = 0 := by
  have neg (ys : List α) : total (ys.map u) f = -total ys f := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      simp only [total, List.map_cons, List.sum_cons, flip] at ih ⊢
      omega
  have eq := total_perm p f
  rw [neg] at eq
  omega

end Sums

structure Move (n : Nat) where
  go : Fin n → Fin n
  back : Fin n → Fin n
  gb : ∀ i, go (back i) = i
  bg : ∀ i, back (go i) = i

variable {n : Nat}

theorem same {p q : Move n} (f : ∀ i, p.go i = q.go i) (b : ∀ i, p.back i = q.back i) :
    p = q := by
  have f' := funext f
  have b' := funext b
  cases p
  cases q
  simp only [Move.mk.injEq] at *
  exact ⟨f', b'⟩

def mul (p q : Move n) : Move n where
  go i := p.go (q.go i)
  back i := q.back (p.back i)
  gb i := by rw [q.gb, p.gb]
  bg i := by rw [p.bg, q.bg]

def inv (p : Move n) : Move n := ⟨p.back, p.go, p.bg, p.gb⟩

/-- Two disjoint transpositions (0 1)(3 4), fixing point 2. -/
def swapPair : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 4
  | 4 => 3
  | i + 5 => i + 5

def center : Nat → Int
  | 0 => 1
  | 1 => -1
  | _ + 2 => 0

theorem swap_twice (i : Nat) : swapPair (swapPair i) = i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

theorem center_swap (i : Nat) : center (swapPair i) = -center i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

variable (hn : 5 ≤ n)

def tau (i : Fin n) : Fin n :=
  ⟨swapPair i.val, by
    have hi := i.isLt
    generalize i.val = j at *
    unfold swapPair
    split <;> omega⟩

theorem tau_twice (i : Fin n) : tau hn (tau hn i) = i :=
  Fin.ext (swap_twice i.val)

def mirror : Move n := ⟨(tau hn), (tau hn), tau_twice hn, tau_twice hn⟩

def f (g : Move n) : Int := center (g.go ⟨2, by omega⟩).val

def weight (g : Move n) : Int := 1 + f hn g

theorem weight_range (g : Move n) : 0 ≤ weight hn g ∧ weight hn g ≤ 2 := by
  unfold weight f center
  split <;> omega

theorem left_twice (g : Move n) : mul (mirror hn) (mul (mirror hn) g) = g := by
  apply same
  · intro i; exact tau_twice hn _
  · intro i; exact congrArg g.back (tau_twice hn i)

theorem right_twice (g : Move n) : mul (mul g (mirror hn)) (mirror hn) = g := by
  apply same
  · intro i; exact congrArg g.go (tau_twice hn i)
  · intro i; exact tau_twice hn _

theorem left_flip (g : Move n) : f hn (mul (mirror hn) g) = -f hn g :=
  center_swap (g.go ⟨2, by omega⟩).val

theorem right_fixed (g : Move n) : f hn (mul g (mirror hn)) = f hn g := rfl

theorem partner_flip (g h : Move n) :
    f hn (mul (inv (mul g (mirror hn))) h) = -f hn (mul (inv g) h) :=
  left_flip hn (mul (inv g) h)

/-- The three nonconstant terms in (1+f(g))(1+f(g⁻¹h)) sum to zero. -/
theorem centered (xs : List (Move n)) (nd : xs.Nodup)
    (L : ∀ g ∈ xs, mul (mirror hn) g ∈ xs) (R : ∀ g ∈ xs, mul g (mirror hn) ∈ xs)
    (h : Move n) :
    total xs (f hn) = 0 ∧
    total xs (fun g => f hn (mul (inv g) h)) = 0 ∧
    total xs (fun g => f hn g * f hn (mul (inv g) h)) = 0 := by
  have pl := permute nd _ (left_twice hn) L
  have pr := permute nd _ (right_twice hn) R
  refine ⟨cancels _ pl _ (left_flip hn), cancels _ pr _ (fun g => partner_flip hn g h), ?_⟩
  apply cancels _ pr
  intro g
  rw [right_fixed, partner_flip, Int.mul_neg]


/-- A finite list of odd permutations, with the parity identities used
in the argument. No probabilities or inequalities appear in these fields. -/
structure OddList (bound : 5 ≤ n) where
  odd : Move n → Bool
  product : ∀ a b, odd (mul a b) = (odd a != odd b)
  inverse : ∀ a, odd (inv a) = odd a
  tauEven : odd (mirror bound) = false
  xs : List (Move n)
  nd : xs.Nodup
  members : ∀ a, a ∈ xs ↔ odd a = true

variable (O : OddList hn)

theorem left_closed (g : Move n) (hg : g ∈ O.xs) : mul (mirror hn) g ∈ O.xs := by
  rw [O.members, O.product, O.tauEven, (O.members g).mp hg]
  rfl

theorem right_closed (g : Move n) (hg : g ∈ O.xs) : mul g (mirror hn) ∈ O.xs := by
  rw [O.members, O.product, O.tauEven, (O.members g).mp hg]
  rfl

theorem normalized : total O.xs (weight hn) = (O.xs.length : Int) := by
  have z := cancels _ (permute O.nd _ (left_twice hn) (left_closed hn O)) _ (left_flip hn)
  unfold weight
  rw [total_add O.xs (fun _ => 1) (f hn), total_ones, z, Int.add_zero]

theorem expanded (h : Move n) :
    total O.xs (fun g => weight hn g * weight hn (mul (inv g) h)) = (O.xs.length : Int) := by
  let b := fun g => f hn (mul (inv g) h)
  let c := fun g => f hn g * b g
  have expand (g : Move n) :
      weight hn g * weight hn (mul (inv g) h) = (1 + f hn g) + b g + c g := by
    change (1 + f hn g) * (1 + b g) = (1 + f hn g) + b g + f hn g * b g
    rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.one_mul]
    omega
  obtain ⟨_, second, cross⟩ := centered hn O.xs O.nd (left_closed hn O) (right_closed hn O) h
  calc
    _ = total O.xs (fun g => (weight hn g + b g) + c g) := total_congr fun g _ => expand g
    _ = total O.xs (weight hn) + total O.xs b + total O.xs c := by
      rw [total_add O.xs (fun g => weight hn g + b g) c, total_add O.xs (weight hn) b]
    _ = _ := by
      change total O.xs b = 0 at second
      change total O.xs c = 0 at cross
      rw [normalized, second, cross, Int.add_zero, Int.add_zero]

theorem total_zero (xs : List (Move n)) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change 0 + total xs (fun _ => 0) = 0
    rw [ih, Int.zero_add]

theorem total_times (xs : List (Move n)) (v : Move n → Int) (z : Int) :
    total xs (fun a => v a * z) = total xs v * z := by
  induction xs with
  | nil => exact (Int.zero_mul z).symm
  | cons a xs ih =>
    change v a * z + total xs (fun a => v a * z) = (v a + total xs v) * z
    rw [ih, Int.add_mul]

/-- Integer weights of words of length k+1 with product h. Each call
removes the first letter g and asks for the remaining product g⁻¹h. -/
def count : Nat → Move n → Int
  | 0, h => if O.odd h then weight hn h else 0
  | k+1, h => total O.xs fun g => weight hn g * count k (mul (inv g) h)

theorem two (h : Move n) :
    count hn O 1 h = if O.odd h then 0 else (O.xs.length : Int) := by
  rw [count]
  cases hh : O.odd h with
  | false =>
    change total O.xs _ = (O.xs.length : Int)
    rw [← expanded hn O h]
    apply total_congr
    intro g hg
    simp [count, O.product, O.inverse, (O.members g).mp hg, hh]
  | true =>
    change total O.xs _ = 0
    rw [← total_zero O.xs]
    apply total_congr
    intro g hg
    simp [count, O.product, O.inverse, (O.members g).mp hg, hh]

/-- Parity after k+2 steps, starting with even at k=0. -/
def parity : Nat → Bool
  | 0 => false
  | k+1 => !(parity k)

/-- At every length r=k+2, the weighted count of each destination of
the right parity is exactly N^(r-1), where N is the number of odds.
The opposite parity has count zero. -/
theorem all_powers (k : Nat) (h : Move n) :
    count hn O (k+1) h = if O.odd h = parity k then (O.xs.length : Int) ^ (k+1) else 0 := by
  induction k generalizing h with
  | zero =>
    rw [two]
    cases O.odd h <;> simp [parity, Int.pow_one]
  | succ k ih =>
    rw [count, parity]
    let z : Int := if O.odd h = !(parity k) then (O.xs.length : Int) ^ (k+1) else 0
    have reduction : total O.xs (fun g => weight hn g * count hn O (k+1) (mul (inv g) h)) =
        total O.xs (fun g => weight hn g * z) := by
      apply total_congr
      intro g hg
      rw [ih, O.product, O.inverse, (O.members g).mp hg]
      unfold z
      cases O.odd h <;> cases parity k <;> rfl
    rw [reduction, total_times, normalized]
    unfold z
    split
    · exact (Int.pow_succ' _ (k+1)).symm
    · rw [Int.mul_zero]

#print axioms weight_range
#print axioms centered
#print axioms normalized
#print axioms two
#print axioms all_powers
end ExactWalk
