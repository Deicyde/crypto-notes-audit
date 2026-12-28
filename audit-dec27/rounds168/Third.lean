import Std

namespace Three168

/-- Number of ordered draws of length r from m different objects. -/
def fall (m : Nat) : Nat → Nat
  | 0 => 1
  | r+1 => fall m r * (m-r)

theorem fall_first (m r : Nat) : fall m (r+1) = m * fall (m-1) r := by
  induction r with
  | zero => simp [fall]
  | succ r ih =>
    rw [fall,ih,fall,Nat.mul_assoc,Nat.sub_sub,Nat.add_comm 1 r]

theorem too_many (m r : Nat) (lt : m < r) : fall m r = 0 := by
  cases r with
  | zero => omega
  | succ r => rw [fall,Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero]

theorem fall_split (m a b : Nat) : fall m (a+b) = fall m a * fall (m-a) b := by
  induction b with
  | zero => simp [fall]
  | succ b ih =>
    rw [← Nat.add_assoc,fall,ih,fall,Nat.mul_assoc,Nat.sub_sub]

theorem sparse (s m a : Nat) (half : 2*s ≤ m) : 2^a * fall s a ≤ fall m a := by
  induction a with
  | zero => simp [fall]
  | succ a ih =>
    rw [Nat.pow_succ, fall, fall]
    calc
      _ = 2^a * fall s a * (2 * (s-a)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul ih (by omega)

/-- Sum over subsets of the r draw positions, grouped by the counts
    chosen (a) and omitted (b). -/
def expand : Nat → (Nat → Nat → Nat) → Nat
  | 0,f => f 0 0
  | r+1,f => expand r (fun a b => f (a+1) b + f a (b+1))

theorem linear (r x y : Nat) (f g : Nat → Nat → Nat) :
    expand r (fun a b => x*f a b + y*g a b) = x*expand r f + y*expand r g := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    rw [expand,expand,expand,← ih]
    apply congrArg (expand r)
    funext a b
    simp only [Nat.mul_add]
    ac_rfl

theorem sum_estimate (r c : Nat) (f : Nat → Nat → Nat)
    (h : ∀ a b, a+b = r → f a b ≤ 2^b * c) : expand r f ≤ 3^r * c := by
  induction r generalizing c f with
  | zero => simpa [expand] using h 0 0 rfl
  | succ r ih =>
    rw [expand,Nat.pow_succ,Nat.mul_assoc]
    apply ih
    intro a b eq
    calc
      _ ≤ 2^b*c + 2^(b+1)*c := Nat.add_le_add (h _ _ (by omega)) (h _ _ (by omega))
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc (2^b) 2 c, Nat.mul_left_comm (2^b) 2 c, Nat.mul_left_comm (2^b) 3 c]; omega

/-- At each draw there are s marked options and t unmarked options.
    A marked draw doubles the weight. -/
def moment (s t : Nat) : Nat → Nat
  | 0 => 1
  | r+1 => 2*s*moment (s-1) t r + t*moment s (t-1) r

/-- For one specified subset of positions, all a must be marked.
    The remaining b can use any of the remaining objects. -/
def ways (s t a b : Nat) := fall s a * fall (s+t-a) b

theorem split_ways (s t a b : Nat) :
    2*s*ways (s-1) t a b + t*ways s (t-1) a b = ways s t (a+1) b + ways s t a (b+1) := by
  have left : 2*s*ways (s-1) t a b = 2 * fall s (a+1) * fall (s+t-a-1) b := by
    rw [ways,fall_first]
    cases s with
    | zero => simp
    | succ s =>
      rw [show s+1-1+t-a = s+1+t-a-1 by omega]
      ac_rfl
  have right : t*ways s (t-1) a b = t * fall s a * fall (s+t-a-1) b := by
    rw [ways]
    cases t with
    | zero => simp
    | succ t =>
      rw [show s+(t+1-1)-a = s+(t+1)-a-1 by omega]
      ac_rfl
  rw [left,right,ways,ways,fall_first (s+t-a),show s+t-(a+1) = s+t-a-1 by omega,
    fall]
  by_cases ok : a ≤ s
  · have eq : 2*(s-a)+t = (s-a)+(s+t-a) := by omega
    have h := congrArg (fun c => c * fall s a * fall (s+t-a-1) b) eq
    simpa only [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  · rw [too_many s a (by omega)]
    simp

theorem moment_expand (r s t : Nat) : moment s t r = expand r (ways s t) := by
  induction r generalizing s t with
  | zero => rfl
  | succ r ih =>
    rw [moment,ih,ih,← linear,expand]
    exact congrArg (expand r) (funext fun a => funext fun b => split_ways _ _ a b)

theorem moment_bound (r s t : Nat) (half : s ≤ t) :
    2^r * moment s t r ≤ 3^r * fall (s+t) r := by
  have scale : expand r (fun a b => 2^r * ways s t a b) = 2^r * expand r (ways s t) := by
    simpa using linear r (2^r) 0 (ways s t) (ways s t)
  rw [moment_expand, ← scale]
  apply sum_estimate
  rintro a b rfl
  rw [ways,Nat.pow_add,fall_split]
  calc
    _ = 2^b * (2^a * fall s a * fall (s+t-a) b) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (sparse _ _ _ (by omega)))

/-- Count ordered draws with at least j marked entries. -/
def tails (s t : Nat) : Nat → Nat → Nat
  | 0,j => if j = 0 then 1 else 0
  | r+1,j => s*tails (s-1) t r (j-1) + t*tails s (t-1) r j

theorem markov (r s t j : Nat) : 2^j * tails s t r j ≤ moment s t r := by
  induction r generalizing s t j with
  | zero =>
    cases j <;> simp [tails,moment]
  | succ r ih =>
    rw [tails,Nat.mul_add,moment]
    apply Nat.add_le_add
    · calc
        _ ≤ 2^(j-1+1) * (s * tails (s-1) t r (j-1)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2*s*(2^(j-1)*tails (s-1) t r (j-1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (ih _ _ _)
    · rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (ih _ _ _)

/-- With at most half the population marked, the probability of at
    least 2h marks among 3h draws without replacement is at most (27/32)^h.
    The inequality of counts also covers insufficient populations. -/
theorem sparse_tail (h s t : Nat) (half : s ≤ t) :
    32^h * tails s t (3*h) (2*h) ≤ 27^h * fall (s+t) (3*h) := by
  have h1 := Nat.mul_le_mul_left (2^(3*h)) (markov (3*h) s t (2*h))
  have h2 := Nat.le_trans h1 (moment_bound (3*h) s t half)
  rw [← Nat.mul_assoc,← Nat.pow_add,← Nat.add_mul,Nat.pow_mul 2,Nat.pow_mul 3] at h2
  exact h2

end Three168

#print axioms Three168.fall_first
#print axioms Three168.too_many
#print axioms Three168.fall_split
#print axioms Three168.sparse
#print axioms Three168.linear
#print axioms Three168.sum_estimate
#print axioms Three168.split_ways
#print axioms Three168.moment_expand
#print axioms Three168.moment_bound
#print axioms Three168.markov
#print axioms Three168.sparse_tail

namespace Three168

/-- One first-phase position, carrying phase, base and query bits. -/
structure Slot where
  y : Bool
  b : Bool
  v : Bool

def stable (z : Slot) := z.y == z.b
def witness (z : Slot) := z.y != z.v
def keep (z : Slot) := stable z && witness z
def baseMiss (z : Slot) := z.b != z.v
def tailMiss (z : Slot) := z.v

/-- Only the agreement slots can survive overwriting the whole block
    with the base string. Every survivor is a mismatch for both strings. -/
theorem surviving (xs : List Slot) :
    xs.countP keep = (xs.filter stable).countP baseMiss ∧
    xs.countP keep ≤ xs.countP witness ∧ xs.countP keep ≤ xs.countP baseMiss := by
  have common (x : Slot) : keep x = (stable x && baseMiss x) := by
    rcases x with ⟨y,b,v⟩
    cases y <;> cases b <;> cases v <;> rfl
  refine ⟨?_,List.countP_mono_left (fun x _ e => (Bool.and_eq_true _ _ |>.mp e).2),?_⟩
  · rw [List.countP_filter]
    apply congrArg (fun p => xs.countP p)
    funext x
    rw [common, Bool.and_comm]
  · apply List.countP_mono_left
    intro x _ h
    rw [common] at h
    exact (Bool.and_eq_true _ _ |>.mp h).2

def marks (a : Bool) (z : Slot) := z.v == a

/-- If ones are scarce we count disagreements with Y. If zeros are
    scarce we count disagreements with the terminal zero write. -/
def other (a : Bool) : Slot → Bool := if a then witness else tailMiss

theorem split_bits (a : Bool) (xs : List Slot) (eligible : ∀ z ∈ xs, z.y = true ∧ z.b = false) :
    xs.countP (marks a) + xs.countP (other a) = xs.length := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    have h := ih (fun x hx => eligible x (List.mem_cons_of_mem _ hx))
    have y := (eligible z List.mem_cons_self).1
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    have part : (if marks a z then 1 else 0) + (if other a z then 1 else 0) = 1 := by
      cases a <;> cases hv : z.v <;> simp [other,marks,witness,tailMiss,y,hv]
    omega

/-- Select 3h of the slots known to be Y=1,B=0. -/
def Typical (a : Bool) (h : Nat) (xs : List Slot) : Prop :=
  ∃ sample : List Slot, sample.Sublist xs ∧ sample.length = 3*h ∧
    (∀ z ∈ sample, z.y = true ∧ z.b = false) ∧ sample.countP (marks a) < 2*h

theorem enough (a : Bool) (h : Nat) (xs : List Slot) (ok : Typical a h xs) :
    h ≤ xs.countP (other a) := by
  obtain ⟨sample,inside,size,eligible,few⟩ := ok
  have eq := split_bits a sample eligible
  exact Nat.le_trans (by omega : h ≤ sample.countP (other a)) inside.countP_le

/-- There cannot be a light block followed by a nonempty light
    zero-write tail. Use only one later block in the tail. -/
theorem cutoff {a : Bool} {h : Nat} {first later tail : List Slot}
    (good : Typical a h first) (next : Typical a h later)
    (inside : later.Sublist tail) (light : first.countP witness < h) :
    h ≤ tail.countP tailMiss := by
  cases a with
  | true => exact False.elim (Nat.not_le_of_lt light (enough true h first good))
  | false => exact Nat.le_trans (enough false h later next) inside.countP_le

end Three168

#print axioms Three168.surviving
#print axioms Three168.split_bits
#print axioms Three168.enough
#print axioms Three168.cutoff
