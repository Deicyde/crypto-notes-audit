import Std

/-! Integer comparisons for the bound of Note 170 at p = 2 and d = 3.
L denotes the product of the rule constant and the interpretation degree.
Q is four times the number of holes times the squared input formula size. -/
namespace FirstCrossing
set_option exponentiation.threshold 6000
set_option maxRecDepth 7000

def H (s : Nat) := (7*4^s)^6

def Wins (L n Q : Nat) : Prop :=
  ∃ s t : Nat, 1 ≤ s ∧ 1 ≤ t ∧ H s ≤ n ∧ L*t^4 < 2^s ∧ Q < 2^t

theorem board (s : Nat) : 2^(12*s+16) ≤ H s ∧ H s ≤ 2^(12*s+17) := by
  have form : H s = 2^(12*s) * 7^6 := by
    unfold H
    rw [Nat.mul_pow, Nat.mul_comm, ← Nat.pow_mul, show 4 = 2^2 by decide,
      ← Nat.pow_mul, show 2*(s*6) = 12*s by omega]
  rw [form, Nat.pow_add, Nat.pow_add]
  exact ⟨Nat.mul_le_mul_left _ (by decide), Nat.mul_le_mul_left _ (by decide)⟩

theorem strict {s j : Nat} (lt : s < j) : H s < H j :=
  Nat.lt_of_le_of_lt (board s).2 (Nat.lt_of_lt_of_le
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) (board j).1)

def Before (L j : Nat) : Prop := ∀ i : Fin j, 2^i.val ≤ L * (84*i.val+116)^4
def After (L j : Nat) : Prop := L * (84*j+216)^4 < 2^j

theorem no_early {L j n Q : Nat} (test : Before L j)
    (lo : 16*n^7 ≤ Q) (early : n < H j) : ¬Wins L n Q := by
  rintro ⟨s,t,_,_,fit,degree,better⟩
  have lt : s < j := by
    by_cases same : s = j
    · rw [same] at fit; omega
    by_cases rev : j < s
    · have := strict rev; omega
    omega
  have stop : t ≤ 84*s+116 := by
    by_cases e : 84*s+116 ≤ t
    · have test' : 2^s ≤ L*(84*s+116)^4 := test ⟨s,lt⟩
      have := Nat.le_trans test' (Nat.mul_le_mul_left L (Nat.pow_le_pow_left e 4))
      omega
    omega
  apply Nat.not_le_of_lt better
  calc
    _ ≤ 2^(84*s+116) := Nat.pow_le_pow_right (by decide) stop
    _ = 16*(2^(12*s+16))^7 := by
      rw [← Nat.pow_mul, show 84*s+116 = 4+(12*s+16)*7 by omega, Nat.pow_add 2 4]
    _ ≤ 16*n^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_trans (board s).1 fit) _)
    _ ≤ _ := lo

theorem stays_after {L j : Nat} (large : 7 ≤ j) (test : After L j) : After L (j+1) := by
  unfold After at *
  have delta : 6*(84*(j+1)+216) ≤ 7*(84*j+216) := by omega
  have step := Nat.pow_le_pow_left delta 4
  rw [Nat.mul_pow, Nat.mul_pow] at step
  have mul : (84*(j+1)+216)^4 ≤ 2*(84*j+216)^4 := by omega
  have next := Nat.mul_le_mul_left L mul
  rw [Nat.mul_left_comm L 2] at next
  rw [Nat.pow_succ 2 j]
  omega

theorem last_level {j n : Nat} (fits : H j ≤ n) : ∃ s, j ≤ s ∧ H s ≤ n ∧ n < H (s+1) := by
  induction fits with
  | refl => exact ⟨j, Nat.le_refl _, Nat.le_refl _, strict (Nat.lt_succ_self j)⟩
  | @step m _ ih =>
    obtain ⟨s, ge, left, right⟩ := ih
    by_cases available : H (s+1) ≤ m+1
    · exact ⟨s+1, by omega, available, Nat.lt_of_le_of_lt right (strict (Nat.lt_succ_self _))⟩
    · exact ⟨s,ge,by omega,by omega⟩

theorem all_later {L j n Q : Nat} (large : 7 ≤ j) (test : After L j)
    (hi : Q ≤ 4096*n^7) (late : H j ≤ n) : Wins L n Q := by
  obtain ⟨s, ge, left, right⟩ := last_level late
  have bound (i : Nat) (h : j ≤ i) : After L i := by
    induction h with
    | refl => exact test
    | step le ih => exact stays_after (Nat.le_trans large le) ih
  refine ⟨s, 84*s+216, by omega, by omega, left, bound s ge, ?_⟩
  calc
    _ ≤ 4096*n^7 := hi
    _ ≤ 4096*(2^(12*(s+1)+17))^7 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_trans (Nat.le_of_lt right) (board _).2) _)
    _ = 2^(12+(12*(s+1)+17)*7) := by rw [Nat.pow_add 2 12, Nat.pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem threshold {L j n Q : Nat} (test : Before L j ∧ After L j ∧ 7 ≤ j)
    (lo : 16*n^7 ≤ Q) (hi : Q ≤ 4096*n^7) : Wins L n Q ↔ H j ≤ n := by
  refine ⟨fun h => Nat.le_of_not_gt (fun e => no_early test.1 lo e h),
    all_later test.2.2 test.2.1 hi⟩

def Test (L j : Nat) := Before L j ∧ After L j ∧ 7 ≤ j

theorem thresholds : Test 1 49 ∧ Test 2 50 ∧ Test 31 54 ∧ Test 62 55 ∧
    Test 480 59 ∧ Test 960 60 ∧ Test 1632 61 := by
  unfold Test Before After
  decide

theorem dip_tests : Before 816 59 ∧ After 816 60 := by
  unfold Before After
  decide

theorem first_peak {Q : Nat} (hi : Q ≤ 4096*(H 59)^7) :
    Wins 816 (H 59) Q := by
  exact ⟨59,5155,by decide,by decide,Nat.le_refl _,by decide,Nat.lt_of_le_of_lt hi (by decide)⟩

theorem peak_interval {n Q : Nat} (fit59 : H 59 ≤ n) (miss60 : n < H 60) :
    Wins 816 n Q ↔ Q < 2^5155 := by
  refine ⟨?_,fun h => ⟨59,5155,by decide,by decide,fit59,by decide,h⟩⟩
  rintro ⟨s,t,_,_,fit,degree,better⟩
  have e : s ≤ 59 := by
    by_cases low : s < 60
    · omega
    by_cases same : s = 60
    · rw [same] at fit
      omega
    have := strict (show 60 < s by omega)
    omega
  have bound := Nat.lt_of_lt_of_le degree (Nat.pow_le_pow_right (by decide) e)
  have small : t ≤ 5155 := by
    apply Nat.le_of_not_gt
    intro large
    have : 2^59 ≤ 816*t^4 := Nat.le_trans (by decide : 2^59 ≤ 816*5156^4)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left large 4))
    omega
  exact Nat.lt_of_lt_of_le better (Nat.pow_le_pow_right (by decide) small)

theorem trough {Q : Nat} (lo : 16*(2^736)^7 ≤ Q) :
    ¬Wins 816 (2^736) Q := by
  rw [peak_interval (by decide : H 59 ≤ 2^736) (by decide)]
  exact Nat.not_lt_of_ge (Nat.le_trans (by decide : 2^5155 ≤ 16*(2^736)^7) lo)

theorem doubled {n Q : Nat} (lo : 16*n^7 ≤ Q) (hi : Q ≤ 4096*n^7) :
    Wins 816 n Q ↔ H 59 ≤ n ∧ (Q < 2^5155 ∨ H 60 ≤ n) := by
  have early := no_early dip_tests.1 lo
  have late := all_later (by decide : 7 ≤ 60) dip_tests.2 hi
  by_cases fits : H 59 ≤ n
  · by_cases next : H 60 ≤ n
    · exact ⟨fun _ => ⟨fits,Or.inr next⟩, fun _ => late next⟩
    · rw [peak_interval fits (by omega)]
      exact ⟨fun h => ⟨fits,Or.inl h⟩, fun h => h.2.resolve_right next⟩
  · exact ⟨fun w => False.elim (early (by omega) w), fun h => False.elim (fits h.1)⟩

/-- Twice the symbol count for ordinary or functional PHP on n+1 pigeons.
v=1 uses one copy of each pair, v=2 both orders. -/
def twice (n v : Nat) (functional : Bool) : Nat :=
  2*(n+1)*(2*n-1) + 5*v*(n*(n+1)*n + if functional then (n+1)*n*(n-1) else 0)

theorem twice_bounds (n v : Nat) (functional : Bool) (pos : 1 ≤ n) (one : 1 ≤ v) (two : v ≤ 2) :
    4*n^3 ≤ twice n v functional ∧ twice n v functional ≤ 64*n^3 := by
  have low := Nat.mul_le_mul_right n (Nat.mul_le_mul_left n (Nat.le_succ n))
  have high := Nat.mul_le_mul_right n (Nat.mul_le_mul_left n (show n+1 ≤ 2*n by omega))
  have a := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show n+1 ≤ 2*n by omega))
    (show 2*n-1 ≤ 2*n by omega)
  have b := Nat.mul_le_mul (Nat.mul_le_mul_right n (show n+1 ≤ 2*n by omega))
    (show n-1 ≤ n by omega)
  have c := Nat.mul_le_mul_left (n*n) pos
  have w : v = 1 ∨ v = 2 := by omega
  cases w <;> subst v <;> cases functional <;>
    simp only [twice, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one,
      Nat.two_mul, Nat.mul_two, Nat.add_mul, Nat.mul_add, Nat.reduceMul, Bool.false_eq_true,
      ite_true, ite_false] at a b c high low ⊢ <;> omega

def price (n v : Nat) (functional : Bool) := n * (twice n v functional)^2

theorem envelope (n v : Nat) (functional : Bool) (pos : 1 ≤ n) (one : 1 ≤ v) (two : v ≤ 2) :
    16*n^7 ≤ price n v functional ∧ price n v functional ≤ 4096*n^7 := by
  have sq (r : Nat) : n * (r*n^3)^2 = r^2*n^7 := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_left_comm, ← Nat.pow_succ']
  obtain ⟨a,b⟩ := twice_bounds n v functional pos one two
  have h := Nat.mul_le_mul_left n (Nat.pow_le_pow_left a 2)
  have h' := Nat.mul_le_mul_left n (Nat.pow_le_pow_left b 2)
  rw [sq] at h h'
  exact ⟨h,h'⟩

theorem crossing_iff {L j n v : Nat} (test : Test L j) (pos : 1 ≤ n) (one : 1 ≤ v)
    (two : v ≤ 2) (functional : Bool) : Wins L n (price n v functional) ↔ H j ≤ n :=
  threshold test (envelope n v functional pos one two).1 (envelope n v functional pos one two).2

#print axioms twice_bounds
#print axioms envelope
#print axioms crossing_iff

#print axioms board
#print axioms no_early
#print axioms stays_after
#print axioms last_level
#print axioms all_later
#print axioms threshold
#print axioms thresholds
#print axioms dip_tests
#print axioms first_peak
#print axioms peak_interval
#print axioms trough
#print axioms doubled
end FirstCrossing
