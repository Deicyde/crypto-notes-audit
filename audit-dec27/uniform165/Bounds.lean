import Std

namespace Uniform165

def bits (t : Nat) := t.log2 + 1

/-- Source multiplier c, follower exponent h and internal certificate constant D. -/
def expo (c h D : Nat) := (c+1)*h + c + D + 5

def cutoff (c h D : Nat) := (expo c h D + 2) * (D+1)
def physical (B K : Nat) := (B + 1) * (K + 1) + 1
def time (B K : Nat) := 200 + 32 * K * (1 + 4 * B)

def bound (u n t m h : Nat) := (u+2)^h + (u+2)^h * t + (u+n+2*t+m+2)

theorem bits_mono {n t : Nat} (pos : 0 < n) (le : n ≤ t) : bits n ≤ bits t :=
  Nat.succ_le_succ ((Nat.le_log2 (by omega : t ≠ 0)).2
    (Nat.le_trans (Nat.log2_self_le (by omega)) le))

theorem deadline_bits {n t d : Nat} (two : 2 ≤ n) (lo : n ≤ t) (hi : t ≤ n^d) :
    bits t ≤ d * bits n := by
  have pos : d ≠ 0 := by
    intro z
    rw [z,Nat.pow_zero] at hi
    omega
  have lt := Nat.lt_of_le_of_lt hi (Nat.pow_lt_pow_left Nat.lt_log2_self pos)
  rw [← Nat.pow_mul, Nat.mul_comm] at lt
  exact (Nat.log2_lt (by omega : t ≠ 0)).2 lt

/-- All three requirements need only powers of t. Each term of the verifier's
    bound is at most X = T^expo where T = 2^bits(t). -/
theorem coverage {c h D n t m : Nat} (two : 2 ≤ n) (lo : n ≤ t) (len : m ≤ (D+1)*t) :
    let R := 2^(bits t * cutoff c h D)
    n+t+m+4 ≤ R ∧ (t+1)*(t+1) < R ∧
    (bound (2^(c * bits n)) n t m h)^D < R := by
  let T := 2^bits t
  let u := 2^(c * bits n)
  let e := expo c h D
  let X := T^e
  have tT : t < T := Nat.lt_log2_self
  have t4 : 4 ≤ T := Nat.le_trans (by decide : 4 ≤ 2^bits 2)
    (Nat.pow_le_pow_right (by decide) (bits_mono (by decide) (by omega)))
  have ep : 2 ≤ e := by unfold e expo; omega
  have tp : 0 < T := by omega
  have mono : ∀ i ≤ e, T^i ≤ X := fun _ a => Nat.pow_le_pow_right tp a
  have TX : T ≤ X := Nat.le_self_pow (by omega : e ≠ 0) T
  have u0 : u ≤ T^c := by
    unfold T u
    rw [← Nat.pow_mul, Nat.mul_comm (bits t)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (bits_mono (by omega) lo))
  have u1 : u+2 ≤ T^(c+1) := by
    have k := Nat.mul_le_mul_left (T^c) t4
    have z : 0 < T^c := Nat.pow_pos tp
    rw [Nat.pow_succ]
    omega
  have v : (u+2)^h ≤ T^((c+1)*h) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left u1 h
  have V := Nat.le_trans v (mono _ (by unfold e expo; omega))
  have vu : (u+2)^h * t ≤ X := by
    have a := Nat.mul_le_mul v (Nat.le_of_lt tT)
    rw [← Nat.pow_succ] at a
    exact Nat.le_trans a (mono _ (by unfold e expo; omega))
  have U := Nat.le_trans u0 (mono _ (by unfold e expo; omega))
  have M : m ≤ X := by
    have q : D+1 ≤ T^(D+1) := Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < T))
    have p := Nat.mul_le_mul q (Nat.le_of_lt tT)
    rw [← Nat.pow_succ] at p
    exact Nat.le_trans len (Nat.le_trans p (mono _ (by unfold e expo; omega)))
  have b : bound u n t m h ≤ 8 * X := by unfold bound; omega
  have x0 : 0 < X := Nat.pow_pos tp
  have sq : 8 < T^2 := Nat.lt_of_lt_of_le (by decide : 8 < 4^2) (Nat.pow_le_pow_left t4 _)
  have spare : 8 * X < T^(e+2) := by
    rw [Nat.pow_add, Nat.mul_comm 8]
    exact Nat.mul_lt_mul_of_pos_left sq x0
  have high : T^(e+2) ≤ T^(cutoff c h D) :=
    Nat.pow_le_pow_right tp (Nat.le_mul_of_pos_right _ (Nat.succ_pos D))
  have pair : (t+1)*(t+1) ≤ X := by
    have h' := Nat.mul_le_mul tT tT
    rw [← Nat.pow_two T] at h'
    exact Nat.le_trans h' (mono 2 ep)
  dsimp only
  rw [Nat.pow_mul]
  change n+t+m+4 ≤ T^(cutoff c h D) ∧ (t+1)*(t+1) < T^(cutoff c h D) ∧
    (bound u n t m h)^D < T^(cutoff c h D)
  refine ⟨by omega, by omega, ?_⟩
  unfold cutoff
  rw [Nat.pow_mul T (expo c h D + 2)]
  have g : bound u n t m h ≤ T^(e+2) := by omega
  have gt : 1 < T^(e+2) := by omega
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left g D) (Nat.pow_lt_pow_right gt (Nat.lt_succ_self D))

theorem fit {B K s W : Nat} (sp : 0 < s) (space : physical B K * s ≤ W) :
    let r := s * B
    let w := (r+1)*(K+1)
    r ≤ w ∧ w+1 ≤ W ∧ (2^r + 1)^K ≤ 2^w := by
  dsimp only
  have h : (s*B+1)*(K+1) ≤ (s*B+s)*(K+1) := Nat.mul_le_mul_right (K+1) (Nat.add_le_add_left sp (s*B))
  have e : physical B K * s = (s*B + s)*(K+1)+s := by
    unfold physical
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((B+1)*(K+1)), ← Nat.mul_assoc, Nat.mul_add s B,
      Nat.mul_one]
  have q : s*B+1 ≤ (s*B+1)*(K+1) := Nat.le_mul_of_pos_right (s*B+1) (Nat.succ_pos K)
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.pow_mul 2 (s*B+1)]
  have a : 2^(s*B)+1 ≤ 2^(s*B+1) := by
    have := Nat.two_pow_pos (s*B)
    rw [Nat.pow_succ]
    omega
  exact Nat.le_trans (Nat.pow_le_pow_left a K)
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_succ _))

theorem budget {B K s m : Nat} (sp : 0 < s) (short : s ≤ 4*m) :
    20*s + 60 + 32*(K*(m+s*B)) + 5 ≤ time B K * m := by
  have x : m + s*B ≤ (1 + 4*B)*m := by
    have h := Nat.mul_le_mul_right B short
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 4, Nat.mul_comm B m]
    rw [Nat.mul_assoc] at h
    omega
  have h := Nat.mul_le_mul_left (32*K) x
  unfold time
  rw [Nat.add_mul, Nat.mul_assoc (32*K), ← Nat.mul_assoc 32]
  omega

/-- For fitting multipliers it already suffices to test n=2^d and t=n^d. -/
theorem fit_forces {d a : Nat} (fits : (2^d)^d < 2^(a * bits (2^d))) :
    d ≤ a := by
  have eq : bits (2^d) = d+1 := by
    have nz : 2^d ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos d)
    have low := (Nat.le_log2 nz).2 (Nat.le_refl (2^d))
    have high := (Nat.log2_lt nz).2 (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self d))
    unfold bits
    omega
  rw [eq, ← Nat.pow_mul] at fits
  apply Nat.le_of_not_lt
  intro h
  have lt := Nat.mul_le_mul_right d h
  rw [Nat.succ_mul] at lt
  have le : a * (d+1) ≤ d*d := by rw [Nat.mul_add, Nat.mul_one]; omega
  exact Nat.not_lt_of_le (Nat.pow_le_pow_right (by decide) le) fits

#print axioms fit_forces
#print axioms bits_mono
#print axioms deadline_bits
#print axioms coverage
#print axioms fit
#print axioms budget
end Uniform165
