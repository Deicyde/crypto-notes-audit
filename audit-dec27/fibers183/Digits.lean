import Std

/-! Integer majorants for the multiplicities of a pair of base-q digits.
A dummy letter of capacity zero makes the trapezoid sum telescope. -/
namespace Fibers183.Digits
set_option maxHeartbeats 1000000

def root (T i : Nat) := Nat.sqrt (i * T^2)
def weight (T i : Nat) := root T i + 1

theorem covers (T i : Nat) : i*T^2 ≤ weight T i ^ 2 := by
  rw [Nat.pow_two (weight _ _)]
  exact Nat.le_of_lt (Nat.lt_succ_sqrt _)

theorem floor_info (T i : Nat) :
    ∃ e, i*T^2 = root T i * root T i + e ∧ e ≤ 2*root T i := by
  obtain ⟨e,eq⟩ := Nat.exists_eq_add_of_le (Nat.sqrt_le (i*T^2))
  refine ⟨e,eq,?_⟩
  have up := Nat.lt_succ_sqrt (i*T^2)
  unfold root
  simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at up
  omega

theorem increasing (T i : Nat) : root T i ≤ root T (i+1) := by
  apply Nat.le_of_not_lt; intro h
  have gt := Nat.mul_self_le_mul_self h
  have upper := Nat.sqrt_le (i*T^2)
  have lower := Nat.lt_succ_sqrt ((i+1)*T^2)
  have mono : i*T^2 ≤ (i+1)*T^2 := Nat.mul_le_mul_right (T^2) (Nat.le_succ i)
  unfold root at gt
  omega

theorem trap {a b E F A B : Nat} (ab : b ≤ a) (ea : E ≤ 2*a)
    (ha : A = a*a+E) (hb : B = b*b+F) :
    3*A*(a+b) + 4*B*b ≤ 4*A*a + 3*B*(a+b) + 6*A := by
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le ab
  have id : 4*A*a + 3*B*(a+b) + 3*b*E =
      3*A*(a+b) + 4*B*b + d^3 + a*E + (2*b+3*d)*F := by
    rw [ha,hb,eq]
    grind
  have mul := Nat.mul_le_mul ab ea
  have bound : 3*b*E ≤ 6*A := by
    calc
      _ = 3*(b*E) := Nat.mul_assoc ..
      _ ≤ 3*(a*(2*a)) := Nat.mul_le_mul_left _ mul
      _ = 6*(a*a) := by grind
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  omega

theorem step (T i : Nat) (big : 0 < T) :
    3*(weight T i + weight T (i+1)) + 4*i*root T i ≤
      4*(i+1)*root T (i+1) + 6*(i+1) + 6 := by
  obtain ⟨E,ha,ea⟩ := floor_info T (i+1)
  obtain ⟨F,hb,_⟩ := floor_info T i
  have raw := trap (increasing T i) ea ha hb
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2) big)
  unfold weight
  have eq : 3*((i+1)*T^2)*(root T (i+1)+root T i) + 4*(i*T^2)*root T i + 6*T^2 =
    T^2*(3*(root T i+1+(root T (i+1)+1)) + 4*i*root T i) +
    3*(i*T^2)*(root T (i+1)+root T i) := by grind
  have eq' : 4*((i+1)*T^2)*root T (i+1) + 6*((i+1)*T^2) + 6*T^2 =
    T^2*(4*(i+1)*root T (i+1)+6*(i+1)+6) := by grind
  omega

def alphabet : Nat → List (Nat × Bool)
  | 0 => []
  | i+1 => (i,false) :: (i+1,true) :: alphabet i

def S (T q : Nat) := ((alphabet q).map fun p => weight T p.1).sum

theorem telescopes (T q : Nat) (big : 0 < T) :
    3*S T q ≤ 4*q*root T q + 12*q^2 := by
  induction q with
  | zero => simp [S,alphabet]
  | succ q ih =>
    have s : S T (q+1) = weight T q + (weight T (q+1) + S T q) := rfl
    rw [s]
    have bin : (q+1)^2 = q^2+2*q+1 := by grind
    have next := step T q big
    omega

theorem multiset_bound (T q : Nat) (big : 0 < T) (large : 10000*q ≤ T) :
    (200 * S T q)^2 ≤ 267^2 * T^2 * q^3 := by
  cases q with
  | zero => simp [S,alphabet]
  | succ q =>
    let n := q+1
    have tel := telescopes T n big
    have enough : T ≤ root T n := by
      apply Nat.le_of_not_lt; intro h
      have le := Nat.mul_self_le_mul_self h
      have lo := Nat.lt_succ_sqrt (n*T^2)
      have hi : T*T ≤ n*T^2 := by
        rw [← Nat.pow_two]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos q)
      unfold root at le
      omega
    have charge : 10000*n^2 ≤ n*root T n := by
      have p := Nat.mul_le_mul_left n (Nat.le_trans large enough)
      rw [show 10000*n^2 = n*(10000*n) by grind]
      exact p
    have bound : 200*S T n ≤ 267*(n*root T n) := by
      rw [Nat.mul_assoc 4] at tel
      omega
    have sq : root T n ^ 2 ≤ n*T^2 := by rw [Nat.pow_two]; exact Nat.sqrt_le _
    calc
      _ ≤ (267*(n*root T n))^2 := Nat.pow_le_pow_left bound 2
      _ = (267^2*n^2) * (root T n ^ 2) := by grind
      _ ≤ (267^2*n^2) * (n*T^2) := Nat.mul_le_mul_left _ sq
      _ = 267^2*T^2*n^3 := by grind

#print axioms covers
#print axioms trap
#print axioms step
#print axioms telescopes
#print axioms multiset_bound
end Fibers183.Digits
