import Std

namespace Answer168

def tri : Nat → Nat
  | 0 => 0
  | l+1 => l + tri l

def duration (p a : Nat) : Nat → Nat
  | 0 => 1
  | l+1 => p * duration (a*p) a l

theorem twiceTri (l : Nat) : 2 * tri l + l = l*l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [tri]; grind

theorem product (p a l : Nat) : duration p a l = p^l * a^(tri l) := by
  induction l generalizing p with
  | zero => simp [duration, tri]
  | succ l ih =>
    rw [duration, ih, Nat.mul_pow, tri, Nat.pow_add a l (tri l), Nat.pow_succ p l]
    ac_rfl

theorem exponent (x y l : Nat) :
    duration (2^x) (2^y) l = 2^(x*l + y*tri l) := by
  rw [product, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]

theorem coefficients (l : Nat) :
    2 * ((4*l)*l + 3*tri l) + 3*l = 11*(l*l) ∧
    2 * (l*l + 3*tri l) + 3*l = 5*(l*l) ∧
    2 * (l*l + tri l) + l = 3*(l*l) := by
  have := twiceTri l
  rw [Nat.mul_assoc]
  omega

/-- For a one-based round, the active child's slot, the two visibility cuts
    and the phase's own release time. -/
theorem slot (d P T : Nat) (pos : 0 < T) (lo : 1 ≤ d) (hi : d ≤ P*T) :
    ∃ p r : Nat, p < P ∧ 1 ≤ r ∧ r ≤ T ∧ d = p*T + r ∧ d ≤ (p+1)*T ∧
      (∀ q, q < p → (q+1)*T < d) ∧
      (∀ t, (p*T + t < d ↔ t < r) ∧ (p*T + t ≤ d ↔ t ≤ r)) := by
  let p := (d-1)/T
  let r := (d-1)%T+1
  have hp : p < P := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm T P]; omega)
  have hx : (d-1)%T < T := Nat.mod_lt _ pos
  have eq : d = p*T + r := by
    have aux := Nat.mod_add_div (d-1) T
    unfold p r
    rw [Nat.mul_comm _ T]
    omega
  have hr : 1 ≤ r ∧ r ≤ T := by unfold r; omega
  refine ⟨p, r, hp, hr.1, hr.2, eq, ?_, ?_, ?_⟩
  · rw [Nat.add_mul, Nat.one_mul]; omega
  · intro q hq
    have := Nat.mul_le_mul_right T (show q+1 ≤ p by omega)
    omega
  · intro t; omega

theorem oldTransition (P k r : Nat) (many : 4*P ≤ k) (active : k < 2*r) :
    4*(8*P) ≤ 16*r := by omega

theorem newTransition (L P k r : Nat) (many : 16*L*P ≤ k) (active : k < 2*r) :
    16*L*(2*P) ≤ 4*r := by
  rw [Nat.mul_left_comm (16*L) 2 P]
  omega

/-- 's' counts heavy blocks providing disjoint sets of lasting mismatches. -/
theorem persistence (L P k p s : Nat)
    (many : 16*L*P ≤ k) (few : p < P) (blocks : k ≤ 2*(s+p)) :
    (8*L-1)*k ≤ 16*L*s := by
  have hp := Nat.mul_le_mul_left (16*L) (Nat.le_of_lt few)
  have hs := Nat.mul_le_mul_left (8*L) blocks
  rw [Nat.sub_mul, Nat.one_mul]
  grind

/-- Cancellation of H and the active block count gives the critical spread margin. -/
theorem margin (L j : Nat) (lt : j < L) :
    (8*L+2)*(L+j) ≤ (8*L-1)*(L+j+1) := by
  have h : 1 ≤ 8*L := by omega
  have eq := Nat.sub_add_cancel h
  have hx := congrArg (fun x => x*(L+j+1)) eq
  grind

theorem fullMargin (L j H r K : Nat) (lt : j < L)
    (child : (8*L-1)*(4*r)*((L+j+1)*H) ≤ 16*L*K) :
    (4*L+1)*2*r*((L+j)*H) ≤ 4*L*K := by
  have expand := Nat.mul_le_mul_right (4*r*H) (margin L j lt)
  apply Nat.le_of_mul_le_mul_left (c := 4) _ (by decide)
  grind

theorem baseCount (L H k K : Nat) (good : k*(4*L*H) ≤ 4*K) :
    (8*L-1)*k*(2*L*H) ≤ 16*L*K := by
  have up := Nat.mul_le_mul_right (k*(2*L*H)) (Nat.sub_le (8*L) 1)
  have bound := Nat.mul_le_mul_left (4*L) good
  grind

def tests (k a : Nat) : Nat → Nat
  | 0 => 0
  | l+1 => k + tests (a*k) a l

theorem totalTests (k a l : Nat) (ha : 1 ≤ a) :
    (a-1) * tests k a l + k = k * a^l := by
  induction l generalizing k with
  | zero => simp [tests]
  | succ l ih =>
    have inductiveStep := ih (a*k)
    have base := Nat.sub_add_cancel (show 1 ≤ a by omega)
    have eq := congrArg (fun x => x*k) base
    rw [tests, Nat.pow_succ]
    grind

theorem fits (k a l b n : Nat) (hk : 1 ≤ k) (ha : 4 ≤ a) (hb : 1 ≤ b)
    (active : k*a^l*b ≤ n) (depth : 1 ≤ l) :
    2 * tests k a l + 1 ≤ n ∧ tests k a l + 1 < n := by
  have tpos : 0 < tests k a l := by
    cases l with
    | zero => omega
    | succ l => rw [tests]; omega
  have id := totalTests k a l (by omega)
  have lower := Nat.mul_le_mul_right (tests k a l) (show 3 ≤ a-1 by omega)
  have upper := Nat.mul_le_mul_left (k*a^l) hb
  rw [Nat.mul_one] at upper
  omega

#print axioms twiceTri
#print axioms product
#print axioms exponent
#print axioms coefficients
#print axioms slot
#print axioms oldTransition
#print axioms newTransition
#print axioms persistence
#print axioms margin
#print axioms fullMargin
#print axioms baseCount
#print axioms totalTests
#print axioms fits

end Answer168

namespace Answer168

/-- Bound the prefixes for the jumping rule. Each level contributes the
    number of first-block passes, with a zero at unreached levels. The
    two entries at the end encode length minus one and the refusal flag. -/
def possible : Nat → Nat → Nat → Nat → List Nat → Prop
  | k,a,l+1,m,j::rest => j ≤ k ∧ possible (a*k) a l m rest
  | _,_,0,m,[t,b] => t < m ∧ b < 2
  | _,_,_,_,_ => False

def joinSlot (k : Nat) (rest : List (List Nat)) :=
  (List.range k).flatMap (fun j => rest.map (j :: ·))

def codes : Nat → Nat → Nat → Nat → List (List Nat)
  | k,a,l+1,m => joinSlot (k+1) (codes (a*k) a l m)
  | _,_,0,m => joinSlot m [[0],[1]]

theorem slotLength (k : Nat) (rest : List (List Nat)) :
    (joinSlot k rest).length = k*rest.length := by
  have eq (s : List Nat) :
      (s.flatMap (fun j => rest.map (j :: ·))).length = s.length * rest.length := by
    induction s with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  unfold joinSlot
  rw [eq, List.length_range]

theorem covers (k a l m : Nat) (v : List Nat) (ok : possible k a l m v) :
    v ∈ codes k a l m := by
  induction l generalizing k v with
  | zero =>
    match v with
    | [t,b] =>
      rw [possible] at ok
      have hb : b = 0 ∨ b = 1 := by omega
      rw [codes, joinSlot]
      exact List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ok.1,
        List.mem_map.mpr ⟨[b],by rcases hb with rfl|rfl <;> simp,rfl⟩⟩
    | [] | [_] | _::_::_::_ => simp [possible] at ok
  | succ l ih =>
    cases v with
    | nil => simp [possible] at ok
    | cons j rest =>
      rw [possible] at ok
      rw [codes, joinSlot]
      exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨rest,ih _ _ ok.2,rfl⟩⟩

theorem countCodes (k a l m : Nat) (pos : 1 ≤ k) (ha : 1 ≤ a) :
    (codes k a l m).length ≤ duration (2*k) a l * (m*2) := by
  induction l generalizing k with
  | zero => simp [codes, slotLength, duration]
  | succ l ih =>
    rw [codes, slotLength, duration, Nat.mul_assoc, Nat.mul_left_comm a 2 k]
    have rise := Nat.mul_le_mul ha pos
    exact Nat.mul_le_mul (by omega) (ih (a*k) (by omega))

theorem prefixBound (k a l m : Nat) (pos : 1 ≤ k) (ha : 1 ≤ a)
    (seen : List (List Nat)) (distinct : seen.Nodup)
    (ok : ∀ v ∈ seen, possible k a l m v) :
    seen.length ≤ (2*k)^l * a^tri l * (m*2) := by
  rw [← product]
  have h : seen ⊆ codes k a l m := fun v hv => covers _ _ _ _ v (ok v hv)
  exact Nat.le_trans (distinct.length_le_of_subset h) (countCodes k a l m pos ha)

#print axioms slotLength
#print axioms covers
#print axioms countCodes
#print axioms prefixBound
end Answer168
