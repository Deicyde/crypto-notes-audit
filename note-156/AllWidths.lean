import QueryCounting

/-!
# One oracle attaining the full cost conversion

Fix a family of disjoint inner and outer addresses, all of width n².
Using t = n²−1 inner queries and one final outer query costs n²(n²+1).
The chosen oracle makes every strictly cheaper charged circuit fail
on at least one designated input at each length n ≥ 128.
-/
namespace PaperCircuit.Maximum
open FiniteUnion FiniteCounts ComputableChoice
variable {n R t s T : Nat}

namespace Batch
variable (B : Batch n R t s T)

/-- A finite test. The list of all candidates is computable, with
no requirement to remove repeated descriptions. -/
def event : Test where
  depth := depth s T
  run p :=
    let a : State s T := read p
    (candidates n T).any fun d => (List.finRange R).all fun r => B.win d.val r a

theorem count (large : 8 ≤ T) (size : n+2 ≤ T) (budget : T < (s+1)*(t+1))
    (room : 6*(3*T^3+n)*(t+1) ≤ R) (fresh : 4*(6*(3*T^3+n)*(t+1)) ≤ 2^t) :
    (hits B.event).length * 2^n ≤ 2^B.event.depth := by
  let pred (d : Small n T) (a : State s T) :=
    (List.finRange R).all (fun r => B.win d.val r a)
  obtain ⟨code,inj,size_code⟩ := encode_small large size
  have total := Exact.union_bound (Exact.vectors (depth s T)) (candidates n T)
    pred code inj size_code (n := n) (fun d _ => B.bound d budget (3*T^3) room fresh)
  rw [Exact.vectors_length,Exact.vectors,List.filter_map,List.length_map] at total
  exact total

theorem target_local (A A' : Oracle)
    (same : ∀ q : List Bool, q.length = s → A q = A' q) :
    target B A = target B A' := by
  funext r
  have row_eq : (fun j => A (B.inner (r,j))) = (fun j => A' (B.inner (r,j))) :=
    funext fun j => same _ (B.inner_width (r,j))
  rw [target,target,row_eq]
  exact same _ (B.outer_width _)

theorem rejects (A : Nat → Bool)
    (no : B.event.run ((List.range B.event.depth).map A) = false)
    (d : Small n T) : d.val.outputs B.rows (byRank A) ≠ target B (byRank A) := by
  intro agrees
  let p := (List.range (depth s T)).map A
  let a : State s T := read p
  have gate : d.val.outputs B.rows (fromBits a) = d.val.outputs B.rows (byRank A) := by
    funext r
    apply Circuit.locality
    intro q hq
    exact from_prefix A q (shortlex_lt _ (Nat.le_trans (Nat.le_trans hq d.property)
      (Nat.le_max_right _ _)))
  have tgt : target B (fromBits a) = target B (byRank A) :=
    B.target_local _ _ (fun q hq => from_prefix A q
      (shortlex_lt _ (by rw [hq]; exact Nat.le_max_left _ _)))
  have correct := gate.trans (agrees.trans tgt.symm)
  have yes : B.event.run p = true :=
    List.any_eq_true.mpr ⟨d,complete n T d,
      List.all_eq_true.mpr (fun r _ => decide_eq_true (congrFun correct r))⟩
  change B.event.run p = false at no
  rw [no] at yes
  contradiction

end Batch

variable (B : Batches)

def tests (n : Nat) : Test :=
  if hn : 128 ≤ n then (B n hn).event else ⟨0, fun _ => false⟩

def chosenOracle : Oracle := byRank (table (cost (tests B)))

theorem avoids_all (n : Nat) (hn : 128 ≤ n) (d : Small n (n^2*(n^2+1)-1)) :
    d.val.outputs (B n hn).rows (chosenOracle B) ≠ target (B n hn) (chosenOracle B) := by
  have bound (k : Nat) (hk : 128 ≤ k) :
      (hits (tests B k)).length * 2^k ≤ 2^(tests B k).depth := by
    obtain ⟨large,size,budget,room,fresh⟩ := parameters k hk
    rw [tests,dite_eq_left hk]
    exact (B k hk).count large size budget room fresh
  have no := avoid_by_count (tests B) bound n hn
  have now : tests B n = (B n hn).event := by rw [tests,dite_eq_left hn]
  rw [now] at no
  exact (B n hn).rejects _ no d

theorem cost_ge (n : Nat) (hn : 128 ≤ n) (d : Circuit (n+2))
    (agrees : d.outputs (B n hn).rows (chosenOracle B) = target (B n hn) (chosenOracle B)) :
    n^2*(n^2+1) ≤ d.cost := by
  apply Nat.le_of_not_gt
  intro cheap
  exact avoids_all B n hn ⟨d,Nat.le_sub_one_of_lt cheap⟩ agrees

#print axioms Batch.count
#print axioms Batch.rejects
#print axioms avoids_all
#print axioms cost_ge
end PaperCircuit.Maximum

/-!
# Admissible widths for one simultaneous oracle

The test at each supported pair (n,s) receives a distinct integer index
m = (n+s)^2 + n. The numerical bounds leave enough room to count candidate
descriptions and drive the failure probability down to 2^(-m), rather than
merely 2^(-n). The same oracle can then handle every tested width at once.
-/

namespace PaperCircuit.Width

def Supported (n s : Nat) : Prop := 128 ≤ n ∧ 2*n+1 ≤ s ∧ 150*s^7 ≤ 2^n

instance (n s : Nat) : Decidable (Supported n s) := by unfold Supported; infer_instance

abbrev Batches := ∀ n s, Supported n s →
  Maximum.Batch n (2^n) (s-1) s (s*(s+1)-1)

theorem square (n : Nat) (hn : 128 ≤ n) : Supported n (n^2) := by
  have room := (Maximum.square_room n hn).1
  refine ⟨hn,by omega,?_⟩
  rw [← Nat.pow_mul]
  exact Maximum.room14 n hn

theorem columns {n s : Nat} (h : Supported n s) : s < 2^n := by
  obtain ⟨_,wide,room⟩ := h
  have p : s ≤ s^7 := by simpa using Nat.pow_le_pow_right (by omega : s > 0) (by decide : 1 ≤ 7)
  omega

def index (n s : Nat) := (n+s)^2 + n

def decode (m : Nat) : Nat × Nat :=
  let a := m.sqrt
  let n := m - a^2
  (n,a-n)

theorem sqrt_index (n s : Nat) : (index n s).sqrt = n+s := by
  have lower := Nat.sqrt_le (index n s)
  have upper := Nat.lt_succ_sqrt (index n s)
  have base : (n+s)*(n+s) ≤ index n s := by rw [index,Nat.pow_two]; omega
  have next : index n s < (n+s+1)*(n+s+1) := by
    rw [index, Nat.pow_two, Nat.succ_mul, Nat.mul_succ]
    omega
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro large
    have bigger := Nat.mul_le_mul large large
    exact Nat.not_le_of_gt next (Nat.le_trans bigger lower)
  · apply Nat.le_of_not_gt
    intro small
    have smaller := Nat.mul_le_mul small small
    omega

theorem decode_index (n s : Nat) : decode (index n s) = (n,s) := by
  unfold decode
  rw [sqrt_index]
  simp [index]

theorem index_injective {n s i j : Nat} (eq : index n s = index i j) : n = i ∧ s = j := by
  have h := congrArg decode eq
  rw [decode_index,decode_index,Prod.mk.injEq] at h
  exact h

theorem index_bounds {n s : Nat} (h : Supported n s) :
    128 ≤ index n s ∧ n ≤ index n s ∧ index n s ≤ s^6 := by
  obtain ⟨base,wide,_⟩ := h
  have sq : n ≤ s^2 := by
    have lo := Nat.pow_le_pow_right (by omega : s > 0) (by decide : 1 ≤ 2)
    rw [Nat.pow_one] at lo
    omega
  have a := Nat.pow_le_pow_left (by omega : n+s ≤ 2*s) 2
  rw [Nat.mul_pow] at a
  have b : 5 ≤ s^4 :=
    Nat.le_trans (by decide : 5 ≤ 2^4) (Nat.pow_le_pow_left (by omega) 4)
  have c := Nat.mul_le_mul_right (s^2) b
  rw [← Nat.pow_add] at c
  change 5*s^2 ≤ s^6 at c
  unfold index
  omega

theorem parameters {n s : Nat} (h : Supported n s) :
    let t := s-1
    let T := s*(s+1)-1
    let k := 6*(3*T^3+index n s)
    8 ≤ T ∧ n+2 ≤ T ∧ T < (s+1)*(t+1) ∧ k*(t+1) ≤ 2^n ∧ 4*(k*(t+1)) ≤ 2^t := by
  have small := (index_bounds h).2.2
  obtain ⟨base,wide,space⟩ := h
  let t := s-1
  let T := s*(s+1)-1
  let k := 6*(3*T^3+index n s)
  have size : t+1 = s := Nat.sub_add_cancel (by omega)
  have sufficient : s-1 ≤ T :=
    Nat.sub_le_sub_right (Nat.le_mul_of_pos_right s (Nat.succ_pos s)) 1
  have strict : T < (s+1)*(t+1) := by
    rw [size,Nat.mul_comm]
    have pos := Nat.le_mul_of_pos_right s (Nat.succ_pos s)
    unfold T
    omega
  have coarse : T ≤ 2*s^2 := by
    apply Nat.le_trans (Nat.sub_le _ _)
    apply Nat.le_trans (Nat.mul_le_mul_left s (by omega : s+1 ≤ 2*s))
    rw [← Nat.mul_assoc, Nat.mul_comm s 2, Nat.mul_assoc, Nat.pow_two]
    exact Nat.le_refl _
  have code := Nat.pow_le_pow_left coarse 3
  rw [Nat.mul_pow, ← Nat.pow_mul] at code
  change T^3 ≤ 8*s^6 at code
  have trials : k ≤ 150*s^6 := by unfold k; omega
  have enough : k*(t+1) ≤ 2^n := by
    rw [size]
    apply Nat.le_trans (Nat.mul_le_mul_right s trials)
    rw [Nat.mul_assoc, ← Nat.pow_succ]
    exact space
  have outer : 4*2^n ≤ 2^t := by
    change 2^2*2^n ≤ 2^t
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right Nat.two_pos (by unfold t; omega)
  exact ⟨by change 8 ≤ T; omega, by change n+2 ≤ T; omega,strict,enough,
    Nat.le_trans (Nat.mul_le_mul_left 4 enough) outer⟩

#print axioms square
#print axioms decode_index
#print axioms parameters
end PaperCircuit.Width

/-!
# Polynomial widths in the supported range

The integer-exponent family s(n) = 3 n^j suffices for comparisons to
every power n^k, k real and greater than 1. Choose j with j < k ≤ 2j.
Eventually s(n) ≤ floor(n^k) ≤ n^(2j) < s(n)(s(n)+1).
The integer growth estimates and the final strict inequality are proved
here using only natural numbers. The real-power comparison is separate.
-/
namespace PaperCircuit.Width

/-- An integer form of the Bernoulli estimate
(1 − 1/(n+1))^d ≥ 1 − d/(n+1). -/
theorem bernoulli (n d : Nat) (bound : d ≤ n+1) :
    (n+1-d)*(n+1)^d ≤ (n+1)*n^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step : (n+1-(d+1))*(n+1) ≤ (n+1-d)*n := by
      have eq : n+1-d = n+1-(d+1)+1 := by omega
      rw [eq,Nat.mul_succ,Nat.succ_mul]
      omega
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc (n+1)]
    calc
      _ = ((n+1-(d+1))*(n+1)) * (n+1)^d := by ac_rfl
      _ ≤ ((n+1-d)*n)*(n+1)^d := Nat.mul_le_mul_right _ step
      _ = ((n+1-d)*(n+1)^d)*n := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (ih (by omega))

theorem growth_step (n d : Nat) (big : 2*d ≤ n+1) : (n+1)^d ≤ 2*n^d := by
  have twice := Nat.mul_le_mul_left 2 (bernoulli n d (by omega))
  have first := Nat.mul_le_mul_right ((n+1)^d) (by omega : n+1 ≤ 2*(n+1-d))
  rw [Nat.mul_assoc] at first
  apply Nat.le_of_mul_le_mul_left (c := n+1) _ (by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm (n+1) 2, Nat.mul_assoc]
  exact Nat.le_trans first twice

theorem base_room (d : Nat) : 19 + (d+10)*d ≤ 2^(d+10) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d+1+10 = d+10+1 by omega, Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
    rw [Nat.add_mul] at ih ⊢
    omega

theorem start (d : Nat) : (150*3^7)*(2^(d+10))^d ≤ 2^(2^(d+10)) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 150*3^7 ≤ 2^19))
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (base_room d)

theorem dominates (d n : Nat) (big : 2^(d+10) ≤ n) :
    (150*3^7)*n^d ≤ 2^n := by
  induction big with
  | refl => exact start d
  | @step n lo ih =>
    have larger : 19 + (d+10)*d ≤ n := Nat.le_trans (base_room d) lo
    rw [Nat.add_mul] at larger
    have step := growth_step n d (by omega)
    apply Nat.le_trans (Nat.mul_le_mul_left (150*3^7) step)
    rw [Nat.pow_succ, Nat.mul_comm 2 (n^d),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right 2 ih

theorem eventual (j : Nat) (hj : 1 ≤ j) : ∃ N, ∀ n, N ≤ n → Supported n (3*n^j) := by
  refine ⟨2^(j*7+10), ?_⟩
  intro n hn
  have lo : 128 ≤ n :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j*7+10)) hn
  have le : n ≤ n^j := by simpa using Nat.pow_le_pow_right (by omega : n > 0) hj
  refine ⟨lo,by omega,?_⟩
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  exact dominates _ _ hn

theorem above (n j : Nat) (hn : 0 < n) : n^(2*j) < (3*n^j)*(3*n^j+1) := by
  have p := Nat.pow_pos (n := j) hn
  rw [Nat.mul_comm 2 j, Nat.pow_mul, Nat.pow_two]
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : n^j < 3*n^j) p)
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms eventual
#print axioms above
end PaperCircuit.Width

/-!
# One computable oracle for all supported input lengths and widths

The finite test for (n,s) is charged to m = (n+s)^2 + n. We use enough
fresh rows to drive the probability bound down to 2^(-m) at each pair.
Thus different widths may use overlapping oracle bits without difficulty.
-/

namespace PaperCircuit.Width
open FiniteUnion FiniteCounts ComputableChoice
variable {n R t s T : Nat}

theorem count_at (B : Maximum.Batch n R t s T) (m : Nat) (long : n ≤ m)
    (large : 8 ≤ T) (size : n+2 ≤ T) (budget : T < (s+1)*(t+1))
    (room : 6*(3*T^3+m)*(t+1) ≤ R) (fresh : 4*(6*(3*T^3+m)*(t+1)) ≤ 2^t) :
    (hits B.event).length * 2^m ≤ 2^B.event.depth := by
  let pred (d : Small n T) (a : Maximum.State s T) :=
    (List.finRange R).all (fun r => B.win d.val r a)
  obtain ⟨code,inj,size_code⟩ := encode_small large size
  have add : 3*T^3+(m-n)+n = 3*T^3+m := by omega
  have each (d : Small n T) :
      2^(3*T^3+m)*((Exact.vectors (depth s T)).filter (pred d)).length ≤
        (Exact.vectors (depth s T)).length := by
    have bound := B.bound d budget (3*T^3+(m-n)) (by rwa [add]) (by rwa [add])
    rw [add] at bound
    exact bound
  have total := Exact.union_bound (Exact.vectors (depth s T)) (candidates n T)
    pred code inj size_code (n := m) (fun d _ => each d)
  rw [Exact.vectors_length,Exact.vectors,List.filter_map,List.length_map] at total
  exact total

variable (B : Batches)

def atPair (m n s : Nat) : Test :=
  if h : Supported n s ∧ m = index n s then (B n s h.1).event else ⟨0,fun _ => false⟩

def tests (m : Nat) : Test := atPair B m (decode m).1 (decode m).2

theorem at_index (n s : Nat) (h : Supported n s) :
    tests B (index n s) = (B n s h).event := by
  rw [tests,decode_index]
  exact dite_eq_left (show Supported n s ∧ index n s = index n s from ⟨h,rfl⟩)

theorem all_counts (m : Nat) :
    (hits (tests B m)).length * 2^m ≤ 2^(tests B m).depth := by
  unfold tests atPair
  split
  · rename_i h
    obtain ⟨large,size,budget,room,fresh⟩ := parameters h.1
    have long := (index_bounds h.1).2.1
    rw [← h.2] at long room fresh
    exact count_at _ m long large size budget room fresh
  · simp [hits,words]

/-- One oracle, chosen before the input length and the width. Its
evaluation uses only the supplied family and finite computations. -/
def chosenOracle : Oracle := byRank (table (cost (tests B)))

theorem no_cheaper (n s : Nat) (h : Supported n s) (d : Small n (s*(s+1)-1)) :
    d.val.outputs (B n s h).rows (chosenOracle B) ≠
      Maximum.target (B n s h) (chosenOracle B) := by
  have no := avoid_by_count (tests B) (fun m _ => all_counts B m)
    (index n s) (index_bounds h).1
  rw [at_index B n s h] at no
  exact (B n s h).rejects _ no d

theorem cost_ge (n s : Nat) (h : Supported n s) (d : Circuit (n+2))
    (agrees : d.outputs (B n s h).rows (chosenOracle B) =
      Maximum.target (B n s h) (chosenOracle B)) : s*(s+1) ≤ d.cost := by
  apply Nat.le_of_not_gt
  intro cheap
  exact no_cheaper B n s h ⟨d,Nat.le_sub_one_of_lt cheap⟩ agrees

#print axioms count_at
#print axioms at_index
#print axioms all_counts
#print axioms no_cheaper
#print axioms cost_ge
end PaperCircuit.Width
