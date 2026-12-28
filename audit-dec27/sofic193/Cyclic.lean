import Std

/- The alternative Words.factor construction. D is the number of word
   types per starting factor. All offsets here use natural numbers
   reduced modulo 8D+1 at the point of use. -/
namespace Cyclic193

def n (D : Nat) : Nat := 8*D + 1

def step (d k : Nat) := 4*d + k + 1

def offset (d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => offset d k + step d k

def factor (D d i k : Nat) := (i + offset d k) % n D

theorem valid (D d i k : Nat) : factor D d i k < n D :=
  Nat.mod_lt _ (by unfold n; omega)

theorem start {D i : Nat} (d : Nat) (hi : i < n D) : factor D d i 0 = i := by
  simpa [factor, offset] using Nat.mod_eq_of_lt hi

theorem next (D d i k : Nat) :
    factor D d i (k+1) = (factor D d i k + step d k) % n D := by
  simp only [factor, offset, Nat.mod_add_mod, Nat.add_assoc]

theorem undo {a N : Nat} (p : Nat) (ha : a < N) :
    ((a+p)%N + (N - (p%N)))%N = a := by
  have hp := Nat.mod_lt p (show 0 < N by omega)
  rw [← Nat.add_mod_mod a p N, Nat.mod_add_mod, Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_of_lt hp), Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem onto {a N : Nat} (p : Nat) (ha : a < N) :
    ∃ b < N, (b+p)%N = a := by
  have hp := Nat.mod_lt p (show 0 < N by omega)
  refine ⟨(a + (N-p%N))%N, Nat.mod_lt _ (by omega), ?_⟩
  rw [← Nat.add_mod_mod _ p N, Nat.mod_add_mod, Nat.add_assoc,
    Nat.sub_add_cancel (Nat.le_of_lt hp), Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem cancel {a b N : Nat} (p : Nat) (ha : a < N) (hb : b < N)
    (h : (a+p)%N = (b+p)%N) : a=b := by
  have eq := undo p ha
  rw [h, undo p hb] at eq
  exact eq.symm

/-- Reconstruct the two indices of a word and the syllable number
    from one directed consecutive pair of factors. -/
theorem same {D d d' i i' k k' : Nat} (hd : d < D) (hd' : d' < D)
    (hi : i < n D) (hi' : i' < n D) (hk : k < 4) (hk' : k' < 4)
    (h : factor D d i k = factor D d' i' k')
    (h' : factor D d i (k+1) = factor D d' i' (k'+1)) :
    d = d' ∧ i = i' ∧ k = k' := by
  rw [next, next, h, Nat.add_comm _ (step d k), Nat.add_comm _ (step d' k')] at h'
  have e := cancel (a := step d k) (b := step d' k') (N := n D) _
    (by unfold n step; omega) (by unfold n step; omega) h'
  unfold step at e
  have ed : d = d' := by omega
  have ek : k = k' := by omega
  subst d' k'
  exact ⟨rfl, cancel (offset d k) hi hi' h, rfl⟩

/-- Two forward steps cannot sum to zero modulo the cycle size. -/
theorem opposite {D d d' i i' k k' : Nat} (hd : d < D) (hd' : d' < D)
    (hk : k < 4) (hk' : k' < 4)
    (h : factor D d i k = factor D d' i' (k'+1)) :
    factor D d i (k+1) ≠ factor D d' i' k' := by
  intro h'
  rw [next] at h h'
  rw [← h', Nat.mod_add_mod, Nat.add_assoc] at h
  have e : (step d k + step d' k' + factor D d i k)%n D = (0 + factor D d i k)%n D := by
    rw [Nat.add_comm (step d k + _), ← h, Nat.zero_add, Nat.mod_eq_of_lt (valid D d i k)]
  have eq := cancel (factor D d i k) (N := n D) (a := step d k + step d' k') (b := 0)
    (by unfold n step; omega) (by unfold n; omega) e
  unfold step at eq
  omega

/-- The second hypothesis is the doubled unordered-pair count. -/
theorem optimal {D N : Nat} (positive : 0 < N) (pairs : 2*(4*D*N) ≤ (N-1)*N) : n D ≤ N := by
  rw [← Nat.mul_assoc] at pairs
  have h := Nat.le_of_mul_le_mul_right pairs positive
  unfold n
  omega

theorem exact_count (D : Nat) : 2*(4*D*n D) = (n D - 1)*n D := by
  simp only [n, Nat.add_sub_cancel, ← Nat.mul_assoc, Nat.reduceMul]

/-- An edge of each of the three types has 2^16 pages.
    The group presentation uses the edge images and one involution. -/
theorem generator_count (m : Nat) (hs : m ≤ 3*2^96+1) :
    2*n (2*m)*m < 2^201 := by
  have a : 2*n (2*m) ≤ 2*n (2*(3*2^96+1)) := by unfold n; omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul a hs) (by decide)

#print axioms valid
#print axioms start
#print axioms next
#print axioms undo
#print axioms onto
#print axioms cancel
#print axioms same
#print axioms opposite
#print axioms optimal
#print axioms exact_count
#print axioms generator_count

end Cyclic193
