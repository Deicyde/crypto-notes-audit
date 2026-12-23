import Std

/- Standalone arithmetic for Note 196, finding 64. All probabilities
   are compared after clearing denominators. -/
namespace TraceGap

-- A cycle of length r ≥ 2 has room for at least r/3 disjoint directed edges.
theorem disjoint_pairs (lengths : List Nat) (h : ∀ r ∈ lengths, 2 ≤ r) :
    lengths.sum ≤ 3 * (lengths.map (fun r => r / 2)).sum := by
  induction lengths with
  | nil => decide
  | cons r more ih =>
    have hr := h r (by simp)
    have prev := ih (fun u hu => h u (by simp [hu]))
    simp only [List.sum_cons, List.map_cons]
    omega

-- M ≤ n!, D ≥ n!/3 for the number D of derangements.
-- A specified directed pair gets mass ≥ D(n-1)/(2nM) ≥ 1/12 under B.
theorem pair_mass (n M D : Nat) (hn : 2 ≤ n) (count : M ≤ 3*D) :
    2*n*M ≤ 12*(n-1)*D := by
  have a := Nat.mul_le_mul_left (2*n) count
  have b := Nat.mul_le_mul_right D (show 2*n*3 ≤ 12*(n-1) by omega)
  rw [← Nat.mul_assoc] at a
  exact Nat.le_trans a b

-- If at most 1/k of the permutations are omitted, n!/M ≤ 1+1/n for k ≥ n+1.
theorem dense_bound (n total M k : Nat) (size : M ≤ total)
    (tail : k*(total-M) ≤ total) (big : n+1 ≤ k) :
    n*total ≤ (n+1)*M := by
  have h := Nat.le_trans (Nat.mul_le_mul_right (total-M) big) tail
  rw [Nat.add_mul, Nat.mul_sub, Nat.one_mul] at h
  rw [Nat.add_mul, Nat.one_mul]
  omega

-- A set hit with probability ≥ 1-1/n by B and ≤ 1/n under the
-- uniform law witnesses total variation distance at least 1-2/n.
theorem variation (n mass small den : Nat)
    (large : (n-1)*den ≤ n*mass) (tiny : n*small ≤ den) :
    (n-2)*den ≤ n*(mass-small) := by
  rw [Nat.sub_mul, Nat.one_mul] at large
  rw [Nat.sub_mul, Nat.mul_sub]
  omega

def n : Nat := 2^28
def t : Nat := 2^26
def s : Nat := t/2
def j : Nat := t*26/(16*28)
def target : Nat := t+t*26/(40*28)

-- log 2 < 1 reduces the analytic threshold to the second comparison.
theorem parameters :
    3*t ≤ n ∧ 10^6*28^2 < 26*t ∧ s*(s-1) > n ∧
    j = 3894710 ∧ t+j = 71003574 ∧ (t+j)/2 = 35501787 ∧
    target = 68666748 ∧ target ≤ n/3 ∧ t+j+2 ≤ n ∧
    4300*12^4 < n/3 ∧ t < 3*n := by decide +kernel

-- The small example checks use the integer counts in same_traces.log.
theorem six_labels :
    3492 > 648 ∧ 138061 > 3*648 ∧
    3492 ≤ 2*2809 ∧ 138061 > 2*8427 ∧
    197631972 ≤ 2*197262025 ∧ 28988105123 > 2*10652149350 ∧
    197631972 ≤ 270022248 ∧
    28988105123*1775358225 ≤ 247714034017*10652149350 := by decide +kernel

#print axioms disjoint_pairs
#print axioms pair_mass
#print axioms dense_bound
#print axioms variation
#print axioms parameters
#print axioms six_labels
end TraceGap
