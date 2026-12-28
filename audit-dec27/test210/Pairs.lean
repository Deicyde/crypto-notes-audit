import Calibration

/-! Scalar and summation steps for the signed-pair expansion. The random
cube moment identities in 'window' are explicit hypotheses. -/
namespace Test210
variable {I : Type}

def pairs (m : Nat) := m * (m-1) / 2
def triples (m : Nat) := m * (m-1) * (m-2) / 6

/-- m erroneous occurrences, k cancelling pairs and z the rejection bit. -/
def localCounts (m k z : Nat) : Prop :=
  m ≤ 16 ∧ k ≤ pairs m ∧ z ≤ 1 ∧ (m = 0 → z = 0) ∧
    (m = 1 → z = 1) ∧ (m = 2 → z+k = 1)

theorem tail : ∀ m : Fin 17, 3 ≤ m.val →
    m.val ≤ pairs m.val ∧ 1 + 2 * pairs m.val ≤ m.val + 4 * triples m.val := by
  decide

theorem point (m k z : Nat) (h : localCounts m k z) :
    m ≤ z + pairs m + k ∧ z + pairs m + k ≤ m + 4 * triples m := by
  obtain ⟨le,cap,bit,a,b,c⟩ := h
  by_cases small : m ≤ 2
  · have p : m=0 ∨ m=1 ∨ m=2 := by omega
    rcases p with rfl|rfl|rfl <;> simp [pairs,triples] at * <;> omega
  have t : m ≤ pairs m ∧ 1 + 2 * pairs m ≤ m + 4 * triples m :=
    tail ⟨m,by omega⟩ (show 3 ≤ m by omega)
  omega

/-- On an odd-prime field the two nonzero amplitude classes a and -a
are disjoint, so their combined count is bounded by the support size. -/
theorem odd_amplitudes (X : List I) (m : I → Nat) (neg : I → I)
    (cap : ∀ a, m a + m (neg a) ≤ mass X m) :
    64 * mass X (fun a => m a * m a) + 56 * mass X (fun a => m a * m (neg a)) ≤
      64 * (mass X m)^2 := by
  have h := mono X fun a => Nat.mul_le_mul_left (m a) (cap a)
  have flip : ∀ a, m a * mass X m = mass X m * m a := fun a => Nat.mul_comm _ _
  simp only [Nat.mul_add,plus,flip,scale] at h
  rw [Nat.pow_two]
  omega

theorem window (Y : List I) (m k z : I → Nat) (N b A B : Nat)
    (h : ∀ i, localCounts (m i) (k i) (z i))
    (s₁ : mass Y m = 16 * b * N^4)
    (s₂ : mass Y (fun i => pairs (m i)) = 120 * b^2 * N^3)
    (s₃ : mass Y (fun i => triples (m i)) = 560 * b^3 * N^2)
    (cancel : mass Y k = (64*A+56*B)*N^3) :
    16*b*N^4 ≤ mass Y z + (120*b^2 + 64*A + 56*B)*N^3 ∧
      mass Y z + (120*b^2 + 64*A + 56*B)*N^3 ≤ 16*b*N^4 + 2240*b^3*N^2 := by
  have lo := mono Y fun i => (point _ _ _ (h i)).1
  have hi := mono Y fun i => (point _ _ _ (h i)).2
  simp only [plus,scale,s₁,s₂,s₃,cancel] at lo hi
  rw [Nat.add_assoc (120*b^2),Nat.add_mul (120*b^2),← Nat.add_assoc]
  have e : 2240*b^3*N^2 = 4*(560*b^3*N^2) := by grind
  omega

theorem odd_bound (N b A B R : Nat)
    (lower : 16*b*N^4 ≤ R + (120*b^2 + 64*A + 56*B)*N^3)
    (amp : 64*A+56*B ≤ 64*b^2) : 16*b*N^4 ≤ R + 184*b^2*N^3 := by
  apply Nat.le_trans lower
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (by omega))

#print axioms tail
#print axioms point
#print axioms odd_amplitudes
#print axioms window
#print axioms odd_bound
end Test210
