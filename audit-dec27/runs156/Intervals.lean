import Std

/- Isolate the finite implications of Family.small_circuits and the
   quantifier step from HasCircuits to the MA protocol. -/
namespace Intervals156

def OftenHard (cheap : Nat → Nat → Prop) : Prop :=
  ∀ r d N : Nat, 1 ≤ r → 1 ≤ d →
    ∃ u, N ≤ u ∧ ∀ k, 1 ≤ k → k ≤ r → ∀ n, u ≤ n → n ≤ u^d → ¬ cheap k n

theorem window {m n k r b d c X : Nat}
    (hm : 1 ≤ m) (hb : 1 ≤ b) (hk : 1 ≤ k) (kr : k ≤ r)
    (lo : m^b ≤ n) (hi : n ≤ (m^b)^d)
    (fits : c * X * m^2 ≤ m^b)
    (log : ∀ s ≤ m^(b*d*(2*r)), (c+1) * (s.log2 + 1) ≤ m) :
    let s := n^(2*k)
    let t := n^k
    c * X * (s.log2+1)^2 ≤ n ∧ n ≤ s ∧ c * (s.log2+1) * t ≤ s ∧
    s^c ≤ m^(b*d*(2*r)*c) ∧ c * (s.log2+1) * t ≤ m^(b*d*(2*r)) := by
  let s := n^(2*k)
  have mn := Nat.le_trans (Nat.le_self_pow (by omega : b ≠ 0) m) lo
  have hn := Nat.le_trans hm mn
  have top : s ≤ m^(b*d*(2*r)) := by
    rw [Nat.pow_mul, Nat.pow_mul m b]
    exact Nat.le_trans (Nat.pow_le_pow_right hn (Nat.mul_le_mul_left 2 kr))
      (Nat.pow_le_pow_left hi _)
  have h := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ c)) (log s top)
  have scale : s.log2 + 1 ≤ m := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)) (log s top)
  have room : c * (s.log2 + 1) * n^k ≤ s := by
    have eq : s = n^k * n^k := by unfold s; rw [Nat.two_mul, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans h
      (Nat.le_trans mn (Nat.le_self_pow (by omega : k ≠ 0) n)))) (Nat.le_of_eq eq.symm)
  refine ⟨Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 2)) (Nat.le_trans fits lo),
    Nat.le_self_pow (by omega) n, room, ?_, Nat.le_trans room top⟩
  rw [Nat.pow_mul m _ c]
  exact Nat.pow_le_pow_left top c

theorem simultaneous {cheap packet : Nat → Nat → Prop} {b : Nat} (hb : 1 ≤ b)
    (localStep : ∀ r d, 1 ≤ r → 1 ≤ d → ∃ B M, ∀ m, M ≤ m →
      ∀ k, 1 ≤ k → k ≤ r → ∀ n, m^b ≤ n → n ≤ (m^b)^d → cheap k n → packet B m)
    (noProtocol : ∀ B M, ¬ ∀ m, M ≤ m → packet B m) : OftenHard cheap := by
  intro r d N hr hd
  obtain ⟨B,M,transfer⟩ := localStep r d hr hd
  apply Classical.byContradiction
  intro bad
  apply noProtocol B (max N M)
  intro m large
  apply Classical.byContradiction
  intro missing
  exact bad ⟨m^b, Nat.le_trans (by omega : N ≤ m) (Nat.le_self_pow (by omega) m),
    fun k hk kr n lo hi easy => missing (transfer m (by omega) k hk kr n lo hi easy)⟩

/-- The local size and field bounds may be enlarged together.
    packet m F T means all stages have T-gate circuits at one admissible field
    with 2^κ ≤ F for its field index κ. -/
theorem gaps {cheap : Nat → Nat → Prop} {packet : Nat → Nat → Nat → Prop}
    {X : Nat → Nat} {b c : Nat} (hb : 1 ≤ b)
    (growth : ∀ E, ∃ M, ∀ m, M ≤ m → 1 ≤ m ∧ c * X m * m^2 ≤ m^b ∧
      ∀ s ≤ m^E, (c+1) * (s.log2+1) ≤ m)
    (liftStep : ∀ m n k, 1 ≤ k → let s := n^(2*k)
      let t := n^k
      c * X m * (s.log2+1)^2 ≤ n → n ≤ s → c * (s.log2+1) * t ≤ s →
      cheap k n → packet m (s^c) (c * (s.log2+1) * t))
    (mono : ∀ m F T F' T', F ≤ F' → T ≤ T' → packet m F T → packet m F' T')
    (noProtocol : ∀ B M, ¬ ∀ m, M ≤ m → packet m (m^B) (m^B)) :
    OftenHard cheap := by
  refine simultaneous (packet := fun B m => packet m (m^B) (m^B)) hb ?_ noProtocol
  intro r d _ _
  let E := b*d*(2*r)
  obtain ⟨M,large⟩ := growth E
  refine ⟨max (E*c) E, M, ?_⟩
  intro m big k hk kr n lo hi easy
  obtain ⟨hm, fits, log⟩ := large m big
  obtain ⟨h₁,h₂,h₃,field,size⟩ := window hm hb hk kr lo hi fits log
  exact mono _ _ _ _ _ (Nat.le_trans field (Nat.pow_le_pow_right hm (Nat.le_max_left _ _)))
    (Nat.le_trans size (Nat.pow_le_pow_right hm (Nat.le_max_right _ _)))
    (liftStep m n k hk h₁ h₂ h₃ easy)

#print axioms gaps
#print axioms window
#print axioms simultaneous
end Intervals156
