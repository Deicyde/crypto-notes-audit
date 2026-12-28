import Layout
import Calls

open Complexity.WordRAM RamLinearTime Widen
namespace Uniform165

noncomputable section

/-- A failed bounded subcall and a successful one returning zero produce the same
    decoded integer in Verifier.row. This is not an assumption of test rejection. -/
theorem fallback (p : Program) (w t : Nat) (xs : List Nat) :
    result p w xs t - 1 = 0 ↔ ¬ ∃ v, 0 < v ∧ p.Outputs w xs [] [v] t := by
  unfold result Program.Outputs
  cases (p.run w xs [] t).output with
  | nil => simp
  | cons v vs =>
    cases vs with
    | nil =>
      by_cases h : p.length ≤ (p.run w xs [] t).pc
      · simp [h]
      · simp [h]
    | cons b bs => simp

/-- Specialize the conclusion of InMemory.exists_tester at x,t,m. -/
def Tester (p : Program) (K : Nat) (x : Input) (t m : Nat) (Test : List Nat → Nat → Prop) : Prop :=
  ∀ (u w : Nat) (y rest : List Nat), y.length = m →
    let z := x.length :: u :: t :: (x.entries ++ (y ++ rest))
    (scale z + 2)^K ≤ 2^w →
      p.Outputs w z [] (verdict (Test y u)) (K * (y.length + (scale z).log2 + 1))

/-- The virtual program is unchanged. Its exact time cutoff depends on the clock's
    bit length and m. The theorem uses the library's actual Program.Outputs. -/
theorem tester_instance {p : Program} {K : Nat} {x : Input} {t m B W : Nat}
    {Test : List Nat → Nat → Prop} (hp : Tester p K x t m Test)
    (room : x.length + m + 4 ≤ 2^(bits t*B)) (small : t < 2^(bits t*B))
    (host : physical B K * bits t ≤ W) (y : List Nat) (len : y.length = m) (u : Nat) :
    let r := bits t * B
    let w := (r+1)*(K+1)
    w+1 ≤ W ∧ p.Outputs w (padded x t y u r) [] (verdict (Test (cut r y) (u % 2^r)))
      (K*(m+r)) := by
  let r := bits t * B
  let w := (r+1)*(K+1)
  obtain ⟨_,hw,fit'⟩ := fit (by unfold bits; omega : 0 < bits t) host
  refine ⟨hw, ?_⟩
  have room' : x.length + y.length + 4 ≤ 2^r := by rw [len]; exact room
  have len' := (cut_legal (w := r) len).1
  have sz : (scale (padded x t y u r)+2)^K ≤ 2^w := by
    rw [padded_scale room' small, show 2^r-1+2 = 2^r+1 by omega]
    exact fit'
  have h : p.Outputs w (padded x t y u r) [] (verdict (Test (cut r y) (u % 2^r)))
      (K*((cut r y).length + (scale (padded x t y u r)).log2+1)) :=
    hp (u % 2^r) w (cut r y) (List.replicate (2^r - (x.length + y.length + 4)) 0) len' sz
  rw [len', Nat.add_assoc, padded_log room' small] at h
  exact h

theorem multiplier {A d n t : Nat} (two : 2 ≤ n) (lo : n ≤ t) (hi : t ≤ n^d) :
    A * bits t ≤ (A*d) * bits n := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left A (deadline_bits two lo hi)

variable {m t r L : Nat} {Accepts : Prop} {Test : List Nat → Nat → Prop}
    {Pass : Nat → List Nat → Nat → Prop}

/-- Only legal physical runs have to implement the indicated predicate. -/
def Implements (Pass : Nat → List Nat → Nat → Prop) (Test : List Nat → Nat → Prop)
    (m r L : Nat) : Prop :=
  ∀ W ≥ L, ∀ y, legal W m y → ∀ u < 2^W, Pass W y u ↔ Test (cut r y) (u % 2^r)

theorem same_low (impl : Implements Pass Test m r L)
    {W W' u u' : Nat} {y y' : List Nat}
    (hw : L ≤ W) (hw' : L ≤ W') (hy : legal W m y) (hy' : legal W' m y')
    (hu : u < 2^W) (hu' : u' < 2^W') (hs : cut r y = cut r y') (eq : u % 2^r = u' % 2^r) :
    Pass W y u ↔ Pass W' y' u' := by
  rw [impl _ hw y hy u hu, impl _ hw' y' hy' u' hu', hs, eq]

/-- Complete at all widths with one witness, and sound at any one width.
    Soundness needs only the initial block of pair names. -/
theorem common_witness {boundY : Nat} (size : boundY ≤ 2^r) (pairs : (t+1)*(t+1) ≤ 2^r)
    (wide : r ≤ L) (impl : Implements Pass Test m r L)
    (complete : Accepts → ∃ y : List Nat, y.length = m ∧ (∀ a ∈ y, a < boundY) ∧ ∀ u, Test y u)
    (sound : ∀ y, (∀ u < (t+1)*(t+1), Test y u) → Accepts) :
    (Accepts → ∃ y, legal r m y ∧ ∀ W ≥ L, legal W m y ∧ ∀ u < 2^W, Pass W y u) ∧
    (∀ W ≥ L, ∀ y, legal W m y → (∀ u < 2^W, Pass W y u) → Accepts) := by
  constructor
  · intro yes
    obtain ⟨y,len,small,pass⟩ := complete yes
    have hy : legal r m y := ⟨len,fun i hi => Nat.lt_of_lt_of_le (small i hi) size⟩
    refine ⟨y, hy, ?_⟩
    intro W hw
    obtain ⟨big,same⟩ := lift_legal (Nat.le_trans wide hw) hy
    refine ⟨big,fun u hu => (impl W hw y big u hu).2 ?_⟩
    rw [same]
    exact pass _
  · intro W hw y hy pass
    apply sound (cut r y)
    intro u hu
    have small := Nat.lt_of_lt_of_le hu pairs
    have ok := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans wide hw))
    have h := (impl W hw y hy u ok).1 (pass u ok)
    rwa [Nat.mod_eq_of_lt small] at h

#print axioms fallback
#print axioms tester_instance
#print axioms multiplier
#print axioms same_low
#print axioms common_witness
end
end Uniform165
