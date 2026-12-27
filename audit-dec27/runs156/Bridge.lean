import Intervals
import Growth

namespace Intervals156

/-- The data needed from a family. The circuit predicate is indexed, in
    order, by input length, field index, stage, and number of gates. -/
structure Stages where
  M : Nat → Nat
  I : Nat → Nat
  D : Nat → Nat
  circuit : Nat → Nat → Nat → Nat → Prop
  enlarge : ∀ m κ i t t', t ≤ t' → circuit m κ i t → circuit m κ i t'

variable (f : Stages)

def AllAt (m F T : Nat) : Prop :=
  ∃ κ, 3 * f.I m * f.D m ≤ 2^(κ+1) ∧ 2^κ ≤ F ∧
    ∀ i, i ≤ f.I m → f.circuit m κ i T

theorem allAt_mono (m F T F' T' : Nat) (hf : F ≤ F') (ht : T ≤ T') :
    AllAt f m F T → AllAt f m F' T' := by
  rintro ⟨κ,a,b,h⟩
  exact ⟨κ,a,Nat.le_trans b hf,fun i hi => f.enlarge _ _ _ _ _ ht (h i hi)⟩

/-- The input length, padding length, and gate budget vary independently.
    This is the interface of Family.small_circuits after U and c are fixed. -/
def Lift (c : Nat) (slice : Nat → Nat → Nat → Prop) : Prop :=
  ∀ m n t s, c * (m + (f.M m)^2 + f.I m + 1) * (s.log2+1)^2 ≤ n →
    n ≤ s → c * (s.log2+1) * t ≤ s → slice n s t →
    AllAt f m (s^c) (c * (s.log2+1) * t)

def PolynomialStages : Prop :=
  ∃ B P M, ∀ m, M ≤ m → AllAt f m (m^P) (m^B)

def cheapAt (slice : Nat → Nat → Nat → Prop) (k n : Nat) : Prop :=
  slice n (n^(2*k)) (n^k)

theorem transfer {K c a : Nat} {slice : Nat → Nat → Nat → Prop}
    (ha : 1 ≤ a) (size : ∀ m, f.M m ≤ K*(m^a+1) ∧ f.I m ≤ (f.M m)^2)
    (liftStep : Lift f c slice) (hard : ¬PolynomialStages f) :
    OftenHard (cheapAt slice) := by
  refine gaps (X := fun m => m + (f.M m)^2 + f.I m + 1) (b := 2*a+3) (c := c)
    (packet := AllAt f) (by omega) (growth c ha size) ?_ (allAt_mono f) ?_
  · intro m n k _
    exact liftStep m n (n^k) (n^(2*k))
  · exact fun B M h => hard ⟨B,B,M,h⟩

/-- One inexpensive length in each sufficiently large power interval
    suffices. The location of the length need not be computable. -/
theorem hits {K c a : Nat} {slice : Nat → Nat → Nat → Prop}
    (ha : 1 ≤ a) (size : ∀ m, f.M m ≤ K*(m^a+1) ∧ f.I m ≤ (f.M m)^2)
    (liftStep : Lift f c slice) {r d N : Nat} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hit : ∀ u, N ≤ u → ∃ k, 1 ≤ k ∧ k ≤ r ∧ ∃ n, u ≤ n ∧ n ≤ u^d ∧ cheapAt slice k n) :
    PolynomialStages f := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,hu,all⟩ := transfer f ha size liftStep bad r d N hr hd
  obtain ⟨k,hk,kr,n,lo,hi,h⟩ := hit u hu
  exact all k hk kr n lo hi h

def UltimatelyHard (cheap : Nat → Nat → Prop) : Prop :=
  ∀ k, 1 ≤ k → ∃ N, ∀ n, N ≤ n → ¬ cheap k n

theorem common {cheap : Nat → Nat → Prop} (ev : UltimatelyHard cheap) (r : Nat) :
    ∃ N, ∀ k, 1 ≤ k → k ≤ r → ∀ n, N ≤ n → ¬ cheap k n := by
  induction r with
  | zero => exact ⟨0, fun _ a b => by omega⟩
  | succ r ih =>
    obtain ⟨M,early⟩ := ih
    obtain ⟨L,late⟩ := ev (r+1) (by omega)
    refine ⟨max M L, fun k hk kr n hn => ?_⟩
    by_cases e : k = r+1
    · exact e.symm ▸ late n (by omega)
    · exact early k hk (by omega) n (by omega)

theorem simultaneous_eventual {cheap : Nat → Nat → Prop} (ev : UltimatelyHard cheap) :
    OftenHard cheap := by
  intro r _ N _ _
  obtain ⟨M,hard⟩ := common ev r
  exact ⟨max M N, Nat.le_max_right .., fun k hk kr n hn _ => hard k hk kr n (by omega)⟩

/-- Abstract case split of the upstream MATIME proof, with the extra
    quantifiers. Timed and nondet use the exponent as their second input. -/
theorem case_split {L : Type} {ma : Prop} {small : L → Nat → Nat → Prop}
    {timed nondet : L → Nat → Prop} {diagonal auxiliary : Nat → L}
    {K c a : Nat} {slice : Nat → Nat → Nat → Prop}
    (ha : 1 ≤ a) (size : ∀ m, f.M m ≤ K*(m^a+1) ∧ f.I m ≤ (f.M m)^2)
    (liftStep : Lift f c slice) (protocol : PolynomialStages f → ma)
    (diag : UltimatelyHard fun k n => small (diagonal k) n (n^k))
    (whenMA : ma → ∃ C, ∀ k, 1 ≤ k → timed (diagonal k) (C*k))
    (ident : ∀ k n, small (auxiliary k) n (n^k) ↔ cheapAt slice k n)
    (nt : ∃ C, ∀ j, 1 ≤ j → nondet (auxiliary j) (C*(2*j)))
    (mt : ∃ C, ∀ j, 1 ≤ j → timed (auxiliary j) (C*(2*j))) :
    ∃ (family : Nat → L) (C : Nat), (∀ k, 1 ≤ k → timed (family k) (C*k)) ∧
      OftenHard (fun k n => small (family k) n (n^k)) ∧
      (UltimatelyHard (fun k n => small (family k) n (n^k)) ∨
        ∃ D, ∀ k, 1 ≤ k → nondet (family k) (D*k)) := by
  by_cases yes : ma
  · obtain ⟨C,time⟩ := whenMA yes
    exact ⟨diagonal,C,time,simultaneous_eventual diag,.inl diag⟩
  obtain ⟨D,timeN⟩ := nt
  obtain ⟨C,timeM⟩ := mt
  refine ⟨auxiliary,C*2,fun k hk => ?_,?_,.inr ⟨D*2,fun k hk => ?_⟩⟩
  · rw [Nat.mul_assoc]
    exact timeM k hk
  · intro r d N hr hd
    obtain ⟨u,hu,h⟩ := transfer f ha size liftStep (fun p => yes (protocol p)) r d N hr hd
    exact ⟨u,hu,fun k hk kr n lo hi cheap => h k hk kr n lo hi ((ident k n).1 cheap)⟩
  · rw [Nat.mul_assoc]
    exact timeN k hk

#print axioms allAt_mono
#print axioms transfer
#print axioms hits
#print axioms common
#print axioms simultaneous_eventual
#print axioms case_split

end Intervals156
