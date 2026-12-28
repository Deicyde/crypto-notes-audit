import TractableCSP.LichterPago.Tseitin
import BinaryRings
import Condition
import Language
import Rows

/-! End-to-end necessity on the original binary algorithm. The two factors
of two in the starting row level serve different purposes. Each pair reads
two old names and fixing a target requires a joint table. -/
noncomputable section
namespace TractableCSP.Pair141
open Finset LichterPago BinaryLimit

theorem deceptive (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ (n : ℕ) (I : Instance (lang p) (Fin n × Fin n)),
      ¬ HasSolution I ∧ Audit141.Survives (atUnits p) k I := by
  obtain ⟨n,X,no,L,den,num,solves⟩ := exists_deceptive_system p (2 * (2 * k))
  let M : LocalDistributions (2 * k) (Fin n × Fin n) (ZMod p × ZMod p) := lift L
  have legal : M.support ⊆ partialSolutions (2 * k) (encode X) := by
    apply M.support_subset
    intro U small i
    exact valid X (L.row (footprint U) i) U (footprint U) (cover U)
      (solves _ ((size U).trans (Nat.mul_le_mul_left 2 small)) i)
  refine ⟨n,encode X,fun h => no (decode X h), (Audit141.fixed _ _ _).mpr ?_⟩
  refine ⟨{y ∈ M.support | #(vars y) ≤ k},fun y hy => ⟨hy.2,(legal hy.1).2⟩,?_,?_⟩
  · have alive : Nonempty L.Row :=
      Fintype.card_pos_iff.mp (Nat.pos_of_dvd_of_pos den (pow_pos (Fact.out : p.Prime).pos n))
    exact ⟨fun _ => none, ⟨by simp [vars],Classical.arbitrary L.Row,by simp [Contains]⟩,by simp [vars]⟩
  · intro z hz R _ unit
    obtain ⟨y,hy,eq⟩ := count_lift L z hz.1
    apply Audit141.condition_any M hz.2
    change IsUnit (((lift L).count z : ℤ) : R)
    rw [eq]
    refine isUnit_of_dvd_unit (map_dvd (Int.castRingHom R) (num y hy)) ?_
    change IsUnit (p : R) at unit
    simpa using unit.pow n

theorem binary_witnesses (d k : ℕ) : BinaryWitnesses d k := by
  intro p prime bound
  let _ : Fact p.Prime := ⟨prime⟩
  obtain ⟨n,I,no,pass⟩ := deceptive p k
  exact ⟨ZMod p × ZMod p,inferInstance,inferInstance,lang p,within bound,
    Fin n × Fin n,inferInstance,inferInstance,I,no,pass⟩

theorem exact_rings {d k : ℕ} (four : 4 ≤ d) (level : levelBound d 2 ≤ k) (S : Audit141.Rings) :
    Audit141.Works S d 2 k ↔ SquareCoverage S d :=
  rings_criterion four level (binary_witnesses d k) S

def CorrectSelection (d k : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ (D : Type) [Fintype D] [Nonempty D] (Γ : ConstraintLanguage D), TractableWithin d 2 Γ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (I : Instance Γ V), Selected P k I ↔ HasSolution I

theorem primes_required {d k : ℕ} {P : ℕ → Prop} (ok : CorrectSelection d k P)
    (p : ℕ) (prime : p.Prime) (bound : p ^ 2 ≤ d) : P p := by
  by_contra missed
  obtain ⟨D,_,_,Γ,within,V,_,_,I,no,pass⟩ := binary_witnesses d k p prime bound
  obtain ⟨Z,sub,ne,fix⟩ := (Audit141.fixed _ k I).mp pass
  refine no ((ok D Γ within V I).mp (selected_iff.mpr ⟨Z,sub,ne,?_⟩))
  intro z hz q hq useq
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have diff : p ≠ q := fun he => missed (he.symm ▸ useq)
  exact fix z hz (ZMod q) ((ZMod.isUnit_iff_coprime p q).mpr ((Nat.coprime_primes prime hq).mpr diff))

theorem exact_primes {d k : ℕ} (four : 4 ≤ d) (level : levelBound d 2 ≤ k) (P : ℕ → Prop) :
    CorrectSelection d k P ↔ ∀ p : ℕ, p.Prime → p ^ 2 ≤ d → P p :=
  ⟨primes_required,fun cover => selected_binary d four P cover k level⟩

theorem exact_cutoff {d k : ℕ} (four : 4 ≤ d) (level : levelBound d 2 ≤ k) (b : ℕ) :
    (∀ (D : Type) [Fintype D] [Nonempty D] (Γ : ConstraintLanguage D), TractableWithin d 2 Γ →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (I : Instance Γ V), Accepts k b I ↔ HasSolution I) ↔
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ d → p ≤ b :=
  exact_primes four level (fun p => p ≤ b)

#print axioms deceptive
#print axioms binary_witnesses
#print axioms exact_rings
#print axioms primes_required
#print axioms exact_primes
#print axioms exact_cutoff
end TractableCSP.Pair141
end
