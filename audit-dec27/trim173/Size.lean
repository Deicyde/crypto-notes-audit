import Iterate

/- The lower size bound is independent of the order and multiplicity of
clauses chosen by Renamed. A single column of matching literals suffices. -/
namespace Trim173
open ProofSystems DepthHierarchy
open DepthHierarchy.Lift

theorem order_count (m : ℕ) : m ≤ Nat.card (OP m).Var := by
  let f : Fin m → (OP m).Var := fun a => OP.Var.precedes a a
  have inj : Function.Injective f := by
    intro i j e
    exact (OP.Var.precedes.inj e).1
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f inj

theorem value_count (q M : ℕ) (A : ThreeCNF) :
    Nat.card A.Var * rows q M ≤ Nat.card (trimmed q M A).Var := by
  let f : A.Var × Fin (rows q M) → (trimmed q M A).Var :=
    fun x => ⟨.value x.1 x.2, by trivial⟩
  have inj : Function.Injective f := by
    intro x y e
    have h := Var.value.inj (congrArg Subtype.val e)
    exact Prod.ext h.1 h.2
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective f inj

theorem repeated_count (q M n : ℕ) (A : ThreeCNF) (start : n ≤ Nat.card A.Var)
    (enough : n ≤ rows q M) (d : ℕ) :
    n^(d+1) ≤ Nat.card (trimmedTimes q M A d).Var := by
  induction d with
  | zero => simpa only [trimmedTimes, Nat.zero_add, pow_one] using start
  | succ d ih =>
    rw [pow_succ, trimmedTimes]
    exact (Nat.mul_le_mul ih enough).trans (value_count _ _ _)

theorem lengths {A : ThreeCNF} {name : A.Var → ℕ} {F : CNF ℕ} (h : A.Renamed name F) :
    F.size = F.length * 3 := by
  have e : ∀ C ∈ F, List.length C = 3 := by
    intro C hc
    obtain ⟨c,rfl⟩ := (h.mem_iff C).mp hc
    simp [ThreeCNF.clause]
  unfold CNF.size
  clear h
  induction F with
  | nil => rfl
  | cons C F ih =>
    have r := ih (fun D hd => e D (List.mem_cons_of_mem _ hd))
    rw [List.map_cons, List.sum_cons, e C List.mem_cons_self, r, List.length_cons]
    omega

theorem last_count (A : ThreeCNF) (q M : ℕ) (pos : 1 ≤ q)
    {name : (trimmed q M A).Var → ℕ} {F : CNF ℕ}
    (h : (trimmed q M A).Renamed name F) : Nat.card A.Var ≤ F.size := by
  classical
  let i : Fin q := ⟨0,pos⟩
  let r : Fin (rows q M) := ⟨0,Nat.succ_pos _⟩
  let pick : A.Var → (trimmed q M A).Clause :=
    fun y => Lift.Clause.sameColor (.toVar y) i r r i true
  let row : A.Var → ProofSystems.Clause ℕ :=
    fun y => ((trimmed q M A).clause (pick y)).map (fun l => (name l.1,l.2))
  have mem (y : A.Var) : row y ∈ F := (h.mem_iff _).mpr ⟨pick y,rfl⟩
  let f : A.Var → ↥F.toFinset := fun y => ⟨row y,List.mem_toFinset.mpr (mem y)⟩
  have inj : Function.Injective f := by
    intro x y e
    have t : row x = row y := congrArg Subtype.val e
    have l := congrArg Prod.fst (List.cons.inj t).1
    have w := congrArg Subtype.val (h.injective l)
    exact Chain.toVar.inj (Var.matched.inj w).1
  have low := Nat.card_le_card_of_injective f inj
  have count : Nat.card (↥F.toFinset) = F.toFinset.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [count] at low
  rw [lengths h]
  have bound := List.toFinset_card_le F
  omega

theorem paper_lower (d k n : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k)
    {name : (paper d k n).Var → ℕ} {F : CNF ℕ}
    (h : (paper d k n).Renamed name F) : n^(d+1) ≤ F.size := by
  let D := k * (8*n)
  let m := D * (8*n)
  let M := 2^14 * D
  have dp : 0 < D := Nat.mul_pos hk (by omega)
  have le : n ≤ m := (show n ≤ 8*n by omega).trans (Nat.le_mul_of_pos_left _ dp)
  have enough : n ≤ rows m M :=
    (le.trans (Nat.le_mul_of_pos_left _ (show 0 < 10 * M by unfold M; positivity))).trans
      (Nat.le_succ _)
  exact (repeated_count m M n (OP m) (le.trans (order_count m)) enough d).trans
    (last_count _ k (2^14*k) hk h)

#print axioms order_count
#print axioms value_count
#print axioms repeated_count
#print axioms lengths
#print axioms last_count
#print axioms paper_lower
end Trim173
