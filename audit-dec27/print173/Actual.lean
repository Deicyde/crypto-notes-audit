import Base
import UniqueVars
import UniqueClauses
import Seal

/- Compare the actual printed lengths, including the exact difference.
Membership guarantees alone would allow repeated rows. -/
namespace Print173
open DepthHierarchy DepthHierarchy.Listing Trim173 ProofSystems Complexity

theorem Unique.both {L : Listing ℕ} (h : Unique L) (q K : ℕ) :
    Unique (lifted q K L) ∧ Unique (step q K L) := by
  have u := unique_vars h.1 h.2 q K
  have c := unique_clauses h.1 h.2 q K
  exact ⟨Unique.renumber ⟨u,c⟩, Unique.renumber ⟨u.filter _,c⟩⟩

theorem intermediate (d k n : ℕ) : Unique (stage d k n) ∧ Unique (build d k n) := by
  induction d with
  | zero =>
    have h := (unique_ordering (shares k n)).renumber
    exact ⟨h,h⟩
  | succ d ih =>
    rw [stage_succ,build_succ]
    exact ⟨(ih.1.both _ _).1,(ih.2.both _ _).2⟩

theorem finished (d k n : ℕ) : Unique (final d k n) ∧ Unique (output d k n) := by
  obtain ⟨h,g⟩ := intermediate d k n
  exact ⟨(h.both k _).1,(g.both k _).2⟩

theorem countNames {X : Type} {l : List ℕ} {g : X → ℕ} (inj : Function.Injective g)
    (mem : ∀ x, x ∈ l ↔ ∃ v, g v = x) (unique : l.Nodup) :
    l.length = Nat.card X := by
  let f : X → ↥l.toFinset := fun v => ⟨g v,List.mem_toFinset.mpr ((mem _).mpr ⟨v,rfl⟩)⟩
  have fi : Function.Injective f := fun _ _ e => inj (congrArg Subtype.val e)
  have fs : Function.Surjective f := by
    rintro ⟨x,h⟩
    obtain ⟨v,e⟩ := (mem _).mp (List.mem_toFinset.mp h)
    exact ⟨v,Subtype.ext e⟩
  have eq := Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩)
  rw [eq,Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup unique]

theorem Unique.counts {L : Listing ℕ} {A : ThreeCNF} (h : Unique L) (num : L.Numbers A) :
    L.1.length = Nat.card A.Var ∧ L.2.length = Nat.card A.Clause ∧
    L.weight = paperSize A + 1 ∧ L.toCNF.size = Nat.card A.Clause * 3 := by
  obtain ⟨name,label,g⟩ := num.lists
  have first := countNames g.name_injective g.vars h.1
  have mem (x : ℕ) : x ∈ L.2.map Prod.fst ↔ ∃ c, label c = x := by
    rw [List.mem_map]
    exact g.exists_clause (fun y => y.1 = x)
  have second := countNames g.label_injective mem h.2
  rw [List.length_map] at second
  exact ⟨first,second,by rw [weight,paperSize,first,second],by rw [g.size,second]⟩

theorem Unique.minimum {L : Listing ℕ} {A : ThreeCNF} (h : Unique L) (num : L.Numbers A)
    (inj : Function.Injective A.clause) :
    L.toCNF.Nodup ∧ ∀ (a : A.Var → ℕ) (F : CNF ℕ), A.Renamed a F → L.toCNF.size ≤ F.size := by
  obtain ⟨_,_,g⟩ := num.lists
  have eq := (h.counts num).2.2.2
  refine ⟨(Count.minimum_iff inj g.renamed).mp eq,fun a F ha => ?_⟩
  rw [eq,lengths ha]
  exact Nat.mul_le_mul_right 3 ((Count.exact_count inj ha).symm.le.trans (List.toFinset_card_le F))

theorem minimum (d k n : ℕ) (hk : 1 ≤ k) :
    ((final d k n).toCNF.Nodup ∧ ∀ a (F : CNF ℕ), (separating d k n).Renamed a F →
      (final d k n).toCNF.size ≤ F.size) ∧
    ((output d k n).toCNF.Nodup ∧ ∀ a (F : CNF ℕ), (paper d k n).Renamed a F →
      (output d k n).toCNF.size ≤ F.size) :=
  ⟨(finished d k n).1.minimum (final_numbers _ _ _) (Gap.full_unique _ _ _ hk),
    (finished d k n).2.minimum (output_numbers _ _ _) (Gap.paper_unique _ _ _ hk)⟩

theorem difference (d k n : ℕ) :
    (final d k n).toCNF.size = (output d k n).toCNF.size + 3 * Sharp.surplus d k n := by
  rw [((finished d k n).1.counts (final_numbers _ _ _)).2.2.2,
    ((finished d k n).2.counts (output_numbers _ _ _)).2.2.2, Sharp.surplus]
  have := (Retract.actual d k n).counts.2
  omega

theorem smaller_iff (d k n : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (output d k n).toCNF.size < (final d k n).toCNF.size ↔ 0 < d := by
  rw [difference]
  cases d with
  | zero => simp [Sharp.surplus,Gap.first]
  | succ d =>
    have := Sharp.positive d k n hk hn
    omega

noncomputable def measure (d k n : ℕ) :=
  paperSize (paper d (max k 1) (max n (max k 2)))

theorem comparison (d k n : ℕ) :
    3 * measure d k n ≤ 2 * (emit d k n).size ∧ (emit d k n).size ≤ 3 * measure d k n := by
  let k' := max k 1
  let n' := max n (max k 2)
  have h := ((finished d k' n').2.counts (output_numbers d k' n')).2.2.2
  have le := Bounds.printed d k' n' (by unfold k'; omega)
  change 3 * paperSize (paper d k' n') ≤ 2 * (output d k' n').toCNF.size ∧
    (output d k' n').toCNF.size ≤ 3 * paperSize (paper d k' n')
  unfold paperSize
  omega

theorem time_in_paper_size :
    ∃ (M : TuringMachine) (c : ℕ), M.ComputesIn
      (fun ((d,k,n) : ℕ × ℕ × ℕ) => emit d k n)
      (fun (d,k,n) => (21 * measure d k n + 6)^c) := by
  obtain ⟨M,c,h⟩ := time_in_size
  refine ⟨M,c,?_⟩
  rintro ⟨d,k,n⟩
  apply (h (d,k,n)).mono
  apply Nat.pow_le_pow_left
  have := (comparison d k n).2
  omega

#print axioms Unique.both
#print axioms intermediate
#print axioms finished
#print axioms countNames
#print axioms Unique.counts
#print axioms Unique.minimum
#print axioms minimum
#print axioms difference
#print axioms smaller_iff
#print axioms comparison
#print axioms time_in_paper_size
end Print173
