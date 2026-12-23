import SizeDepth.LowerBound.Instance

/-!
# Width-three clauses for a local piece of the QBF reduction

A clause with L literals receives L+1 fresh bits. Two unit clauses force
the first bit to be true and the last to be false. Between consecutive bits,
a change from true to false is permitted only at a satisfied literal. This
works also for an empty clause, whose two unit clauses contradict each other.

All indices in the right summand are local to this piece. The conversion is
polynomial time in the encoded piece, including binary variable names.
-/

noncomputable section
namespace SizeDepth.Strict
open Complexity ProofSystems

/-- One new bit per literal and one more per clause. -/
def count (F : CNF (Binary ℕ)) : ℕ := F.flatten.length + F.length

private def link (j : ℕ) (l : Literal (Binary ℕ)) : Clause (Binary ℕ ⊕ ℕ) :=
  [(.inr j,false),(.inl l.1,l.2),(.inr (j+1),true)]

private def chain (o : ℕ) (C : Clause (Binary ℕ)) : CNF (Binary ℕ ⊕ ℕ) :=
  [(.inr o,true)] :: [(.inr (o+C.length),false)] ::
    (List.range C.length).map fun i => link (o+i) (C.getD i (Binary.mk 0,false))

/-- Prefix lengths give disjoint consecutive blocks without a variable-length
counter carried across different pieces of the matrix. -/
private def pack (o : ℕ) (F : CNF (Binary ℕ)) : CNF (Binary ℕ ⊕ ℕ) :=
  (List.range F.length).flatMap fun j =>
    chain (o + j + (F.take j).flatten.length) (F.getD j [])

def piece (F : CNF (Binary ℕ)) : CNF (Binary ℕ ⊕ ℕ) := pack 0 F

theorem count_time : PolyTime count := by polytime

theorem piece_time : PolyTime piece := by polytime

private theorem pack_cons (o : ℕ) (C : Clause (Binary ℕ)) (F : CNF (Binary ℕ)) :
    pack o (C :: F) = chain o C ++ pack (o + C.length + 1) F := by
  unfold pack
  rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  simp only [List.take_zero,List.flatten_nil,List.length_nil,Nat.add_zero,List.getD_cons_zero]
  apply congrArg (chain o C ++ ·)
  apply congrArg (fun f : ℕ → CNF (Binary ℕ ⊕ ℕ) => (List.range F.length).flatMap f)
  funext i
  simp only [Function.comp_apply,List.getD_cons_succ,List.take_succ_cons,
    List.flatten_cons,List.length_append]
  congr 1
  omega

theorem piece_width (F : CNF (Binary ℕ)) : ∀ C ∈ piece F, C.length ≤ 3 := by
  intro C h
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with rfl | h
  · simp
  rcases List.mem_cons.mp h with rfl | h
  · simp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  simp [link]

private theorem chain_closed (o : ℕ) (C : Clause (Binary ℕ)) :
    ∀ D ∈ chain o C, ∀ l ∈ D, match l.1 with
      | .inl u => ∃ b, (u,b) ∈ C
      | .inr i => o ≤ i ∧ i ≤ o+C.length := by
  intro D hD l hl
  rcases List.mem_cons.mp hD with rfl | hD
  · obtain rfl := List.mem_singleton.mp hl
    exact ⟨le_rfl,Nat.le_add_right _ _⟩
  rcases List.mem_cons.mp hD with rfl | hD
  · obtain rfl := List.mem_singleton.mp hl
    exact ⟨Nat.le_add_right _ _,le_rfl⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hD
  have hi' := List.mem_range.mp hi
  rw [List.getD_eq_getElem C _ hi'] at hl
  simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left hi'.le _⟩
  · exact ⟨C[i].2,by simpa using List.getElem_mem hi'⟩
  · exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _),by omega⟩

private theorem pack_closed (o : ℕ) (F : CNF (Binary ℕ)) :
    ∀ D ∈ pack o F, ∀ l ∈ D, match l.1 with
      | .inl u => ∃ C ∈ F, ∃ b, (u,b) ∈ C
      | .inr i => o ≤ i ∧ i < o + count F := by
  induction F generalizing o with
  | nil => simp [pack]
  | cons C F ih =>
    rw [pack_cons,List.forall_mem_append]
    have len : count (C :: F) = C.length + 1 + count F := by
      simp only [count,List.flatten_cons,List.length_append,List.length_cons]
      omega
    constructor
    · intro D hD l hl
      have h := chain_closed o C D hD l hl
      cases e : l.1 with
      | inl u => rw [e] at h; exact ⟨C,List.mem_cons_self,h⟩
      | inr i =>
        rw [e] at h
        dsimp only at h ⊢
        omega
    · intro D hD l hl
      have h := ih (o+C.length+1) D hD l hl
      cases e : l.1 with
      | inl u =>
        rw [e] at h
        obtain ⟨A,hA,ok⟩ := h
        exact ⟨A,List.mem_cons_of_mem _ hA,ok⟩
      | inr i =>
        rw [e] at h
        dsimp only at h ⊢
        omega

theorem piece_closed (F : CNF (Binary ℕ)) :
    ∀ C ∈ piece F, ∀ l ∈ C, match l.1 with
      | .inl u => ∃ D ∈ F, ∃ b, (u,b) ∈ D
      | .inr i => i < count F := by
  intro C hC l hl
  have h := pack_closed 0 F C hC l hl
  cases e : l.1 with
  | inl u => rw [e] at h; exact h
  | inr i => rw [e] at h; simpa using h

private theorem chain_holds (o : ℕ) (C : Clause (Binary ℕ)) (a : Binary ℕ → Bool) (b : ℕ → Bool) :
    (chain o C).Holds (Sum.elim a b) ↔
      b o = true ∧ b (o+C.length) = false ∧ ∀ i (hi : i < C.length),
        b (o+i) = false ∨ a C[i].1 = C[i].2 ∨ b (o+i+1) = true := by
  have single (i : ℕ) (v : Bool) :
      Clause.Holds [(.inr i,v)] (Sum.elim a b) ↔ b i = v := by simp [Clause.Holds]
  have step (i : ℕ) (l : Literal (Binary ℕ)) :
      (link i l).Holds (Sum.elim a b) ↔ b i = false ∨ a l.1 = l.2 ∨ b (i+1) = true := by
    simp [Clause.Holds,link,or_and_right,exists_or]
  simp only [chain,CNF.Holds,List.forall_mem_cons,List.forall_mem_map,List.mem_range,single,step]
  exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
    by rw [List.getD_eq_getElem C _ hi]

private theorem sound (o : ℕ) (F : CNF (Binary ℕ)) (a : Binary ℕ → Bool) (b : ℕ → Bool)
    (sat : (pack o F).Holds (Sum.elim a b)) : F.Holds a := by
  induction F generalizing o with
  | nil => simp [CNF.Holds]
  | cons C F ih =>
    rw [pack_cons,CNF.Holds,List.forall_mem_append] at sat
    obtain ⟨start,stop,steps⟩ := (chain_holds o C a b).mp sat.1
    refine List.forall_mem_cons.mpr ⟨?_,ih _ sat.2⟩
    by_contra none
    have propagate (i : ℕ) (hi : i ≤ C.length) : b (o+i) = true := by
      induction i with
      | zero => exact start
      | succ i ih =>
        have hi' : i < C.length := hi
        rcases steps i hi' with off | lit | next
        · exact (Bool.false_ne_true (off.symm.trans (ih hi'.le))).elim
        · exact (none ⟨C[i], List.getElem_mem hi',lit⟩).elim
        · exact next
    exact Bool.false_ne_true (stop.symm.trans (propagate _ le_rfl))

/-- Extend an existing assignment without changing any earlier chain.
Choose a satisfied literal and turn the current chain off exactly there. -/
private theorem complete (o : ℕ) (F : CNF (Binary ℕ)) (a : Binary ℕ → Bool) (old : ℕ → Bool)
    (sat : F.Holds a) :
    ∃ b : ℕ → Bool, (∀ i < o, b i = old i) ∧ (pack o F).Holds (Sum.elim a b) := by
  induction F generalizing o old with
  | nil => exact ⟨old,fun _ _ => rfl,by simp [pack,CNF.Holds]⟩
  | cons C F ih =>
    obtain ⟨⟨l,hl,ok⟩,tail⟩ := List.forall_mem_cons.mp sat
    obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.mp hl
    let next (i : ℕ) := if i < o then old i else decide (i ≤ o+p)
    obtain ⟨b,same,rest⟩ := ih (o+C.length+1) next tail
    have assigned (i : ℕ) (hi : i ≤ C.length) : b (o+i) = decide (i ≤ p) := by
      rw [same _ (by omega)]
      simp [next]
    refine ⟨b,fun i hi => (same i (by omega)).trans (if_pos hi),?_⟩
    rw [pack_cons,CNF.Holds,List.forall_mem_append]
    refine ⟨(chain_holds o C a b).mpr ⟨?_,?_,fun i hi => ?_⟩,rest⟩
    · simpa using assigned 0 (by omega)
    · rw [assigned _ le_rfl]
      simp [Nat.not_le.mpr hp]
    · rcases lt_trichotomy i p with lt | rfl | gt
      · right; right
        rw [show o+i+1 = o+(i+1) by omega,assigned _ hi]
        exact decide_eq_true lt
      · exact Or.inr (Or.inl ok)
      · left
        rw [assigned _ hi.le]
        exact decide_eq_false (Nat.not_le.mpr gt)

theorem piece_holds (F : CNF (Binary ℕ)) (a : Binary ℕ → Bool) :
    F.Holds a ↔ ∃ b : ℕ → Bool, (piece F).Holds (Sum.elim a b) := by
  constructor
  · intro sat
    obtain ⟨b,_,h⟩ := complete 0 F a (fun _ => false) sat
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact sound 0 F a b h

#print axioms count_time
#print axioms piece_time
#print axioms piece_width
#print axioms piece_closed
#print axioms piece_holds
end SizeDepth.Strict
