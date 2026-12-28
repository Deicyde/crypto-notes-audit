import Projection

open WordEquations
namespace Ring192

def concat (E F : WordEquation Bool) : WordEquation Bool := ⟨E.left ++ F.left,E.right ++ F.right⟩

theorem strict_concat (E : WordEquation Bool) (b n : Nat) (h : E.IsStrictlyRegular)
    (bound : ∀ i ∈ E.variables, i < b) : (concat E (gadget b n)).IsStrictlyRegular := by
  have g := strict b n
  have p := names n (atPort (x b) n) (afterPort (y b) n) n
  simp only [WordEquation.IsStrictlyRegular,concat,occurrences_append]
  refine ⟨List.nodup_append.mpr ⟨h.1,g.1,?_⟩,h.2.append g.2⟩
  intro i hi j hj
  have ii := bound i (List.mem_append_left _ hi)
  have jj := p.mem_iff.mp hj
  rcases List.mem_append.mp jj with h1|h2
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h1
    unfold atPort x
    omega
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h2
    unfold afterPort y
    omega

theorem join_length {f g : Nat → Word} (sizes : ∀ i, (f i).length = (g i).length) (k : Nat) :
    (join f k).length = (join g k).length := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [join,List.length_append,ih,sizes]

def meets (B : List (Nat × Nat)) (σ : Nat → Word) :=
  ∀ p ∈ B, (σ p.1).length = (σ p.2).length

theorem balanced {b n : Nat} (pos : 0 < n) {A : Nat → Nat} {σ : Nat → Word}
    (h : meets (links b n A) σ) :
    (substitute σ (gadget b n).left).length = (substitute σ (gadget b n).right).length := by
  have s (i : Nat) : (σ (x b (i%n))).length = (σ (y b (i%n))).length := by
    have first : (x b (i%n),A (i%n)) ∈ links b n A :=
      List.mem_flatMap.mpr ⟨i%n,List.mem_range.mpr (Nat.mod_lt _ pos),by simp⟩
    have last : (A (i%n),y b (i%n)) ∈ links b n A :=
      List.mem_flatMap.mpr ⟨i%n,List.mem_range.mpr (Nat.mod_lt _ pos),by simp⟩
    exact (h _ first).trans (h _ last)
  simp only [gadget,reading]
  apply join_length
  intro i
  simp only [List.length_append,atPort,afterPort,s]
  omega

theorem separate (E : WordEquation Bool) (B : List (Nat × Nat)) {b n : Nat}
    (pos : 0 < n) (A : Nat → Nat) (σ : Nat → Word) :
    (EqualLengthSystem.mk [concat E (gadget b n)] (B ++ links b n A)).IsSolution σ ↔
    (E.IsSolution σ ∧ meets B σ) ∧ (test b n A).IsSolution σ := by
  simp only [EqualLengthSystem.IsSolution,test,List.mem_singleton,forall_eq,
    List.mem_append,or_imp,forall_and,meets,WordEquation.IsSolution,concat,substitute_append]
  constructor
  · rintro ⟨eq,h,extra⟩
    obtain ⟨old,new⟩ := List.append_inj' eq (balanced pos (A:=A) extra)
    exact ⟨⟨old,h⟩,new,extra⟩
  · rintro ⟨⟨old,h⟩,new,extra⟩
    exact ⟨by rw [old,new],h,extra⟩

theorem retain {b : Nat} {E : WordEquation Bool} {B : List (Nat × Nat)}
    (used : ∀ i ∈ E.variables, i < b) (ends : ∀ p ∈ B, p.1 < b ∧ p.2 < b)
    {σ τ : Nat → Word} (same : ∀ i, i < b → σ i = τ i) :
    (E.IsSolution σ ∧ meets B σ) ↔ (E.IsSolution τ ∧ meets B τ) := by
  have l := substitute_congr (E:=E.left) (fun i hi => same i (used i (List.mem_append_left _ hi)))
  have r := substitute_congr (E:=E.right) (fun i hi => same i (used i (List.mem_append_right _ hi)))
  unfold WordEquation.IsSolution meets
  rw [l,r]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [same _ (ends p hp).1,same _ (ends p hp).2]

theorem append_iff (E : WordEquation Bool) (B : List (Nat × Nat)) {b n : Nat} (pos : 0 < n)
    (A : Nat → Nat) (used : ∀ i ∈ E.variables, i < b)
    (ends : ∀ p ∈ B, p.1 < b ∧ p.2 < b) (old : ∀ i, i < n → A i < b)
    (τ : Nat → Word) :
    (∃ σ, (∀ i, i < b → σ i = τ i) ∧
      (EqualLengthSystem.mk [concat E (gadget b n)] (B ++ links b n A)).IsSolution σ) ↔
    (E.IsSolution τ ∧ meets B τ) ∧
      ∀ i, i < n → (τ (A i)).length = (τ (A 0)).length := by
  rw [← projection b n pos A old τ]
  constructor
  · rintro ⟨σ,same,eq⟩
    obtain ⟨past,ok⟩ := (separate E B pos A σ).mp eq
    exact ⟨(retain used ends same).mp past,σ,same,ok⟩
  · rintro ⟨past,σ,same,ok⟩
    exact ⟨σ,same,(separate E B pos A σ).mpr ⟨(retain used ends same).mpr past,ok⟩⟩

#print axioms strict_concat
#print axioms join_length
#print axioms balanced
#print axioms separate
#print axioms retain
#print axioms append_iff
end Ring192
