import Append

namespace Ring192

def part (b : Nat) (A : Nat → Nat) (i z : Nat) : Prop :=
  z = x b i ∨ z = A i ∨ z = y b i

def closed (B : List (Nat × Nat)) (P : Nat → Prop) :=
  ∀ e ∈ B, P e.1 ↔ P e.2

theorem separate_parts {b n : Nat} {A : Nat → Nat}
    (old : ∀ i, i < n → A i < b)
    (diff : ∀ i, i < n → ∀ j, j < n → A i = A j → i = j)
    {i j z : Nat} (hi : i < n) (hj : j < n)
    (p : part b A i z) (q : part b A j z) : i = j := by
  have li := old i hi
  have lj := old j hj
  have h := diff i hi j hj
  unfold part x y at p q
  omega

theorem edge {b n : Nat} {A : Nat → Nat} {p : Nat × Nat}
    (h : p ∈ links b n A) : ∃ i, i < n ∧ part b A i p.1 ∧ part b A i p.2 := by
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp h
  refine ⟨i,List.mem_range.mp hi,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> simp [part]

theorem triple {b n : Nat} {A : Nat → Nat}
    (old : ∀ i, i < n → A i < b)
    (diff : ∀ i, i < n → ∀ j, j < n → A i = A j → i = j)
    {i : Nat} (hi : i < n) :
    x b i ≠ A i ∧ A i ≠ y b i ∧ x b i ≠ y b i ∧
    (x b i,A i) ∈ links b n A ∧ (A i,y b i) ∈ links b n A ∧
    closed (links b n A) (part b A i) := by
  have lt := old i hi
  refine ⟨by unfold x; omega,by unfold y; omega,by unfold x y; omega,
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩,
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩,?_⟩
  intro p hp
  obtain ⟨j,hj,l,r⟩ := edge hp
  exact ⟨fun t => (separate_parts old diff hi hj t l).symm ▸ r,
    fun t => (separate_parts old diff hi hj t r).symm ▸ l⟩

/- A partition into disjoint triples, apart from any isolated vertices. -/
def triples (B : List (Nat × Nat)) :=
  ∀ p ∈ B, ∃ u v w, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
    (u,v) ∈ B ∧ (v,w) ∈ B ∧ (p.1 = u ∨ p.1 = v ∨ p.1 = w) ∧
    closed B (fun z => z = u ∨ z = v ∨ z = w)

theorem graph {b n : Nat} {A : Nat → Nat}
    (old : ∀ i, i < n → A i < b)
    (diff : ∀ i, i < n → ∀ j, j < n → A i = A j → i = j) :
    triples (links b n A) := by
  intro p hp
  obtain ⟨i,hi,l,_⟩ := edge hp
  obtain ⟨d,e,f,g,h,t⟩ := triple old diff hi
  exact ⟨_,_,_,d,e,f,g,h,l,t⟩

def usedBy (B : List (Nat × Nat)) (z : Nat) :=
  ∃ p ∈ B, z = p.1 ∨ z = p.2

theorem combine {B C : List (Nat × Nat)} (l : triples B) (r : triples C)
    (free : ∀ z, usedBy B z → usedBy C z → False) : triples (B ++ C) := by
  have keep (D F : List (Nat × Nat)) (t : triples D)
      (sep : ∀ z, usedBy D z → usedBy F z → False)
      (cover : ∀ p, p ∈ B ++ C ↔ p ∈ D ∨ p ∈ F) (p) (hp : p ∈ D) :
      ∃ u v w, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      (u,v) ∈ B ++ C ∧ (v,w) ∈ B ++ C ∧ (p.1 = u ∨ p.1 = v ∨ p.1 = w) ∧
      closed (B ++ C) (fun z => z = u ∨ z = v ∨ z = w) := by
    obtain ⟨u,v,w,d,e,f,g,h,m,cl⟩ := t p hp
    refine ⟨u,v,w,d,e,f,(cover _).mpr (.inl g),(cover _).mpr (.inl h),m,?_⟩
    intro q hq
    rcases (cover q).mp hq with first|last
    · exact cl q first
    · have avoid (z : Nat) (hz : z = q.1 ∨ z = q.2) : ¬ (z = u ∨ z = v ∨ z = w) := by
        intro bad
        apply sep z _ ⟨q,last,hz⟩
        rcases bad with a|a|a
        · exact ⟨_,g,.inl a⟩
        · exact ⟨_,g,.inr a⟩
        · exact ⟨_,h,.inr a⟩
      exact iff_of_false (avoid q.1 (.inl rfl)) (avoid q.2 (.inr rfl))
  intro p hp
  rcases List.mem_append.mp hp with a|a
  · exact keep B C l free (fun _ => List.mem_append) p a
  · exact keep C B r (fun z c b => free z b c) (fun _ => List.mem_append.trans or_comm) p a

#print axioms separate_parts
#print axioms edge
#print axioms triple
#print axioms graph
#print axioms combine
end Ring192
