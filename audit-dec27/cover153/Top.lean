import Width
open ProofSystems ProofSystems.Resolution
namespace Cover153
variable {v : Nat} {F : CNF (Fin v)}

def Full (G : CNF (Fin v)) (x : Fin v → Bool) :=
  ∀ A ∈ G, ¬A.Holds x → ∀ i, i ∈ A.map Prod.fst

theorem shortPremise (h : ¬∃ x, Full F x) (x : Fin v → Bool) :
    ∃ B, Narrow F (v-1) B ∧ ¬B.Holds x := by
  have bad : ∃ A ∈ F, ¬A.Holds x ∧ ∃ i, i ∉ A.map Prod.fst := by
    apply Classical.byContradiction
    intro hn
    exact h ⟨x,fun A ha hf i => Classical.byContradiction fun hi => hn ⟨A,ha,hf,i,hi⟩⟩
  obtain ⟨A,ha,hf,i,hi⟩ := bad
  let P := (List.finRange v).filter fun j => j != i
  have lt : P.length < (List.finRange v).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨i,List.mem_finRange _,by simp⟩
  rw [List.length_finRange] at lt
  refine ⟨wrong P x, premise ha (fun l hl => literal hf hl ?_) (by simp [wrong]; omega),?_⟩
  · have ne : l.1 ≠ i := fun eq => hi (List.mem_map.mpr ⟨l,hl,eq⟩)
    exact List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using ne⟩
  · rintro ⟨l,hl,hx⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    simp at hx

theorem top (pos : 0 < v) (h : ¬∃ x, Full F x) : Refutes F (v-1) := by
  generalize he : List.finRange v = L
  have mem (j : Fin v) : j ∈ L := he ▸ List.mem_finRange _
  have len : L.length = v := by rw [← he, List.length_finRange]
  have nd : L.Nodup := he ▸ List.nodup_finRange v
  cases L with
  | nil => simp at len; omega
  | cons u R =>
    rw [List.length_cons] at len
    obtain ⟨hu,nr⟩ := List.nodup_cons.mp nd
    apply finish R nr (by omega)
    intro S size seteq x
    have fresh : u ∉ S := fun hm => hu ((seteq _).mp hm)
    have branch (b : Bool) : ∃ B, Narrow F (v-1) B ∧ B ⊆ (u,b)::wrong S x := by
      rw [← extend fresh x b]
      obtain ⟨B,nb,hb⟩ := shortPremise h (fun j => if j = u then !b else x j)
      refine ⟨B,nb,fun l hl => literal hb hl ?_⟩
      rw [List.mem_cons,seteq,← List.mem_cons]
      exact mem _
    obtain ⟨A,na,sa⟩ := branch true
    obtain ⟨B,nb,sb⟩ := branch false
    exact pivot u na nb sa sb (by simp [wrong]; omega)

theorem wide {x : Fin v → Bool} (hx : Full F x)
    {L : CNF (Fin v)} (d : Derivation (Infers F) L) {w : Nat} (lt : w < v)
    (b : L.WidthAtMost w) : L.Holds x := by
  induction d with
  | nil => simp [CNF.Holds]
  | @cons earlier ps line _ inf sub ih =>
    have ok := ih fun D hD => b D (.tail _ hD)
    have use : ∀ D ∈ ps, D.Holds x := fun D hD => ok D (sub hD)
    unfold CNF.Holds
    rw [List.forall_mem_cons]
    refine ⟨?_,ok⟩
    cases inf with
    | @clause A _ ha incl =>
      apply Classical.byContradiction
      intro nf
      have falseA : ¬ A.Holds x := fun ⟨l,h,e⟩ => nf ⟨l,incl h,e⟩
      have all : List.finRange v ⊆ line.map Prod.fst := by
        intro i _
        obtain ⟨l,m,e⟩ := List.mem_map.mp (hx A ha falseA i)
        exact List.mem_map.mpr ⟨l,incl m,e⟩
      have big := (List.nodup_finRange v).length_le_of_subset all
      rw [List.length_finRange,List.length_map] at big
      exact (Nat.not_le.mpr lt) (Nat.le_trans big (b _ (.head _)))
    | @weaken A _ incl =>
      obtain ⟨l,h,e⟩ := use A (.head _)
      exact ⟨l,incl h,e⟩
    | @resolve A B _ u a c =>
      cases val : x u with
      | false =>
        obtain ⟨l,m,e⟩ := use A (.head _)
        rcases List.mem_cons.mp (a m) with rfl | hl
        · simp [val] at e
        · exact ⟨_,hl,e⟩
      | true =>
        obtain ⟨l,m,e⟩ := use B (.tail _ (.head _))
        rcases List.mem_cons.mp (c m) with rfl | hl
        · simp [val] at e
        · exact ⟨_,hl,e⟩

theorem sharp (pos : 0 < v) : (¬Refutes F (v-1)) ↔ ∃ x, Full F x := by
  constructor
  · exact fun h => Classical.byContradiction fun hn => h (top pos hn)
  · rintro ⟨x,hx⟩ ⟨L,⟨d,m⟩,b⟩
    obtain ⟨l,hl,_⟩ := wide hx d (by omega) b [] m
    simp at hl

#print axioms shortPremise
#print axioms top
#print axioms wide
#print axioms sharp
end Cover153
