import Search

/-! Write subsets of coordinates as their characteristic Boolean vectors.
A face fixes some coordinates and leaves the rest free. -/
namespace Families168

abbrev Vertex (n : Nat) := Fin n → Bool
abbrev Face (n : Nat) := Fin n → Option Bool
abbrev Outmap (n : Nat) := Vertex n → Vertex n
variable {n : Nat} {s : Outmap n}

def zero : Vertex n := fun _ => false

def prepend (b : Bool) (x : Vertex n) : Vertex (n+1) := Fin.cases b x

theorem vertices (n : Nat) : Enumerated (Vertex n) := by
  induction n with
  | zero =>
    refine ⟨[zero],by simp,fun v => ?_⟩
    have e : v = zero := funext fun i => Fin.elim0 i
    simp [e]
  | succ n ih =>
    obtain ⟨l,nd,all⟩ := ih
    have inj (b : Bool) : Function.Injective (prepend (n := n) b) := by
      intro x y e
      exact funext fun i => by simpa [prepend] using congrFun e i.succ
    refine ⟨l.map (prepend false) ++ l.map (prepend true), ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨distinct_images (inj _) nd,distinct_images (inj _) nd,?_⟩
      intro x hx y hy h
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      simpa [prepend] using congrFun h 0
    · intro x
      let tail : Vertex n := fun i => x i.succ
      have e : prepend (x 0) tail = x := by
        apply funext
        exact Fin.forall_fin_succ.mpr ⟨by simp [prepend],fun i => by simp [prepend,tail]⟩
      rw [List.mem_append]
      cases h : x 0 with
      | false => exact .inl (List.mem_map.mpr ⟨tail,all tail,by rwa [h] at e⟩)
      | true => exact .inr (List.mem_map.mpr ⟨tail,all tail,by rwa [h] at e⟩)

/-- On a fixed coordinate check membership, on a free one check no exit. -/
def check (fixed : Option Bool) (bit out : Bool) : Prop :=
  match fixed with
  | none => out = false
  | some b => bit = b

def IsSink (s : Outmap n) (F : Face n) (x : Vertex n) : Prop :=
  ∀ i, check (F i) (x i) (s x i)

def Unique (p : Vertex n → Prop) := ∃ x, p x ∧ ∀ y, p y → y = x

def USO (s : Outmap n) : Prop := ∀ F, Unique (IsSink s F)

theorem same {p : Vertex n → Prop} (u : Unique p) {x y : Vertex n}
    (hx : p x) (hy : p y) : x = y := by
  obtain ⟨z,_,h⟩ := u
  exact (h _ hx).trans (h _ hy).symm

def flip (s : Outmap n) (i : Fin n) : Outmap n :=
  fun x j => if j = i then !(s x j) else s x j

/-- Reversing all edges in any one direction preserves the face promise.
This fact does not require or assert acyclicity. -/
theorem flipped (h : USO s) (i : Fin n) : USO (flip s i) := by
  intro F
  cases free : F i with
  | some b =>
    have e : IsSink (flip s i) F = IsSink s F := by
      funext x
      unfold IsSink
      apply forall_congr
      intro j
      by_cases eq : j = i
      · subst j; simp [free,check]
      · simp [flip,eq]
    rw [e]
    exact h F
  | none =>
    let rest (x : Vertex n) := ∀ j, j ≠ i → check (F j) (x j) (s x j)
    let slice (b : Bool) : Face n := fun j => if j = i then some b else F j
    have part (b : Bool) (x : Vertex n) :
        IsSink s (slice b) x ↔ x i = b ∧ rest x := by
      constructor
      · intro p
        exact ⟨by simpa [slice,check] using p i,fun j ne => by simpa [slice,ne] using p j⟩
      · rintro ⟨eq,r⟩ j
        by_cases e : j = i
        · subst j; simp [slice,check,eq]
        · simpa [slice,e] using r j e
    have old (x : Vertex n) : IsSink s F x ↔ s x i = false ∧ rest x := by
      constructor
      · intro p
        exact ⟨by simpa [free,check] using p i,fun j _ => p j⟩
      · rintro ⟨eq,r⟩ j
        by_cases e : j = i
        · subst j; simp [free,check,eq]
        · exact r j e
    have new (x : Vertex n) : IsSink (flip s i) F x ↔ s x i = true ∧ rest x := by
      constructor
      · intro p
        exact ⟨by simpa [flip,free,check] using p i,fun j ne => by simpa [flip,ne] using p j⟩
      · rintro ⟨eq,r⟩ j
        by_cases e : j = i
        · subst j; simp [flip,free,check,eq]
        · simpa [flip,e] using r j e
    obtain ⟨u,hu,only⟩ := h F
    obtain ⟨hu0,ru⟩ := (old u).mp hu
    have opposite (v : Vertex n) (r : rest v) : s v i = true ↔ v i = !(u i) := by
      constructor
      · intro e
        have ne : v i ≠ u i := by
          intro sameBit
          have vu := same (h (slice (u i))) ((part _ v).mpr ⟨sameBit,r⟩) ((part _ u).mpr ⟨rfl,ru⟩)
          rw [vu, hu0] at e
          contradiction
        cases a : v i <;> cases b : u i <;> simp_all only [Bool.not_false,Bool.not_true]
      · intro e
        cases bit : s v i with
        | true => rfl
        | false =>
          have vu := only v ((old v).mpr ⟨bit,r⟩)
          rw [vu] at e
          cases c : u i <;> simp [c] at e
    obtain ⟨v,hv,unique⟩ := h (slice (!(u i)))
    obtain ⟨bit,rv⟩ := (part _ v).mp hv
    refine ⟨v,(new v).mpr ⟨(opposite v rv).mpr bit,rv⟩,?_⟩
    intro x hx
    obtain ⟨one,r⟩ := (new x).mp hx
    exact unique x ((part _ x).mpr ⟨(opposite x r).mp one,r⟩)

/-- Turn every shared answer bit into a zero by whole-direction flips. -/
theorem clear (h : USO s) (u v : Vertex n) (eq : s u = s v) (l : List (Fin n)) :
    ∃ t : Outmap n, USO t ∧ t u = t v ∧ ∀ i ∈ l, t u i = false := by
  induction l with
  | nil => exact ⟨s,h,eq,by simp⟩
  | cons i l ih =>
    obtain ⟨t,ht,e,z⟩ := ih
    cases bit : t u i with
    | false => exact ⟨t,ht,e,List.forall_mem_cons.mpr ⟨bit,z⟩⟩
    | true =>
      refine ⟨flip t i, flipped ht i, by unfold flip; rw [e], fun j hj => ?_⟩
      by_cases ji : j = i
      · subst j; simp [flip,bit]
      · simp [flip,ji,z j ((List.mem_cons.mp hj).resolve_left ji)]

theorem injective (h : USO s) : Function.Injective s := by
  intro u v eq
  obtain ⟨t,ht,e,z⟩ := clear h u v eq (List.finRange n)
  have hu : IsSink t (fun _ => none) u := fun i => z i (List.mem_finRange _)
  have hv : IsSink t (fun _ => none) v := fun i => by
    change t v i = false
    rw [← e]; exact z i (List.mem_finRange _)
  exact same (ht _) hu hv

theorem sink_search (L : List (Outmap n)) (legal : ∀ s ∈ L, USO s) :
    ∃ t : Tree (Vertex n), Within t L.length.log2 ∧ ∀ s ∈ L, s (run s t) = zero :=
  logarithmic (vertices n) zero L (fun s hs => injective (legal s hs))

#print axioms vertices
#print axioms same
#print axioms flipped
#print axioms clear
#print axioms injective
#print axioms sink_search

end Families168
