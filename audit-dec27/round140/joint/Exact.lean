import AaronsonAmbainis.DisjointSupports

/-! Append to Upper.lean using the extraction script in ../upper. For two
ordered indices, attaining the product in worst-case deterministic depth
forces a one-batch separator on the same budget. -/
noncomputable section
namespace Upper140
open AaronsonAmbainis Finset

variable {Ω : ProductSpace} {U V : Type} [Zero U] [AddCommGroup V]
  {a : Bool → Ω → U} {b : Bool → Ω → V} {A B d : ℕ}
  {C : Subcube Ω} {Q W F : Finset Ω.Coord}

theorem bool_pair {i j : Bool} (h : i < j) : i = false ∧ j = true := by
  exact (by decide : ∀ i j : Bool, i < j → i = false ∧ j = true) i j h

/-- Any set of coordinates that hits every original certificate must
spend at least d hits inside W. This is stronger than a cardinality
bound on the hitting set alone. -/
def Packed (f : Ω → U) (A d : ℕ) (C : Subcube Ω) : Prop :=
  ∃ W : Finset Ω.Coord, W ⊆ C.free ∧ W.card ≤ d*A ∧
    ∀ F : Finset Ω.Coord, (∀ (x : Ω) (S : Finset Ω.Coord), Cert f x S →
      ∃ i ∈ S, i ∈ F) → d ≤ (F ∩ W).card

theorem grow {f : Ω → U} {x : Ω} (cert : Cert f x Q)
    (free : Q ⊆ C.free) (size : Q.card ≤ A)
    {ans : ∀ i : Q, Ω.Value i} (child : Packed f A d (C.withAnswers ans)) :
    Packed f A (d+1) C := by
  obtain ⟨W,sub,budget,hits⟩ := child
  change W ⊆ C.free \ Q at sub
  refine ⟨Q ∪ W,union_subset free (sub.trans sdiff_subset),?_,?_⟩
  · rw [Nat.succ_mul]
    have := card_union_le Q W
    omega
  intro F hf
  obtain ⟨i,iq,if'⟩ := hf x Q cert
  have miss : i ∉ W := fun iw => (mem_sdiff.mp (sub iw)).2 iq
  have lt : (F ∩ W).card < (F ∩ (Q ∪ W)).card := by
    refine card_lt_card ⟨inter_subset_inter (Subset.rfl) subset_union_right,?_⟩
    intro back
    exact miss (mem_inter.mp (back (mem_inter.mpr ⟨if',mem_union.mpr (Or.inl iq)⟩))).2
  exact Nat.succ_le_of_lt ((hits F hf).trans_lt lt)

def Saved (a : Bool → Ω → U) (b : Bool → Ω → V) (A d : ℕ) (C : Subcube Ω) : Prop :=
  ∃ t, Solves a b C t ∧ ∀ x, t.queries x < d*A

theorem grow_or_save (pos : 0 < A) (certs : ∀ k, SupportIsUnionOfSubcubes A (a k))
    (disj : HaveDisjointSupports a b) (bound : RightBound a b d C) :
    Saved a b A d C ∨ Packed (a false) A d C := by
  induction d generalizing C with
  | zero =>
    right
    exact ⟨∅,empty_subset _,by simp,fun _ _ => Nat.zero_le _⟩
  | succ d ih =>
    by_cases active : Conflict a b C
    case neg =>
      obtain ⟨k,hk⟩ := finished active
      exact Or.inl ⟨.output k,hk,fun _ => Nat.mul_pos (Nat.succ_pos d) pos⟩
    obtain ⟨i,j,lt,⟨x,hx,nx⟩,_⟩ := active
    obtain ⟨rfl,rfl⟩ := bool_pair lt
    obtain ⟨S,small,cert⟩ := certs false x nx
    let Q := S ∩ C.free
    have free : Q ⊆ C.free := inter_subset_right
    have width : Q.card ≤ A := (card_le_card inter_subset_left).trans small
    have lower (ans : ∀ i : Q, Ω.Value i) : RightBound a b d (C.withAnswers ans) := by
      intro k l cmp seen T ht
      obtain ⟨rfl,rfl⟩ := bool_pair cmp
      obtain ⟨M,sub,mono,maximal⟩ := (ht.mono (parent free ans)).exists_maximal
      obtain ⟨r,rs,rm,rc⟩ := intersection disj lt hx cert mono maximal
      have drops := smaller (S:=M) free ⟨r,rm,mem_inter.mpr ⟨rs,rc⟩⟩
      have old := bound false true lt (seen_parent free ans seen) M mono
      exact Nat.le_of_lt_succ ((card_le_card (inter_subset_inter sub (Subset.rfl))).trans_lt
        (drops.trans_le old))
    rcases width.eq_or_lt with full | short
    · by_cases packed : ∃ ans : ∀ i : Q, Ω.Value i, Packed (a false) A d (C.withAnswers ans)
      · obtain ⟨ans,child⟩ := packed
        have eq : Q = S := eq_of_subset_of_card_le inter_subset_left (full.symm ▸ small)
        have original : Cert (a false) x Q := by rw [eq]; exact cert
        exact Or.inr (grow original free width child)
      · have saved (ans : ∀ i : Q, Ω.Value i) : Saved a b A d (C.withAnswers ans) :=
          (ih (lower ans)).resolve_right (fun h => packed ⟨ans,h⟩)
        unfold Saved at saved
        choose next correct price using saved
        refine Or.inl ⟨.read Q next,read correct,?_⟩
        intro z
        have := price (Q.restrict z) z
        rw [QueryTree.queries,Nat.succ_mul]
        omega
    · choose next correct price using fun ans : ∀ i : Q, Ω.Value i =>
        solve (read_certificate certs disj) (lower ans)
      refine Or.inl ⟨.read Q next,read correct,?_⟩
      intro z
      have := ((price (Q.restrict z)).cost z).1
      rw [QueryTree.queries,Nat.succ_mul]
      omega

theorem trapped (disj : HaveDisjointSupports a b)
    (degree : DegreeAtMost B (b true)) (all : ∀ x, C.Contains x)
    (hits : ∀ F : Finset Ω.Coord, (∀ (x : Ω) (S : Finset Ω.Coord), Cert (a false) x S →
      ∃ i ∈ S, i ∈ F) → B ≤ (F ∩ W).card)
    (mono : InMonomial (b true) C F)
    (maximal : ∀ i ∉ F, ¬InMonomial (b true) C (insert i F)) : F ⊆ W := by
  have inside : B ≤ (F ∩ W).card := by
    apply hits
    intro x S cert
    obtain ⟨i,si,fi,_⟩ := intersection disj (by decide : false < true) (all x) cert mono maximal
    exact ⟨i,si,fi⟩
  have eq : F ∩ W = F := eq_of_subset_of_card_le inter_subset_left
    ((mono.card_le degree).trans inside)
  exact fun i hi => (mem_inter.mp (show i ∈ F ∩ W by rwa [eq])).2

/-- The two labels may have arbitrary complementary functions b(false)
and a(true). The more restricted ordinary disjoint-pair case follows. -/
theorem two_label (pos : 0 < A) (certs : ∀ k, SupportIsUnionOfSubcubes A (a k))
    (degree : ∀ k, DegreeAtMost B (b k)) (disj : HaveDisjointSupports a b) :
    (∃ t, QueryTree.Separates t a b ∧ ∀ x, t.queries x < A * B) ∨
    (∃ t, QueryTree.Separates t a b ∧ ∀ x, t.queries x ≤ A * B ∧ t.rounds x ≤ 1) := by
  by_cases valid : Nonempty Ω
  case neg =>
    exact Or.inr ⟨.output false,fun x => (valid ⟨x⟩).elim,fun x => (valid ⟨x⟩).elim⟩
  let C : Subcube Ω := ⟨univ,Classical.choice valid⟩
  have all (x : Ω) : C.Contains x := fun i hi => (hi (mem_univ i)).elim
  have bound : RightBound a b B C := fun _ j _ _ _ mono =>
    (card_le_card inter_subset_left).trans (mono.card_le (degree j))
  have solves {t} (h : Solves a b C t) : QueryTree.Separates t a b := by
    rintro x k ⟨y,ly,ny⟩ ⟨z,lz,nz⟩
    exact h x (all x) k ⟨y,ly,all y,ny⟩ ⟨z,lz,all z,nz⟩
  rw [Nat.mul_comm A B]
  rcases grow_or_save pos certs disj bound with ⟨t,ok,cost⟩ | ⟨W,free,price,hits⟩
  · exact Or.inl ⟨t,solves ok,cost⟩
  have done (ans : ∀ i : W, Ω.Value i) : ¬ Conflict a b (C.withAnswers ans) := by
    rintro ⟨i,j,lt,⟨x,hx,nx⟩,⟨y,hy,ny⟩⟩
    obtain ⟨rfl,rfl⟩ := bool_pair lt
    obtain ⟨S,_,cert⟩ := certs false x nx
    obtain ⟨M,_,mono,maximal⟩ := (inMonomial_empty hy ny).exists_maximal
    obtain ⟨r,_,rm,rc⟩ := intersection disj lt hx cert mono maximal
    obtain ⟨F,sub,original,fmax⟩ := (mono.mono (parent free ans)).exists_maximal
    have subset := trapped disj (degree true) all hits original fmax
    exact (mem_sdiff.mp rc).2 (subset (sub rm))
  choose k correct using fun ans : ∀ i : W, Ω.Value i => finished (done ans)
  refine Or.inr ⟨.read W (fun ans => .output (k ans)),solves (read correct),?_⟩
  intro x
  exact ⟨by simpa [QueryTree.queries] using price,by simp [QueryTree.rounds]⟩

#print axioms bool_pair
#print axioms grow
#print axioms grow_or_save
#print axioms trapped
#print axioms two_label
end Upper140
end
