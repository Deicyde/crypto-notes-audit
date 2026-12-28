import AaronsonAmbainis.DisjointSupports

/-! Both ways of using the certificate/monomial intersection in Theorem 9.1(c). -/
noncomputable section
namespace Upper140
open AaronsonAmbainis Finset
variable {Ω : ProductSpace} {K U V : Type} [LinearOrder K] [Zero U] [AddCommGroup V]
  {a : K → Ω → U} {b : K → Ω → V} {A B d w : ℕ}
  {C : Subcube Ω} {Q F S : Finset Ω.Coord}

/-- The two nonzero witnesses in a conflict need not be the same point. -/
def Seen {X : Type} [Zero X] (C : Subcube Ω) (f : Ω → X) : Prop :=
  ∃ x, C.Contains x ∧ f x ≠ 0

def Conflict (a : K → Ω → U) (b : K → Ω → V) (C : Subcube Ω) : Prop :=
  ∃ k j, k < j ∧ Seen C (a k) ∧ Seen C (b j)

def Cert (f : Ω → U) (x : Ω) (S : Finset Ω.Coord) : Prop :=
  ∀ y : Ω, (∀ i ∈ S, y i = x i) → f y ≠ 0

/-- Count only the free coordinates of the original certificates.
    Only comparisons which could still cause a conflict matter. -/
def LeftBound (a : K → Ω → U) (b : K → Ω → V) (d : ℕ) (C : Subcube Ω) : Prop :=
  ∀ k j, k < j → Seen C (b j) → ∀ x, C.Contains x → a k x ≠ 0 →
    ∃ S, (S ∩ C.free).card ≤ d ∧ Cert (a k) x S

def RightBound (a : K → Ω → U) (b : K → Ω → V) (d : ℕ) (C : Subcube Ω) : Prop :=
  ∀ k j, k < j → Seen C (a k) → ∀ F, InMonomial (b j) C F → (F ∩ C.free).card ≤ d

/-- Any certificate at a point of this subcube meets any maximal monomial
    of a conflicting later function, in a coordinate which is still free. -/
theorem intersection (disj : HaveDisjointSupports a b) {k j : K} (lt : k < j)
    {x : Ω} (hx : C.Contains x) (cert : Cert (a k) x S)
    (mono : InMonomial (b j) C F)
    (maximal : ∀ i ∉ F, ¬InMonomial (b j) C (insert i F)) :
    ∃ i ∈ S, i ∈ F ∧ i ∈ C.free := by
  obtain ⟨y, hy, nz, same⟩ := mono.exists_nonzero maximal hx
  by_contra none
  refine (cert y ?_) ((disj k j lt y).resolve_right nz)
  intro i hi
  by_cases hf : i ∈ F
  · have fixed : i ∉ C.free := fun free => none ⟨i,hi,hf,free⟩
    exact (hy i fixed).trans (hx i fixed).symm
  · exact same i hf

theorem parent (free : Q ⊆ C.free) (ans : ∀ i : Q, Ω.Value i)
    (x : Ω) (hx : (C.withAnswers ans).Contains x) : C.Contains x :=
  fun i hi => (hx i fun h => hi (mem_sdiff.1 h).1).trans (dite_eq_right fun h => hi (free h))

theorem seen_parent {X : Type} [Zero X] {f : Ω → X} (free : Q ⊆ C.free)
    (ans : ∀ i : Q, Ω.Value i) (h : Seen (C.withAnswers ans) f) : Seen C f := by
  obtain ⟨x,hx,nz⟩ := h
  exact ⟨x,parent free ans x hx,nz⟩

theorem smaller (free : Q ⊆ C.free) (hit : ∃ i ∈ S, i ∈ Q) :
    (S ∩ (C.free \ Q)).card < (S ∩ C.free).card := by
  obtain ⟨i,hi,hq⟩ := hit
  refine card_lt_card ⟨inter_subset_inter (Subset.rfl) sdiff_subset, fun back => ?_⟩
  exact (mem_sdiff.1 (mem_inter.1 (back (mem_inter.2 ⟨hi,free hq⟩))).2).2 hq

/-- One round reads a set of at most w free coordinates. The invariant
    then holds with a strictly smaller natural number for every answer. -/
def Step (a : K → Ω → U) (b : K → Ω → V) (w : ℕ) (P : ℕ → Subcube Ω → Prop) : Prop :=
  ∀ d C, P d C → Conflict a b C → ∃ Q : Finset Ω.Coord,
    Q ⊆ C.free ∧ Q.card ≤ w ∧ 0 < d ∧ ∀ ans : ∀ i : Q, Ω.Value i, P (d-1) (C.withAnswers ans)

/-- Query one largest-index monomial. Every still relevant certificate shrinks. -/
theorem read_monomial [Finite K] (degree : ∀ j, DegreeAtMost B (b j)) (disj : HaveDisjointSupports a b) :
    Step a b B (LeftBound a b) := by
  rintro d C bound ⟨k₀,j₀,lt₀,⟨x₀,hx₀,nz₀⟩,hb₀⟩
  obtain ⟨j,hj,last⟩ := Set.exists_max_image {j | Seen C (b j)} id (Set.toFinite _) ⟨j₀,hb₀⟩
  have highest (i) (h : Seen C (b i)) : i ≤ j := last i h
  obtain ⟨y,hy,ny⟩ := (show Seen C (b j) from hj)
  obtain ⟨F, -, mono, maximal⟩ := (inMonomial_empty hy ny).exists_maximal
  let Q := F ∩ C.free
  have free : Q ⊆ C.free := inter_subset_right
  have decrease (k i : K) (lt : k < i) (hi : Seen C (b i)) (x : Ω) (hx : C.Contains x)
      (nz : a k x ≠ 0) : ∃ S, (S ∩ (C.free \ Q)).card < d ∧ Cert (a k) x S := by
    obtain ⟨S,hs,cert⟩ := bound k i lt hi x hx nz
    obtain ⟨l,ls,lf,lc⟩ := intersection disj (lt.trans_le (highest i hi)) hx cert mono maximal
    exact ⟨S, (smaller free ⟨l,ls,mem_inter.2 ⟨lf,lc⟩⟩).trans_le hs, cert⟩
  obtain ⟨_,pos,-⟩ := decrease k₀ j₀ lt₀ hb₀ x₀ hx₀ nz₀
  refine ⟨Q, free, (card_le_card inter_subset_left).trans (mono.card_le (degree j)),
    Nat.zero_lt_of_lt pos, ?_⟩
  intro ans k i lt hi x hx nz
  obtain ⟨S,hs,cert⟩ := decrease k i lt (seen_parent free ans hi) x (parent free ans x hx) nz
  exact ⟨S,Nat.le_sub_one_of_lt hs,cert⟩

/-- The reverse orientation, rechecking the source's round bound directly.
    Each surviving monomial extends to an old maximal one meeting the query. -/
theorem read_certificate [Finite K] (certs : ∀ k, SupportIsUnionOfSubcubes A (a k))
    (disj : HaveDisjointSupports a b) : Step a b A (RightBound a b) := by
  rintro d C bound ⟨k₀,j₀,lt₀,ha₀,⟨y₀,hy₀,ny₀⟩⟩
  obtain ⟨k,hk,first⟩ := Set.exists_min_image {k | Seen C (a k)} id (Set.toFinite _) ⟨k₀,ha₀⟩
  have lowest (i) (h : Seen C (a i)) : k ≤ i := first i h
  obtain ⟨x,hx,nx⟩ := (show Seen C (a k) from hk)
  obtain ⟨S,hs,cert⟩ := certs k x nx
  let Q := S ∩ C.free
  have free : Q ⊆ C.free := inter_subset_right
  have decrease (i j : K) (lt : i < j) (hi : Seen C (a i)) (T : Finset Ω.Coord)
      (hT : InMonomial (b j) C T) : (T ∩ (C.free \ Q)).card < d := by
    obtain ⟨F,sub,mono,maximal⟩ := hT.exists_maximal
    obtain ⟨l,ls,lf,lc⟩ := intersection disj ((lowest i hi).trans_lt lt) hx cert mono maximal
    have drop : (F ∩ (C.free \ Q)).card < (F ∩ C.free).card :=
      smaller free ⟨l,lf,mem_inter.2 ⟨ls,lc⟩⟩
    exact (card_le_card (inter_subset_inter sub (Subset.rfl))).trans_lt (drop.trans_le (bound i j lt hi F mono))
  have pos := decrease k₀ j₀ lt₀ ha₀ ∅ (inMonomial_empty hy₀ ny₀)
  refine ⟨Q,free,(card_le_card inter_subset_left).trans hs,Nat.zero_lt_of_lt pos,?_⟩
  intro ans i j lt hi T hT
  exact Nat.le_sub_one_of_lt (decrease i j lt (seen_parent free ans hi) T (hT.mono (parent free ans)))

/-- This bound applies to every branch individually and to every read
    node individually, not just to averages over paths. -/
inductive Batches {Ω : ProductSpace} {K : Type} (w : ℕ) : ℕ → QueryTree Ω K → Prop
  | done (d : ℕ) (k : K) : Batches w d (.output k)
  | ask {d : ℕ} {Q : Finset Ω.Coord} {next : (∀ i : Q, Ω.Value i) → QueryTree Ω K}
      (size : Q.card ≤ w) (rest : ∀ ans, Batches w d (next ans)) :
      Batches w (d + 1) (.read Q next)

omit [LinearOrder K] in
theorem Batches.cost {t : QueryTree Ω K} (h : Batches w d t) (x : Ω) :
    t.queries x ≤ d * w ∧ t.rounds x ≤ d := by
  induction h with
  | done => simp
  | @ask d Q next size _ ih =>
    obtain ⟨queries,rounds⟩ := ih (Q.restrict x)
    rw [QueryTree.queries, QueryTree.rounds, Nat.succ_mul]
    omega

def Solves (a : K → Ω → U) (b : K → Ω → V) (C : Subcube Ω) (t : QueryTree Ω K) : Prop :=
  ∀ x, C.Contains x → ∀ k,
    (∃ y ∈ t.leaf x, C.Contains y ∧ a k y ≠ 0) →
    (∃ z ∈ t.leaf x, C.Contains z ∧ b k z ≠ 0) → t.eval x = k

theorem inside {x : Ω} (hx : C.Contains x) : (C.withAnswers (Q.restrict x)).Contains x := by
  intro i hi
  by_cases h : i ∈ Q
  · simp [Subcube.withAnswers, Function.updateFinset, h]
  · simpa [Subcube.withAnswers, Function.updateFinset, h] using hx i fun hf => hi (mem_sdiff.2 ⟨hf,h⟩)

omit [LinearOrder K] in
theorem read {next : (∀ i : Q, Ω.Value i) → QueryTree Ω K}
    (rest : ∀ ans, Solves a b (C.withAnswers ans) (next ans)) :
    Solves a b C (.read Q next) := by
  rintro x hx k ⟨y,ly,hy,ny⟩ ⟨z,lz,hz,nz⟩
  obtain ⟨ey,ly⟩ := QueryTree.mem_leaf_read.1 ly
  obtain ⟨ez,lz⟩ := QueryTree.mem_leaf_read.1 lz
  refine rest (Q.restrict x) x (inside hx) k ⟨y,ly,?_,ny⟩ ⟨z,lz,?_,nz⟩
  · rw [← ey]
    exact inside hy
  · rw [← ez]
    exact inside hz

variable [Nonempty K]

theorem finished (h : ¬Conflict a b C) : ∃ k, Solves a b C (.output k) := by
  let active (k : K) := Seen C (a k) ∧ Seen C (b k)
  refine ⟨Classical.epsilon active, ?_⟩
  rintro x _ k ⟨y,_,hy,ny⟩ ⟨z,_,hz,nz⟩
  have hk : active k := ⟨⟨y,hy,ny⟩,⟨z,hz,nz⟩⟩
  have chosen : active (Classical.epsilon active) := Classical.epsilon_spec ⟨k,hk⟩
  exact le_antisymm (not_lt.1 fun lt => h ⟨_,_,lt,hk.1,chosen.2⟩)
    (not_lt.1 fun lt => h ⟨_,_,lt,chosen.1,hk.2⟩)

theorem solve {P : ℕ → Subcube Ω → Prop} (step : Step a b w P) (start : P d C) :
    ∃ t, Solves a b C t ∧ Batches w d t := by
  induction d using Nat.strong_induction_on generalizing C with | _ d ih
  by_cases h : Conflict a b C
  · obtain ⟨Q, -, size, pos, smaller⟩ := step d C start h
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_one.2 pos
    choose next works cost using fun ans : ∀ i : Q, Ω.Value i =>
      ih d d.lt_succ_self (C := C.withAnswers ans) (smaller ans)
    exact ⟨.read Q next,read works,.ask size cost⟩
  · obtain ⟨k,hk⟩ := finished h
    exact ⟨.output k,hk,.done _ _⟩

theorem from_root {P : ℕ → Subcube Ω → Prop} (step : Step a b w P) (start : ∀ C, P d C) :
    ∃ t, QueryTree.Separates t a b ∧ Batches w d t := by
  by_cases h : Nonempty Ω
  · let C : Subcube Ω := ⟨univ,Classical.choice h⟩
    have all (x : Ω) : C.Contains x := fun i hi => (hi (mem_univ i)).elim
    obtain ⟨t,ok,cost⟩ := solve step (start C)
    refine ⟨t,?_,cost⟩
    rintro x k ⟨y,ly,ny⟩ ⟨z,lz,nz⟩
    exact ok x (all x) k ⟨y,ly,all y,ny⟩ ⟨z,lz,all z,nz⟩
  · exact ⟨.output (Classical.ofNonempty : K),fun x => (h ⟨x⟩).elim,.done _ _⟩

theorem two_trees [Finite K] (certs : ∀ k, SupportIsUnionOfSubcubes A (a k))
    (degree : ∀ k, DegreeAtMost B (b k)) (disj : HaveDisjointSupports a b) :
    (∃ t, QueryTree.Separates t a b ∧ Batches B A t) ∧
    (∃ t, QueryTree.Separates t a b ∧ Batches A B t) := by
  constructor
  · refine from_root (read_monomial degree disj) ?_
    intro C k _ _ _ x _ nz
    obtain ⟨S,small,cert⟩ := certs k x nz
    exact ⟨S,(card_le_card inter_subset_left).trans small,cert⟩
  · refine from_root (read_certificate certs disj) ?_
    intro C _ j _ _ F mono
    exact (card_le_card inter_subset_left).trans (mono.card_le (degree j))

theorem minimum_rounds [Finite K] (certs : ∀ k, SupportIsUnionOfSubcubes A (a k))
    (degree : ∀ k, DegreeAtMost B (b k)) (disj : HaveDisjointSupports a b) :
    ∃ t, QueryTree.Separates t a b ∧ Batches (max A B) (min A B) t ∧
      ∀ x, t.queries x ≤ A * B ∧ t.rounds x ≤ min A B := by
  obtain ⟨first,second⟩ := two_trees certs degree disj
  rcases le_total A B with le | le
  · rw [min_eq_left le,max_eq_right le]
    obtain ⟨t,ok,cost⟩ := first
    exact ⟨t,ok,cost,cost.cost⟩
  · rw [min_eq_right le,max_eq_left le,Nat.mul_comm A B]
    obtain ⟨t,ok,cost⟩ := second
    exact ⟨t,ok,cost,cost.cost⟩

/-- Recover the exact quantified declaration from the independent bound. -/
theorem original : SeparatingTreeForSubcubes := by
  intro Ω K U V _ _ _ _ _ _ _ a b A B certs degree disj
  obtain ⟨t,ok,_,cost⟩ := minimum_rounds certs degree disj
  exact ⟨t,ok,fun x => ⟨(cost x).1,(cost x).2.trans (min_le_right A B)⟩⟩

end Upper140

#print axioms Upper140.intersection
#print axioms Upper140.read_monomial
#print axioms Upper140.read_certificate
#print axioms Upper140.Batches.cost
#print axioms Upper140.finished
#print axioms Upper140.read
#print axioms Upper140.solve
#print axioms Upper140.from_root
#print axioms Upper140.two_trees
#print axioms Upper140.minimum_rounds
#print axioms Upper140.original
