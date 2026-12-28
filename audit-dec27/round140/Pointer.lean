import Batch
import Base

/-! A lower bound for the original parallel QueryTree. At the start of
each round answer only the coordinates not yet seen. -/
noncomputable section
namespace Round140
open Finset AaronsonAmbainis Classical
variable {m h : ℕ} [NeZero m]

abbrev space (h : ℕ) (p : Law (Fin m)) : ProductSpace where
  Coord := Vertex m h
  Value _ := Fin m
  marginal _ := p

variable (p : Law (Fin m))

open Classical in
def mark (k : Path m h) (x : space h p) : ℝ := if follows x k then 1 else 0

theorem mark_ne (k : Path m h) (x : space h p) : mark p k x ≠ 0 ↔ follows x k := by
  unfold mark
  split <;> simp_all

theorem reads_path {k : Path m h} (x y : space h p)
    (same : ∀ v ∈ univ.image (node k), x v = y v) : mark p k x = mark p k y := by
  have eq : follows x k ↔ follows y k := by
    unfold follows
    apply forall_congr'
    intro i
    rw [same _ (mem_image_of_mem _ (mem_univ i))]
  unfold mark
  split <;> split <;> first | rfl | tauto

theorem certificates {A : ℕ} (ha : h ≤ A) (k : Path m h) :
    SupportIsUnionOfSubcubes (Ω := space h p) A (mark p k) := by
  intro x hx
  refine ⟨univ.image (node k),card_image_le.trans (by simpa using ha),fun y he => ?_⟩
  rw [reads_path p y x he]
  exact hx

theorem degree {B : ℕ} (hb : h ≤ B) (k : Path m h) :
    DegreeAtMost (Ω := space h p) B (mark p k) := by
  exact .reads (univ.image (node k)) (card_image_le.trans (by simpa using hb))
    (fun x y same => reads_path p x y same)

theorem disjoint (ord : LinearOrder (Path m h)) :
    @HaveDisjointSupports (space h p) (Path m h) ℝ ℝ ord.toLT inferInstance inferInstance
      (mark p) (mark p) := by
  intro k j hj x
  by_contra! both
  have e := unique_path ((mark_ne _ _ _).mp both.1) ((mark_ne _ _ _).mp both.2)
  subst j
  exact ((ord.lt_iff_le_not_ge k k).mp hj).2 (ord.le_refl k)

variable {p}

theorem all_seen (hm : 2 ≤ m) {t : QueryTree (space h p) (Path m h)}
    (sep : t.Separates (mark p) (mark p)) (x : space h p) {k : Path m h} (a : follows x k)
    (i : Fin h) : node k i ∈ t.queried x := by
  have force (y : space h p) (hy : y ∈ t.leaf x) {l : Path m h} (hl : follows y l) :
      t.eval x = l := by
    have active : ∃ z ∈ t.leaf x, mark p l z ≠ 0 := ⟨y,hy,(mark_ne _ _ _).mpr hl⟩
    exact sep x l active active
  have hx := force x (fun _ _ => rfl) a
  by_contra miss
  obtain ⟨b,diff⟩ : ∃ b : Fin m, b ≠ k i := by
    by_cases e : k i = 0
    · exact ⟨⟨1,hm⟩,by rw [e]; exact fun he => Nat.one_ne_zero (congrArg Fin.val he)⟩
    · exact ⟨0,Ne.symm e⟩
  let y : Input m h := Function.update (fun v : Vertex m h => x v) (node k i) b
  have hy : y ∈ t.leaf x := by
    intro v hv
    exact Function.update_of_ne (show v ≠ node k i from fun he => miss (he ▸ hv)) _ _
  obtain ⟨l,hl⟩ := path_exists y
  have e := (force y hy hl).symm.trans hx
  subst l
  exact diff (by simpa [y] using hl i)

def fresh (k : Path m h) (P S : Finset (Vertex m h)) :=
  univ.filter fun i => node k i ∉ P ∧ node k i ∈ S

theorem pieces (k : Path m h) (P S T : Finset (Vertex m h)) :
    (fresh k P (S ∪ T)).card = (fresh k P S).card + (fresh k (P ∪ S) T).card := by
  have eq : fresh k P (S ∪ T) = fresh k P S ∪ fresh k (P ∪ S) T := by
    ext i
    simp only [fresh,mem_filter,mem_univ,true_and,mem_union]
    tauto
  rw [eq,card_union_of_disjoint]
  simp only [Finset.disjoint_left,fresh,mem_filter,mem_univ,true_and,mem_union]
  tauto

def Feasible (m levels rounds queries : ℕ) : Prop :=
    ∃ L : List ℕ, L.length = rounds ∧ L.sum = levels ∧ (L.map (cost m)).sum ≤ queries

theorem adversary (t : QueryTree (space h p) (Path m h)) (P : Finset (Vertex m h))
    (w : Input m h) :
    ∃ x : space h p, (∀ v ∈ P, x v = w v) ∧ ∀ k, follows x k →
      Feasible m (fresh k P (t.queried x)).card (t.rounds x) (t.queries x) := by
  induction t generalizing P w with
  | output b =>
    refine ⟨w,fun _ _ => rfl,fun k _ => ⟨[],rfl,?_,le_rfl⟩⟩
    simp [fresh,QueryTree.queried]
  | read S next ih =>
    let U : Finset (Vertex m h) := S
    obtain ⟨y,hy⟩ := good_exists (U \ P)
    let w' := P.piecewise w y
    let b : ∀ j : S, (space h p).Value j := fun j => w' j.val
    obtain ⟨x,hx,rest⟩ := ih b (P ∪ U) w'
    refine ⟨x, fun v hv => ?_, fun k hk => ?_⟩
    · rw [hx v (mem_union_left _ hv)]
      simp [w',hv]
    have eq : S.restrict x = b := funext fun j => hx _ (mem_union_right _ j.property)
    have step : cost m (fresh k P U).card ≤ U.card := by
      apply le_trans _ (card_le_card (sdiff_subset (s:=U) (t:=P)))
      apply price _ hy k
      · intro i hi
        have hh := (mem_filter.mp hi).2
        have mem := mem_sdiff.mpr (And.intro hh.2 hh.1)
        exact ⟨mem,mem,filter_subset _ _⟩
      · intro i hi
        obtain ⟨_,np,ins⟩ := mem_filter.mp hi
        have he := hx _ (mem_union_right _ ins)
        rw [hk i] at he
        simpa [w',np] using he.symm
    obtain ⟨L,len,sum,q⟩ := rest k hk
    rw [QueryTree.queried,QueryTree.rounds,QueryTree.queries,eq,pieces]
    exact ⟨(fresh k P U).card :: L, by simp [len, Nat.add_comm], by rw [List.sum_cons,sum],
      by simpa using Nat.add_le_add step q⟩

theorem lower (hm : 2 ≤ m) {t : QueryTree (space h p) (Path m h)}
    (sep : t.Separates (mark p) (mark p)) :
    ∃ x : space h p, Feasible m h (t.rounds x) (t.queries x) := by
  obtain ⟨x,_,adv⟩ := adversary t ∅ (fun _ => 0)
  obtain ⟨k,hk⟩ := path_exists x
  have hit := all_seen hm sep x hk
  have eq : fresh k ∅ (t.queried x) = univ := by ext i; simp [fresh,hit]
  exact ⟨x, by simpa [eq] using adv k hk⟩

#print axioms mark_ne
#print axioms reads_path
#print axioms certificates
#print axioms degree
#print axioms disjoint
#print axioms all_seen
#print axioms pieces
#print axioms adversary
#print axioms lower
end Round140
end
