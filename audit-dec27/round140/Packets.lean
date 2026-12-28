import Balanced

/-! Realizing the exact query/round profile with the source QueryTree. -/
noncomputable section
namespace Round140
open Finset AaronsonAmbainis Classical
variable {m h : ℕ} [NeZero m] {p : Law (Fin m)}

def prefixEq (s : ℕ) (k w : Path m h) := ∀ i : Fin h, i.val < s → k i = w i

def Covers (s d : ℕ) (w : Path m h) (S : Finset (Vertex m h)) :=
  ∀ k, prefixEq s k w → ∀ i : Fin h, s ≤ i.val → i.val < s+d → node k i ∈ S

theorem packet (s d : ℕ) (w : Path m h) (len : s+d ≤ h) :
    ∃ S : Finset (Vertex m h), S.card ≤ cost m d ∧ Covers s d w S := by
  induction d generalizing s w with
  | zero =>
    exact ⟨∅,le_rfl,fun _ _ _ hi hj => by omega⟩
  | succ d ih =>
    let i : Fin h := ⟨s, by omega⟩
    choose T size cover using fun b : Fin m =>
      ih (s+1) (Function.update w i b) (by omega)
    refine ⟨insert (node w i) (univ.biUnion T),?_,?_⟩
    · have b := (card_biUnion_le (s:=univ) (t:=T)).trans
        (sum_le_sum (fun j _ => size j))
      have c : (univ.biUnion T).card ≤ m * cost m d := by simpa using b
      have a := card_insert_le (node w i) (univ.biUnion T)
      rw [cost]
      omega
    intro k hk j lo hi
    rcases lo.eq_or_lt with e|e
    · have eq : i = j := Fin.ext e
      subst j
      exact mem_insert.mpr (Or.inl (node_congr i hk))
    apply mem_insert.mpr
    right
    apply mem_biUnion.mpr
    refine ⟨k i,mem_univ _,cover (k i) k ?_ j e (by omega)⟩
    intro a ha
    by_cases eq : a = i
    · simp [eq]
    · have ne : a.val ≠ s := fun he => eq (Fin.ext he)
      rw [Function.update_of_ne eq]
      exact hk a (by omega)

theorem agree_extend {s d : ℕ} {w k l : Path m h} {S : Finset (Vertex m h)}
    (cover : Covers s d w S) (hk : prefixEq s k w) (hl : prefixEq s l w)
    {x y : Input m h} (xk : follows x k) (yl : follows y l) (same : ∀ v ∈ S, x v = y v) :
    prefixEq (s+d) k l := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    rcases Nat.lt_or_ge i.val s with e|e
    · exact (hk i e).trans (hl i e).symm
    rw [← xk i, ← yl i, same _ (cover k hk i e hi),
      node_congr (k:=k) (l:=l) i (fun j hj => ih j hj (Nat.lt_trans hj hi))]

theorem packets (L : List ℕ) (s : ℕ) (w : Path m h) (len : s + L.sum = h) :
    ∃ t : QueryTree (space h p) (Path m h),
      (∀ x, t.queries x ≤ (L.map (cost m)).sum ∧ t.rounds x ≤ L.length) ∧
      ∀ x k, follows x k → prefixEq s k w → t.eval x = k := by
  induction L generalizing s w with
  | nil =>
    simp only [List.sum_nil,Nat.add_zero] at len
    refine ⟨.output w,fun _ => ⟨le_rfl,le_rfl⟩,fun _ k _ hk => ?_⟩
    exact funext fun i => (hk i (len ▸ i.isLt)).symm
  | cons d L ih =>
    rw [List.sum_cons,← Nat.add_assoc] at len
    obtain ⟨S,size,cover⟩ := packet s d w (by omega)
    have step (b : ∀ j : S, (space h p).Value j) :
        ∃ l : Path m h, ∀ (x : space h p) k, follows x k → prefixEq s k w →
          S.restrict x = b → prefixEq (s+d) k l := by
      by_cases hit : ∃ (y : space h p) (l : Path m h), follows y l ∧ prefixEq s l w ∧ S.restrict y = b
      · obtain ⟨y,l,yl,hl,hy⟩ := hit
        refine ⟨l,fun x k xk hk hx => agree_extend cover hk hl xk yl ?_⟩
        exact fun v hv => congrFun (hx.trans hy.symm) ⟨v,hv⟩
      · exact ⟨w,fun x k xk hk hx => (hit ⟨x,k,xk,hk,hx⟩).elim⟩
    choose l ext using step
    choose next bound result using fun b => ih (s+d) (l b) len
    refine ⟨.read S next,fun x => ?_, fun x k xk hk => ?_⟩
    · obtain ⟨q,r⟩ := bound (S.restrict x) x
      rw [QueryTree.queries,QueryTree.rounds,List.map_cons,List.sum_cons,List.length_cons]
      exact ⟨Nat.add_le_add size q,by omega⟩
    · exact result _ _ _ xk (ext _ _ k xk hk rfl)

theorem same_eval {Ω : ProductSpace} {K : Type} (t : QueryTree Ω K) (x z : Ω)
    (hz : z ∈ t.leaf x) : t.eval x = t.eval z := by
  induction t with
  | output k => rfl
  | read S next ih =>
    have eq : S.restrict z = S.restrict x :=
      funext fun i => hz _ (mem_union_left _ i.property)
    rw [QueryTree.eval,QueryTree.eval,eq]
    exact ih _ (fun j hj => hz _ (mem_union_right _ hj))

theorem achievable (p : Law (Fin m)) (h r : ℕ) (hr : 0 < r) :
    ∃ t : QueryTree (space h p) (Path m h), t.Separates (mark p) (mark p) ∧
      ∀ x, t.queries x ≤ optimum m h r ∧ t.rounds x ≤ r := by
  obtain ⟨L,len,sum,q⟩ := schedule m h r hr
  obtain ⟨t,bound,result⟩ := packets (p:=p) (h:=h) L 0 (fun _ => 0) (by omega)
  refine ⟨t,?_,fun x => ⟨(bound x).1.trans q,(bound x).2.trans len.le⟩⟩
  rintro x k ⟨z,hz,hk⟩ _
  exact (same_eval t x z hz).trans (result z k ((mark_ne _ _ _).mp hk) (by simp [prefixEq]))

theorem exact_profile (hm : 2 ≤ m) (p : Law (Fin m)) (h r q : ℕ) (hr : 0 < r) :
    (∃ t : QueryTree (space h p) (Path m h), t.Separates (mark p) (mark p) ∧
      ∀ x, t.queries x ≤ q ∧ t.rounds x ≤ r) ↔ optimum m h r ≤ q := by
  constructor
  · rintro ⟨t,sep,lim⟩
    obtain ⟨x,hx⟩ := pointer_cost hm sep hr (fun x => (lim x).2)
    exact hx.trans (lim x).1
  · intro le
    obtain ⟨t,sep,bound⟩ := achievable p h r hr
    exact ⟨t,sep,fun x => ⟨(bound x).1.trans le,(bound x).2⟩⟩

#print axioms packet
#print axioms agree_extend
#print axioms packets
#print axioms same_eval
#print axioms achievable
#print axioms exact_profile
end Round140
end
