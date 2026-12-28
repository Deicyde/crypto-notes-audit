import Corner

namespace Audit166

variable {Q : Type} {M : Rel Q → Prop} {x y z : Rel Q} {p q : Q}
local infixl:70 " ◇ " => mul

theorem split_edge (h : x ◇ y = z) (a : z p q) : ∃ k, x p k ∧ y k q := by
  rw [←h] at a
  exact a

theorem join_edge (h : x ◇ y = z) {k : Q} (a : x p k) (b : y k q) : z p q := by
  rw [←h]
  exact ⟨k,a,b⟩

theorem loop_exists (fam : Family M) {e : Rel Q} (me : M e) (id : idem e) :
    ∃ p, e p p := by
  obtain ⟨a,b,h⟩ := fam.live e me
  obtain ⟨p,ap,pb⟩ := split_edge id h
  obtain ⟨q,aq,qp⟩ := split_edge id ap
  have eq := fam.unique e e me me a q p b aq (join_edge id qp pb) ap pb
  exact ⟨p,eq ▸ qp⟩

/-- There is a fixed loop p such that every element of the corner reaches
    exactly one loop from p. There may be edges to other states. -/
theorem selector (fam : Family M) :
    ∃ e p, M e ∧ idem e ∧ e p p ∧ ∀ f, M f → below f e →
      ∃ q, f p q ∧ e q q ∧ ∀ r, f p r → e r r → r = q := by
  obtain ⟨e,me,id,inv⟩ := corner fam
  obtain ⟨p,pp⟩ := loop_exists fam me id
  refine ⟨e,p,me,id,pp,?_⟩
  intro f mf fe
  obtain ⟨g,mg,ge,fg,gf⟩ := inv f mf fe
  obtain ⟨q,pq,qp⟩ := split_edge fg pp
  obtain ⟨s,ps,sq⟩ := split_edge fe.1 pq
  have hsq := fam.unique f g mf mg p s q p ps (join_edge ge.2 sq qp) pq qp
  refine ⟨q,pq,hsq ▸ sq,?_⟩
  intro r pr rr
  obtain ⟨t,rt,tr⟩ := split_edge gf rr
  have pt := join_edge fg pr rt
  have htp := fam.unique e f me mf p t p r pt tr pp pr
  exact fam.unique f g mf mg p r q p pr (htp ▸ rt) pq qp

/-- A word with internal relation a starts in the e-successors of p and ends
    in the e-predecessors of some e-loop. Valid words have a unique pair of
    cut states, even if the two occurrences of e have many edges. -/
def cuts (e a : Rel Q) (i j : Q) (p : Q) : Prop :=
  e p i ∧ a i j ∧ ∃ q, e j q ∧ e q q

theorem cut_selector (fam : Family M) (amb : Rel Q → Prop)
    (sub : ∀ e, M e → amb e)
    (prod : ∀ x y, amb x → amb y → amb (x ◇ y))
    (uniq : ∀ x y, amb x → amb y → ∀ p i j q, x p i → y i q → x p j → y j q → i = j) :
    ∃ e p, M e ∧ e p p ∧ ∀ a, amb a → M (e ◇ a ◇ e) →
      ∃ i j, cuts e a i j p ∧ ∀ u v, cuts e a u v p → u = i ∧ v = j := by
  obtain ⟨e,p,me,id,pp,sel⟩ := selector fam
  have ae := sub e me
  refine ⟨e,p,me,pp,?_⟩
  intro a aa live
  have le : below (e ◇ a ◇ e) e := by
    unfold idem at id
    constructor
    · rw [assoc _ e e,id]
    · rw [←assoc,←assoc,id]
  obtain ⟨q,⟨j,⟨i,pi,ij⟩,jq⟩,qq,un⟩ := sel _ live le
  refine ⟨i,j,⟨pi,ij,q,jq,qq⟩,?_⟩
  rintro u v ⟨pu,uv,r,vr,rr⟩
  have rq := un r ⟨v,⟨u,pu,uv⟩,vr⟩ rr
  subst r
  have vj := uniq _ e (prod e a ae aa) ae p v j q ⟨u,pu,uv⟩ vr ⟨i,pi,ij⟩ jq
  subst v
  exact ⟨uniq e a ae aa p u i j pu uv pi ij,rfl⟩

#print axioms split_edge
#print axioms join_edge
#print axioms loop_exists
#print axioms selector
#print axioms cut_selector

end Audit166
