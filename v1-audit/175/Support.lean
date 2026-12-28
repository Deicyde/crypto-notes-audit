/- Run via extract.py. The clauses, derivation and refutation types come from the pin. -/
namespace Support
open Finset ProofSystems ProofSystems.ParityResolution
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]

/-- A maximum-deficiency subfamily leaves a matching on the outside.
The representatives avoid all variables in the subfamily. -/
theorem core (t : I → Finset V)
    (fail : ¬ ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ t i) :
    ∃ K : Finset I, #(K.biUnion t) < #K ∧
      ∃ f : {i // i ∉ K} → V, Function.Injective f ∧
        ∀ i, f i ∈ t i.val ∧ f i ∉ K.biUnion t := by
  rw [← all_card_le_biUnion_card_iff_existsInjective'] at fail
  obtain ⟨J,hJ⟩ := not_forall.mp fail
  obtain ⟨K,_,best⟩ := exists_max_image (univ : Finset (Finset I))
    (fun U => #U - #(U.biUnion t)) univ_nonempty
  have more : #(K.biUnion t) < #K := by
    have := best J (mem_univ _)
    omega
  refine ⟨K,more,?_⟩
  let r (i : {i // i ∉ K}) := t i.val \ K.biUnion t
  suffices ∃ f, Function.Injective f ∧ ∀ i, f i ∈ r i by
    obtain ⟨f,inj,ok⟩ := this
    exact ⟨f,inj,fun i => mem_sdiff.mp (ok i)⟩
  rw [← all_card_le_biUnion_card_iff_existsInjective']
  intro s
  let U := s.image Subtype.val
  have outside : Disjoint K U := by
    rw [disjoint_left]
    intro i hi hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    exact a.property hi
  have size : #U = #s := card_image_of_injective _ Subtype.val_injective
  have diff : s.biUnion r = U.biUnion t \ K.biUnion t := by
    ext v
    simp only [U, image_biUnion,r,mem_biUnion,mem_sdiff]
    constructor
    · rintro ⟨i,h,yes,no⟩
      exact ⟨⟨i,h,yes⟩,no⟩
    · rintro ⟨⟨i,h,yes⟩,no⟩
      exact ⟨i,h,yes,no⟩
  have bound := best (K ∪ U) (mem_univ _)
  rw [card_union_of_disjoint outside, union_biUnion, size] at bound
  rw [diff]
  have a := card_union_add_card_inter (K.biUnion t) (U.biUnion t)
  have b := card_sdiff_add_card_inter (U.biUnion t) (K.biUnion t)
  rw [inter_comm] at b
  omega

def names (c : Clause V) : Finset V := (c.map Prod.fst).toFinset

/-- A matched variable can be set to satisfy its clause regardless of all
other bits. Only matched variables have to be fixed. -/
theorem force (C : I → Clause V) (f : I → V) (inj : Function.Injective f)
    (hits : ∀ i, f i ∈ names (C i)) :
    ∃ a : V → Bool, ∀ b : V → Bool, (∀ i, b (f i) = a (f i)) → ∀ i, (C i).Holds b := by
  classical
  have pick (i : I) : ∃ bit, (f i, bit) ∈ C i := by
    obtain ⟨⟨v,x⟩,h,e⟩ := List.mem_map.mp (List.mem_toFinset.mp (hits i))
    exact ⟨x, (show v = f i from e) ▸ h⟩
  choose val ok using pick
  let a (v : V) : Bool := decide (∃ i, f i = v ∧ val i = true)
  have agree (i : I) : a (f i) = val i := by
    simp [a,inj.eq_iff]
  exact ⟨a,fun b eq i => ⟨(f i,val i),ok i,(eq i).trans (agree i)⟩⟩

/-- The input need not be minimally unsatisfiable. -/
theorem isolate (C : I → Clause V) (bad : ¬ ∃ a, ∀ i, (C i).Holds a) :
    ∃ K : Finset I, #(K.biUnion fun i => names (C i)) < #K ∧
      ∃ a : V → Bool, ∀ b : V → Bool,
        (∀ v ∉ K.biUnion (fun i => names (C i)), b v = a v) →
        ∀ i ∉ K, (C i).Holds b := by
  have fail : ¬∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ names (C i) := by
    rintro ⟨f,inj,ok⟩
    obtain ⟨a,ha⟩ := force C f inj ok
    exact bad ⟨a,ha a (fun _ => rfl)⟩
  obtain ⟨K,small,f,inj,ok⟩ := core _ fail
  obtain ⟨a,ha⟩ := force (fun i => C i.val) f inj (fun i => (ok i).1)
  exact ⟨K,small,a,fun b eq i hi => ha b (fun j => eq _ (ok j).2) ⟨i,hi⟩⟩

def plug (T : Finset V) (a x : V → Bool) (v : V) : Bool :=
  if v ∈ T then x v else a v

def project (T : Finset V) (a : V → Bool) (C : LinearClause V) : LinearClause V :=
  C.map fun e => (e.1.filter (· ∈ T), e.2 ^^ parity a (e.1.filter (· ∉ T)))

theorem project_iff (T : Finset V) (a x : V → Bool) (C : LinearClause V) :
    (project T a C).Holds x ↔ C.Holds (plug T a x) := by
  have parity_eq (l : List V) :
      parity (plug T a x) l = (parity x (l.filter (· ∈ T)) ^^ parity a (l.filter (· ∉ T))) := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      rw [parity, ih]
      by_cases mem : v ∈ T <;> simp [parity, plug, mem, Bool.xor_assoc, Bool.xor_left_comm]
  have term (l : List V) (b : Bool) :
      parity x (l.filter (· ∈ T)) = (b ^^ parity a (l.filter (· ∉ T))) ↔
        parity (plug T a x) l = b := by
    rw [parity_eq]
    cases parity x (l.filter (· ∈ T)) <;> cases parity a (l.filter (· ∉ T)) <;> cases b <;> decide
  constructor
  · rintro ⟨e,hm,h⟩
    obtain ⟨⟨l,b⟩,hl,rfl⟩ := List.mem_map.mp hm
    exact ⟨(l,b),hl,(term l b).mp h⟩
  · rintro ⟨⟨l,b⟩,hl,h⟩
    exact ⟨_,List.mem_map_of_mem (a := (l,b)) hl,(term l b).mpr h⟩

theorem literal_iff (C : Clause V) (x : V → Bool) :
    C.toLinear.Holds x ↔ C.Holds x := by
  constructor
  · rintro ⟨e,hm,h⟩
    obtain ⟨⟨v,b⟩,hv,rfl⟩ := List.mem_map.mp hm
    exact ⟨(v,b),hv,by simpa [parity] using h⟩
  · rintro ⟨⟨v,b⟩,hv,h⟩
    exact ⟨([v],b),List.mem_map.mpr ⟨(v,b),hv,rfl⟩,by simpa [parity] using h⟩

theorem fixed (T : Finset V) (a : V → Bool) (C : Clause V) (inT : names C ⊆ T) :
    project T a C.toLinear = C.toLinear := by
  unfold project
  refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
  · rintro _ he
    obtain ⟨⟨v,b⟩,hv,rfl⟩ := List.mem_map.mp he
    have mem : v ∈ T := inT (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v,b),hv,rfl⟩))
    simp [mem,parity]

/-- Each projected initial clause is retained exactly or is true everywhere.
This suffices for the original semantic rule, including repeated premises. -/
theorem prune {Φ Ψ lines : List (LinearClause V)}
    (D : Derivation (Infers Φ) lines) (T : Finset V) (a : V → Bool)
    (axioms : ∀ C ∈ Φ, project T a C ∈ Ψ ∨ ∀ x, (project T a C).Holds x) :
    ∃ out, out.length ≤ lines.length ∧ Derivation (Infers Ψ) out ∧
      ∀ C ∈ lines, project T a C ∈ out ∨ ∀ x, (project T a C).Holds x := by
  induction D with
  | nil => exact ⟨[],le_rfl,.nil,by simp⟩
  | @cons earlier prem line _ rule sub ih =>
    obtain ⟨out,size,der,keep⟩ := ih
    by_cases h : ∀ x, (project T a line).Holds x
    · exact ⟨out,by simp; omega,der,List.forall_mem_cons.mpr ⟨.inr h,keep⟩⟩
    refine ⟨project T a line :: out,by simpa using size,?_,?_⟩
    · cases rule with
      | clause mem => exact der.cons (.clause ((axioms _ mem).resolve_right h)) (by simp)
      | @implied A B _ imp =>
        have rel (x) (hA : (project T a A).Holds x) (hB : (project T a B).Holds x) :
            (project T a line).Holds x :=
          (project_iff ..).mpr (imp _ ((project_iff ..).mp hA) ((project_iff ..).mp hB))
        have add {P Q : LinearClause V} (p : P ∈ out) (q : Q ∈ out)
            (r : ∀ x, P.Holds x → Q.Holds x → (project T a line).Holds x) :
            Derivation (Infers Ψ) (project T a line :: out) :=
          der.cons (.implied r) (by simpa using And.intro p q)
        rcases keep _ (sub (.head _)) with ha | ha <;>
          rcases keep _ (sub (.tail _ (.head _))) with hb | hb
        · exact add ha hb rel
        · exact add ha ha (fun x u _ => rel x u (hb x))
        · exact add hb hb (fun x u _ => rel x (ha x) u)
        · exact (h fun x => rel x (ha x) (hb x)).elim
    · rw [List.forall_mem_cons]
      exact ⟨.inl (.head _),fun c hc => (keep c hc).imp_left (List.mem_cons_of_mem _)⟩


variable {Φ : CNF V} {lines : List (LinearClause V)}

theorem weaken {P Q : List (LinearClause V)} (sub : P ⊆ Q)
    (h : Derivation (Infers P) lines) : Derivation (Infers Q) lines := by
  induction h with
  | nil => exact .nil
  | cons _ step inc ih =>
    cases step with
    | clause mem => exact ih.cons (.clause (sub mem)) inc
    | implied follows => exact ih.cons (.implied follows) inc

/-- Backwards selection with a finite set of pending lines. Repeated premises
need only one pending copy. No premise indices or terminal position assumed. -/
theorem trace (h : Derivation (Infers Φ.toLinear) lines)
    (g : Finset (LinearClause V)) (inLines : ∀ c ∈ g, c ∈ lines) :
    ∃ (U : CNF V) (out : List (LinearClause V)), U ⊆ Φ ∧ out.length ≤ lines.length ∧
      2*U.length ≤ lines.length + #g ∧ Derivation (Infers U.toLinear) out ∧
      ∀ c ∈ g, c ∈ out := by
  induction h generalizing g with
  | nil => exact ⟨[],[],by simp,le_rfl,by simp,.nil,inLines⟩
  | @cons earlier prem line _ step inc ih =>
    by_cases want : line ∈ g
    · have past (c) (hc : c ∈ g.erase line) : c ∈ earlier :=
        (List.mem_cons.mp (inLines c (mem_erase.mp hc).2)).resolve_left (mem_erase.mp hc).1
      have count := card_erase_add_one want
      cases step with
      | clause mem =>
        obtain ⟨C,inΦ,rfl⟩ := List.mem_map.mp mem
        obtain ⟨U,out,sub,size,le,der,keep⟩ := ih _ past
        have more : Derivation (Infers (CNF.toLinear (C :: U))) out :=
          weaken (by simp [CNF.toLinear]) der
        refine ⟨C :: U,C.toLinear :: out,List.cons_subset.mpr ⟨inΦ,sub⟩,by simpa using size,
                by simp only [List.length_cons]; omega,
                more.cons (.clause (by simp [CNF.toLinear])) (by simp),?_⟩
        intro c hc
        exact List.mem_cons.mpr ((eq_or_ne c C.toLinear).imp_right fun ne =>
          keep c (mem_erase.mpr ⟨ne,hc⟩))
      | @implied A B _ imp =>
        let old := g.erase line
        have inside (c) (hc : c ∈ insert A (insert B old)) : c ∈ earlier := by
          simp only [mem_insert] at hc
          rcases hc with rfl | rfl | hm
          · exact inc (.head _)
          · exact inc (.tail _ (.head _))
          · exact past c hm
        obtain ⟨U,out,sub,size,le,der,keep⟩ := ih _ inside
        have less : #(insert A (insert B old)) ≤ #(g.erase line) + 2 := by
          have := card_insert_le A (insert B old)
          have := card_insert_le B old
          unfold old at *
          omega
        have ma := keep A (by simp)
        have mb := keep B (by simp)
        refine ⟨U,line :: out,sub,by simpa using size,by simp only [List.length_cons]; omega,
          der.cons (.implied imp) (by simpa using And.intro ma mb),?_⟩
        intro c hc
        exact List.mem_cons.mpr ((eq_or_ne c line).imp_right fun ne =>
          keep c (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ne,hc⟩))))
    · obtain ⟨U,out,sub,size,le,der,keep⟩ := ih g fun c hc =>
        (List.mem_cons.mp (inLines c hc)).resolve_left fun eq => want (eq ▸ hc)
      exact ⟨U,out,sub,by simp only [List.length_cons]; omega,
        by simp only [List.length_cons]; omega,der,keep⟩

theorem unsat (h : Refutation Φ.toLinear lines) : ¬Φ.Satisfiable := by
  rintro ⟨x,hx⟩
  have all (D : Derivation (Infers Φ.toLinear) lines) : ∀ C ∈ lines, C.Holds x := by
    clear h
    induction D with
    | nil => simp
    | cons _ rule sub ih =>
      rw [List.forall_mem_cons]
      refine ⟨?_,ih⟩
      cases rule with
      | clause mem =>
        obtain ⟨C,hC,rfl⟩ := List.mem_map.mp mem
        exact (literal_iff _ _).mpr (hx _ hC)
      | implied follows => exact follows x (ih _ (sub (.head _))) (ih _ (sub (.tail _ (.head _))))
  simpa [LinearClause.Holds] using all h.1 [] h.2

/-- Retain a refutable subformula with fewer variables than half the line
budget. The new proof is no longer than the original. -/
theorem small_support (h : Refutation Φ.toLinear lines) :
    ∃ (T : Finset V) (U : CNF V) (out : List (LinearClause V)),
      U ⊆ Φ ∧ (∀ C ∈ U, names C ⊆ T) ∧ 2 * #T + 1 ≤ lines.length ∧
      out.length ≤ lines.length ∧ Refutation U.toLinear out := by
  obtain ⟨F,L,sub,size,count,der,keep⟩ := trace h.1 {[]} (by simpa using h.2)
  have no : ¬∃ x, ∀ i : Fin F.length, (F.get i).Holds x := by
    rintro ⟨x,hx⟩
    apply unsat (Φ := F) (lines := L) ⟨der,keep [] (by simp)⟩
    exact ⟨x,fun C hC => by
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hC
      exact hx i⟩
  obtain ⟨K,few,a,ok⟩ := isolate (fun i => F.get i) no
  let T := K.biUnion fun i => names (F.get i)
  let U : CNF V := F.filter (fun c => decide (names c ⊆ T))
  have ax (C) (hc : C ∈ F.toLinear) :
      project T a C ∈ U.toLinear ∨ ∀ x, (project T a C).Holds x := by
    obtain ⟨c,hin,rfl⟩ := List.mem_map.mp hc
    by_cases inside : names c ⊆ T
    · left
      rw [fixed _ _ _ inside]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hin,decide_eq_true inside⟩)
    · right
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hin
      have notK : i ∉ K := fun hi => inside (subset_biUnion_of_mem (fun j => names (F.get j)) hi)
      intro x
      rw [project_iff, literal_iff]
      exact ok (plug T a x) (fun v hv => if_neg hv) i notK
  obtain ⟨out,short,der',kept⟩ := prune der T a ax
  have small : 2 * #T + 1 ≤ lines.length := by
    have lim : #K ≤ F.length := by simpa using (card_le_univ K)
    change #T < #K at few
    rw [card_singleton] at count
    omega
  refine ⟨T,U,out,fun _ hC => sub (List.mem_filter.mp hC).1,
    fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2,small,short.trans size,der',?_⟩
  rcases kept [] (keep [] (by simp)) with present | impossible
  · exact present
  · simpa [LinearClause.Holds,project] using impossible a


def vars (A : CNF V) : Finset V := A.toFinset.biUnion names

theorem vars_mono {A B : CNF V} (le : A ⊆ B) : vars A ⊆ vars B := by
  intro v hv
  obtain ⟨C,hC,mem⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨C,List.mem_toFinset.mpr (le (List.mem_toFinset.mp hC)),mem⟩

theorem change (A : CNF V) (a b : V → Bool) (ha : A.Holds a)
    (same : ∀ v ∈ vars A, a v = b v) : A.Holds b := by
  intro C hc
  obtain ⟨lit,mem,val⟩ := ha C hc
  have inside : lit.1 ∈ vars A := mem_biUnion.mpr
    ⟨C,List.mem_toFinset.mpr hc,List.mem_toFinset.mpr (List.mem_map.mpr ⟨lit,mem,rfl⟩)⟩
  exact ⟨lit,mem,(same lit.1 inside).symm.trans val⟩

/-- Separate actual side solutions on a subset of the genuinely shared bits.
The two subformulas still have a short refutation. -/
theorem sides {A B : CNF V} (h : Refutation (CNF.toLinear (A ++ B)) lines) :
    ∃ (P Q : CNF V) (out : List (LinearClause V)), P ⊆ A ∧ Q ⊆ B ∧
      2 * #(vars P ∪ vars Q) + 1 ≤ lines.length ∧ out.length ≤ lines.length ∧
      Refutation (CNF.toLinear (P ++ Q)) out ∧
      vars P ∩ vars Q ⊆ vars A ∩ vars B ∧
      ∀ a b : V → Bool, A.Holds a → B.Holds b → ¬∀ v ∈ vars P ∩ vars Q, a v = b v := by
  obtain ⟨T,U,out,sub,inT,le,short,d⟩ := small_support h
  let P : CNF V := U.filter (· ∈ A)
  let Q : CNF V := U.filter (· ∈ B)
  have p : P ⊆ A := fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have q : Q ⊆ B := fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have cover : U ⊆ P ++ Q := by
    intro C hC
    rcases List.mem_append.mp (sub hC) with ha | hb
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hC,decide_eq_true ha⟩))
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hC,decide_eq_true hb⟩))
  have ref : Refutation (CNF.toLinear (P ++ Q)) out :=
    ⟨weaken (List.map_subset _ cover) d.1,d.2⟩
  have small : vars U ⊆ T :=
    biUnion_subset_iff_forall_subset.mpr fun C hc => inT C (List.mem_toFinset.mp hc)
  have subP : P ⊆ U := fun _ hC => (List.mem_filter.mp hC).1
  have subQ : Q ⊆ U := fun _ hC => (List.mem_filter.mp hC).1
  have bound := card_le_card ((union_subset (vars_mono subP) (vars_mono subQ)).trans small)
  refine ⟨P,Q,out,p,q,by omega,short,ref,inter_subset_inter (vars_mono p) (vars_mono q),?_⟩
  intro a b ha hb eq
  let both (v : V) := if v ∈ vars P then a v else b v
  have hp : P.Holds both := change P a both (fun c hc => ha c (p hc)) fun _ hv => (if_pos hv).symm
  have hq : Q.Holds both := by
    apply change Q b both (fun c hc => hb c (q hc))
    intro v hv
    by_cases mem : v ∈ vars P
    · exact (eq v (mem_inter.mpr ⟨mem,hv⟩)).symm.trans (if_pos mem).symm
    · exact (if_neg mem).symm
  exact unsat (Φ := P ++ Q) ref ⟨both,fun c hc => (List.mem_append.mp hc).elim (hp c) (hq c)⟩

#print axioms core
#print axioms force
#print axioms isolate
#print axioms project_iff
#print axioms fixed
#print axioms prune
#print axioms trace
#print axioms unsat
#print axioms small_support
#print axioms sides
end Support
