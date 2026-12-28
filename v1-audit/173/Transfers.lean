-- Append after the pinned source fragments selected by assemble.py.
namespace DepthHierarchy.Audit93
open ProofSystems Lift
variable {A B C : ThreeCNF} {q K : ℕ}

/-- Clause numbers can coalesce, but every position and sign must survive. -/
structure Hom (A B : ThreeCNF) where
  v : A.Var → B.Var
  c : A.Clause → B.Clause
  ok : ∀ i j, (v (A.lit i j).1, (A.lit i j).2) = B.lit (c i) j

def Hom.comp (g : Hom B C) (f : Hom A B) : Hom A C where
  v := g.v ∘ f.v
  c := g.c ∘ f.c
  ok i j := (congrArg (fun p : B.Var × Bool => (g.v p.1,p.2)) (f.ok i j)).trans (g.ok _ _)

def both (A B : ThreeCNF) := Nonempty (Hom A B) ∧ Nonempty (Hom B A)

def Hom.ch (f : Hom A B) : Chain A → Chain B
  | .toVar y => .toVar (f.v y)
  | .toClause i j => .toClause (f.c i) j

def Hom.tab (f : Hom A B) : Table A q → Table B q
  | .root => .root
  | .ofVar y => .ofVar (f.v y)
  | .ofClause i => .ofClause (f.c i)
  | .inner ch i => .inner (f.ch ch) i

theorem Hom.atTable (f : Hom A B) (ch : Chain A) (i : Fin (q+1)) :
    f.tab (ch.table i) = (f.ch ch).table i := by
  unfold Chain.table
  split
  · cases ch with
    | toVar => rfl
    | toClause c j => exact congrArg (Table.ofVar (q := q) ∘ Prod.fst) (f.ok c j)
  · split
    · cases ch <;> rfl
    · rfl

def Hom.varMap (f : Hom A B) : Lift.Var A q K → Lift.Var B q K
  | .color X r w => .color (f.tab X) r w
  | .value y r => .value (f.v y) r
  | .carried c j i r => .carried (f.c c) j i r
  | .matched a i r s => .matched (f.ch a) i r s
  | .aux a i b r s => .aux (f.ch a) i b r s

def Hom.cls (f : Hom A B) : Lift.Clause A q K → Lift.Clause B q K
  | .root r w => .root r w
  | .somePartner a i b r s => .somePartner (f.ch a) i b r s
  | .onePartner a i b r s t h => .onePartner (f.ch a) i b r s t h
  | .sameColor a i r s w b => .sameColor (f.ch a) i r s w b
  | .sameValue c j i r s b => .sameValue (f.c c) j i r s b
  | .row c r => .row (f.c c) r

def Hom.sign (f : Hom A B) (l : Literal (Lift.Var A q K)) : Literal (Lift.Var B q K) :=
  (f.varMap l.1,l.2)

theorem Hom.onValue (f : Hom A B) (c : A.Clause) (j : Fin 3)
    (i : Fin (q+1)) (r : Fin K) (b : Bool) :
    f.sign (holds c j i r b) = holds (f.c c) j i r b := by
  refine Fin.cases ?_ (fun _ => ?_) i
  · exact congrArg (fun p : B.Var × Bool =>
      (Lift.Var.value (q := q) (τ := B) p.1 r, p.2 == b)) (f.ok c j)
  · rfl

theorem Hom.onClause (f : Hom A B) (c : Lift.Clause A q K) (j : Fin 3) :
    f.sign (Lift.lit c j) = Lift.lit (f.cls c) j := by
  cases c with
  | root => rfl
  | somePartner ch i b r piece => cases b <;> cases piece <;> fin_cases j <;> rfl
  | onePartner ch i b r s t ne => cases b <;> fin_cases j <;> rfl
  | sameColor ch i r s w b =>
    fin_cases j
    · rfl
    · exact congrArg (fun X => (Lift.Var.color X r w,!b)) (f.atTable ch i.castSucc)
    · exact congrArg (fun X => (Lift.Var.color X s w,b)) (f.atTable ch i.succ)
  | sameValue c l i r s b =>
    fin_cases j
    · rfl
    · exact f.onValue c l i.castSucc r (!b)
    · exact f.onValue c l i.succ s b
  | row c r => exact f.onValue c j (Fin.last q) r true

def Hom.up (f : Hom A B) (q M : ℕ) : Hom (lift q M A) (lift q M B) :=
  ⟨f.varMap, f.cls, f.onClause⟩

/-- Remove precisely the two endpoint tags of inner tables. -/
def live : Table A q → Prop
  | .inner _ i => 0 < i.val ∧ i.val < q
  | _ => True

def keep : Lift.Var A q K → Prop
  | .color X _ _ => live X
  | _ => True

theorem actual (a : Chain A) (i : Fin (q+1)) : live (a.table i) := by
  unfold Chain.table
  split
  · cases a <;> exact True.intro
  · split
    · cases a <;> exact True.intro
    · change 0 < i.val ∧ i.val < q
      omega

theorem keptValue (c : A.Clause) (j : Fin 3) (i : Fin (q+1)) (r : Fin K) (b : Bool) :
    keep (holds c j i r b).1 := by
  refine Fin.cases ?_ (fun _ => ?_) i <;> exact True.intro

theorem kept (c : Lift.Clause A q K) (j : Fin 3) : keep (Lift.lit c j).1 := by
  cases c with
  | root => exact True.intro
  | somePartner ch i b r piece => cases b <;> cases piece <;> fin_cases j <;> exact True.intro
  | onePartner ch i b r s t ne => cases b <;> fin_cases j <;> exact True.intro
  | sameColor ch i r s w b =>
    fin_cases j
    · exact True.intro
    · exact actual ch i.castSucc
    · exact actual ch i.succ
  | sameValue c l i r s b =>
    fin_cases j
    · exact True.intro
    · exact keptValue c l i.castSucc r (!b)
    · exact keptValue c l i.succ s b
  | row c r => exact keptValue c j (Fin.last q) r true

def clean (q M : ℕ) (A : ThreeCNF) : ThreeCNF where
  Var := {v : Lift.Var A q (rows q M) // keep v}
  Clause := Lift.Clause A q (rows q M)
  lit c j := (⟨(Lift.lit c j).1, kept c j⟩, (Lift.lit c j).2)

def includeClean (q M : ℕ) (A : ThreeCNF) : Hom (clean q M A) (lift q M A) :=
  ⟨Subtype.val, id, fun _ _ => rfl⟩

noncomputable def dropExtra (q M : ℕ) (hq : 0 < q) (A : ThreeCNF) :
    Hom (lift q M A) (clean q M A) := by
  classical
  let fallback : {v : Lift.Var A q (rows q M) // keep v} :=
    ⟨.color .root ⟨0, Nat.succ_pos _⟩ ⟨0,hq⟩, True.intro⟩
  let go (v : Lift.Var A q (rows q M)) : {v : Lift.Var A q (rows q M) // keep v} :=
    if h : keep v then ⟨v,h⟩ else fallback
  refine ⟨go, id, fun c j => ?_⟩
  change (go (Lift.lit c j).1,(Lift.lit c j).2) = _
  unfold go
  rw [dif_pos (kept c j)]
  rfl

theorem nextBoth (h : both A B) (M : ℕ) (hq : 0 < q) :
    both (lift q M A) (clean q M B) := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := h
  exact ⟨⟨(dropExtra q M hq B).comp (f.up q M)⟩,⟨(g.up q M).comp (includeClean q M B)⟩⟩

def iterate (q M : ℕ) (A : ThreeCNF) : ℕ → ThreeCNF
  | 0 => A
  | d+1 => clean q M (iterate q M A d)

theorem allRounds (A : ThreeCNF) (q M d : ℕ) (hq : 0 < q) :
    both (liftTimes q M A d) (iterate q M A d) := by
  induction d with
  | zero =>
    let f : Hom A A := ⟨id,id,fun _ _ => rfl⟩
    exact ⟨⟨f⟩,⟨f⟩⟩
  | succ d ih => exact nextBoth ih M hq

def paper (d k n : ℕ) : ThreeCNF :=
  let h := 8*n
  let D := k*h
  clean k (2^14*k) (iterate (D*h) (2^14*D) (OP (D*h)) d)

theorem named (d k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    both (separating d k n) (paper d k n) :=
  nextBoth (allRounds _ _ _ d (by positivity)) _ hk

#print axioms Hom.onClause
#print axioms kept
#print axioms allRounds
#print axioms named
end DepthHierarchy.Audit93

namespace DepthHierarchy.Audit93
open ProofSystems LK
variable {A B : ThreeCNF}

theorem onInput (f : Hom A B) (C : ProofSystems.Clause A.Var) (hc : C ∈ A.toCNF) :
    (C.map fun l => (f.v l.1,l.2)) ∈ B.toCNF := by
  obtain ⟨c,rfl⟩ := ThreeCNF.mem_toCNF.1 hc
  simp only [ThreeCNF.clause,List.map_cons,List.map_nil,f.ok]
  exact ThreeCNF.clause_mem (τ := B) (f.c c)

theorem renameDepth {V W : Type} (f : V → W) {d : ℕ} {φ : Formula V} (h : Depth d φ) :
    Depth d (Upper.rename f φ) := by
  induction h with
  | lit l => rw [Upper.rename]; exact .lit _
  | or _ ih => rw [Upper.rename]; exact .or (List.forall_mem_map.2 ih)
  | and _ ih => rw [Upper.rename]; exact .and (List.forall_mem_map.2 ih)

def admits (A : ThreeCNF) (allowed : Formula A.Var → Prop) (s : ℕ) : Prop :=
  ∃ lines, Refutation allowed A.toCNF lines ∧ LK.size lines = s

theorem transfer (f : Hom A B) {U : Formula A.Var → Prop} {V : Formula B.Var → Prop}
    (move : ∀ φ, U φ → V (Upper.rename f.v φ)) (s : ℕ) :
    admits A U s → admits B V s := by
  rintro ⟨lines,h,rfl⟩
  refine ⟨lines.map (List.map (Upper.rename f.v)), ⟨?_, List.mem_map.2 ⟨[], h.empty, rfl⟩, ?_⟩, ?_⟩
  · exact h.derivation.map _ fun _ _ rule => ⟨_, Upper.infers_rename f.v (onInput f) rule, fun _ => id⟩
  · exact List.forall_mem_map.2 fun Γ hΓ => List.forall_mem_map.2 fun φ hφ => move φ (h.allowed Γ hΓ φ hφ)
  · have same : ∀ Γ : Line A.Var, Line.size (Γ.map (Upper.rename f.v)) = Line.size Γ := by
      simp [Line.size, Function.comp_def, Upper.size_rename]
    simp only [LK.size, List.map_map, Function.comp_def, same]

theorem exactSizes (d k n : ℕ) (hk : 0 < k) (hn : 0 < n) (depth width s : ℕ) :
    (admits (separating d k n) (Depth depth) s ↔ admits (paper d k n) (Depth depth) s) ∧
    (admits (separating d k n) (DepthFanIn depth width) s ↔
     admits (paper d k n) (DepthFanIn depth width) s) := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := named d k n hk hn
  exact ⟨⟨transfer f (fun _ h => renameDepth f.v h) s,transfer g (fun _ h => renameDepth g.v h) s⟩,
         ⟨transfer f (fun _ h => Upper.depthFanIn_rename f.v h) s,
          transfer g (fun _ h => Upper.depthFanIn_rename g.v h) s⟩⟩

#print axioms onInput
#print axioms transfer
#print axioms exactSizes
end DepthHierarchy.Audit93

namespace DepthHierarchy.Audit93
open ProofSystems LK
variable {A B : ThreeCNF} {d k S r : ℕ}

theorem pullAlong {V W : Type} {P : CNF V} {Q : CNF W}
    (f : V → W) (sends : ∀ C ∈ P, (C.map fun l => (f l.1,l.2)) ∈ Q)
    (h : Defensible Q d k S r) : Defensible P d k S r := by
  intro D budget shallow
  let F : Formula V → Formula W := Upper.rename f
  obtain ⟨T⟩ := h (D.map F) (by simpa using budget)
    (List.forall_mem_map.2 fun φ mem => Upper.depthFanIn_rename f (shallow φ mem))
  have neg (φ : Formula V) : F φ.neg = (F φ).neg := Upper.rename_neg f φ
  have disj (Θ : List (Formula V)) : F (.or Θ) = .or (Θ.map F) := by simp only [F, Upper.rename]
  have policy (Θ) (ok : Formula.or Θ ∈ D ∨ DepthFanIn 0 k (.or Θ)) :
      Formula.or (Θ.map F) ∈ D.map F ∨ DepthFanIn 0 k (.or (Θ.map F)) := by
    rw [← disj]
    exact ok.imp (fun e => List.mem_map_of_mem e) (Upper.depthFanIn_rename f)
  refine ⟨{
    Shows := fun X => ∃ Y, T.Shows Y ∧ X = F ⁻¹' Y
    start := ?_
    move := ?_
    one_value := ?_
    or_true := ?_
    or_false := ?_
    safe := ?_
  }⟩
  · obtain ⟨Y,hY⟩ := T.start
    exact ⟨_,Y,hY,rfl⟩
  · rintro _ ⟨Y,hY,rfl⟩ keep ask mem room
    obtain ⟨Z,hZ,kept,answers⟩ := T.move hY (keep.map F) (ask.map F)
      (List.forall_mem_map.2 mem) (by simpa using room)
    refine ⟨_,⟨Z,hZ,rfl⟩,fun _ m => kept _ (List.mem_map_of_mem m), fun φ m => ?_⟩
    change F φ ∈ Z ∨ F φ.neg ∈ Z
    rw [neg]
    exact answers _ (List.mem_map_of_mem m)
  · rintro _ φ ⟨Y,hY,rfl⟩ yes
    change F φ.neg ∉ Y
    rw [neg]
    exact T.one_value hY yes
  · rintro _ Θ ⟨Y,hY,rfl⟩ ok yes
    change F (.or Θ) ∈ Y at yes
    rw [disj] at yes
    obtain ⟨_,mem,truth⟩ := T.or_true hY (policy Θ ok) yes
    obtain ⟨φ,hφ,rfl⟩ := List.mem_map.1 mem
    exact ⟨φ,hφ,truth⟩
  · rintro _ Θ ⟨Y,hY,rfl⟩ ok no φ m
    change F (Formula.or Θ).neg ∈ Y at no
    rw [neg, disj] at no
    exact T.or_false hY (policy Θ ok) no _ (List.mem_map_of_mem m)
  · rintro _ C ⟨Y,hY,rfl⟩ mem
    obtain ⟨_,hit,safe⟩ := T.safe hY (sends C mem)
    obtain ⟨l,hl,rfl⟩ := List.mem_map.1 hit
    refine ⟨l,hl,?_⟩
    change F (Formula.lit l).neg ∉ Y
    rw [neg]
    simpa only [F, Upper.rename] using safe

theorem pulls (f : Hom A B) (h : Defensible B.toCNF d k S r) :
    Defensible A.toCNF d k S r := by
  exact pullAlong f.v (onInput f) h

theorem sameDefense (d k n : ℕ) (hk : 0 < k) (hn : 0 < n) (t b S r : ℕ) :
    Defensible (separating d k n).toCNF t b S r ↔ Defensible (paper d k n).toCNF t b S r := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := named d k n hk hn
  exact ⟨pulls g, pulls f⟩

#print axioms pulls
#print axioms sameDefense
end DepthHierarchy.Audit93

namespace DepthHierarchy.Audit93
open ProofSystems LK

theorem fromNumbered {τ : CNF ℕ} {c d k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (sep : Separates τ c d k n) :
    (∃ lines, Refutation (DepthFanIn d (k+1)) (paper d k n).toCNF lines ∧
      LK.size lines < τ.size ^ c) ∧
    Defensible (paper d k n).toCNF (d+1) k (2^n*2) (4*n) := by
  obtain ⟨name,ren⟩ := sep.named
  obtain ⟨⟨_⟩,⟨g⟩⟩ := named d k n hk hn
  constructor
  · letI : Nonempty (separating d k n).Var :=
      ⟨Lift.Var.color .root ⟨0,Nat.succ_pos _⟩ ⟨0,hk⟩⟩
    let back := Function.invFun name
    have inv : Function.LeftInverse back name := Function.leftInverse_invFun ren.injective
    have mapback : ∀ C ∈ τ, (C.map fun l => (back l.1,l.2)) ∈ (separating d k n).toCNF := by
      intro C m
      obtain ⟨i,rfl⟩ := (ren.mem_iff C).1 m
      simpa only [ThreeCNF.clause,List.map_cons,List.map_nil,inv _,Prod.mk.eta] using
        (ThreeCNF.clause_mem (τ := separating d k n) i)
    obtain ⟨L,R,short⟩ := sep.easy
    have proof : admits (separating d k n) (DepthFanIn d (k+1)) (LK.size L) := by
      refine ⟨L.map (List.map (Upper.rename back)), ⟨?_, List.mem_map.2 ⟨[], R.empty, rfl⟩, ?_⟩, ?_⟩
      · exact R.derivation.map _ fun _ _ rule => ⟨_, Upper.infers_rename back mapback rule, fun _ => id⟩
      · exact List.forall_mem_map.2 fun Γ m => List.forall_mem_map.2 fun φ e =>
          Upper.depthFanIn_rename back (R.allowed Γ m φ e)
      · have same : ∀ Γ : Line ℕ, Line.size (Γ.map (Upper.rename back)) = Line.size Γ := by
          simp [Line.size, Function.comp_def, Upper.size_rename]
        simp only [LK.size, List.map_map, Function.comp_def, same]
    obtain ⟨L',R',sz⟩ := (exactSizes d k n hk hn d (k+1) _).2.mp proof
    exact ⟨L',R',sz.trans_lt short⟩
  · apply pulls g
    refine pullAlong name ?_ sep.hard
    intro C m
    obtain ⟨i,rfl⟩ := ThreeCNF.mem_toCNF.1 m
    exact (ren.mem_iff _).2 ⟨i,rfl⟩

#print axioms fromNumbered
end DepthHierarchy.Audit93
