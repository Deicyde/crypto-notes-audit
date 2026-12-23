import DepthHierarchy.Main
import Shared.ProofSystems.Resolution.Basic

/-!
# How much extra depth depends on the Frege rules?

This is a companion to Frege.md. Main statements are in namespace DepthAudit.
The proofs use the definitions and results of Note 173 at commit
a9d52cd52f439085d5bcb306a8c318cd258878e9 of anthropics/crypto-notes.
The LK soundness and completeness block is from DepthHierarchy/Sanity.lean.
The scheme truth table and inference arguments adapt LowerBound/Frege.lean.
The flat translation adapts Simulation/Frege.lean with depth d + 1 throughout.
The upstream material is offered under CC0 1.0 or MIT.
-/

#print axioms DepthHierarchy.exists_separates
#print axioms DepthHierarchy.frege_separation
section

/-! ## LK at zero depth -/
namespace DepthHierarchy
open ProofSystems Complexity
variable {V : Type} {τ : CNF V}

namespace LK

def Formula.eval (x : V → Bool) : Formula V → Bool
  | .lit l => x l.1 == l.2
  | .or Θ => (Θ.map (eval x)).any id
  | .and Θ => (Θ.map (eval x)).all id

theorem Formula.eval_neg (x : V → Bool) (φ : Formula V) : φ.neg.eval x = !φ.eval x := by
  induction φ using Formula.induction with
  | lit l => rcases l with ⟨v, _ | _⟩ <;> simp [eval]
  | or Θ ih | and Θ ih =>
    rw [Bool.eq_iff_iff]
    simp [eval]
    grind

theorem Refutation.sound {Allowed lines} (R : Refutation Allowed τ lines) : ¬τ.Satisfiable := by
  rintro ⟨x, hx⟩
  suffices ∃ φ ∈ ([] : Line V), φ.eval x = true by simp at this
  refine R.derivation.forall_mem (P := fun Γ => ∃ φ ∈ Γ, Formula.eval x φ = true) (fun premises Γ step holds => ?_) _ R.empty
  cases step with
  | clause hC =>
    obtain ⟨l, hl, e⟩ := hx _ hC
    exact ⟨_, List.mem_map_of_mem hl, by simpa [Formula.eval] using e⟩
  | excludedMiddle y => simp [Formula.eval]
  | weaken sub => exact (holds _ (.head _)).imp fun _ h => ⟨sub h.1, h.2⟩
  | cut φ => simp [Formula.eval_neg] at holds; grind
  | or Γ hθ => simp [Formula.eval] at holds ⊢; grind
  | and Θ Γ => simp [Formula.eval] at holds ⊢; grind

/-- `LK_0` imitates resolution. -/
theorem of_resolution {lines} (R : Resolution.Refutation τ lines) : ∃ lines', Refutation (Depth 0) τ lines' := by
  let Flat (premises : List (Line V)) (Γ : Line V) := Infers τ premises Γ ∧ ∀ φ ∈ Γ, Depth 0 φ
  have infer {premises} {C : Clause V} (h : Infers τ premises (C.map .lit)) :
      (∀ p ∈ premises, Derivable Flat p) → Derivable Flat (C.map .lit) :=
    Derivable.infer ⟨h, List.forall_mem_map.2 fun l _ => .lit l⟩
  have weaken {A C : Clause V} (sub : A ⊆ C) (h : Derivable Flat (A.map .lit)) : Derivable Flat (C.map .lit) :=
    infer (.weaken (List.map_subset _ sub)) (List.forall_mem_singleton.2 h)
  obtain ⟨lines', derivation, empty⟩ := R.1.forall_mem (P := fun C => Derivable Flat (C.map .lit)) (by
    intro premises C step derived
    cases step with
    | clause hA sub => exact weaken sub (infer (.clause hA) (by simp))
    | weaken sub => exact weaken sub (derived _ (.head _))
    | resolve v hA hB =>
      exact infer (.cut (.lit (v, true)) _) (by
        simpa using And.intro (weaken hA (derived _ (by simp))) (weaken hB (derived _ (by simp))))) _ R.2
  exact ⟨lines', derivation.mono fun _ _ h => h.1, empty, derivation.forall_mem fun _ _ h _ => h.2⟩

/-- Every system between `LK_0` and the whole of LK is sound and complete. -/
theorem refutable_iff {Allowed : Formula V → Prop} (literals : ∀ l, Allowed (.lit l)) :
    (∃ lines, Refutation Allowed τ lines) ↔ ¬τ.Satisfiable := by
  refine ⟨fun ⟨_, R⟩ => R.sound, fun h => ?_⟩
  obtain ⟨_, R⟩ := Resolution.refutable_iff.2 h
  obtain ⟨lines, R⟩ := of_resolution R
  exact ⟨lines, R.mono fun _ h => by cases h; exact literals _⟩
end LK
end DepthHierarchy
end

section

/- A family of complete systems with an exact, adjustable cost in depth.
   The encoding works before and after pushing negations to the leaves. -/
namespace DepthAudit
open ProofSystems DepthHierarchy Frege Frege.Formula
local infixr:65 " ⋎ " => Formula.or
local prefix:max "∼" => Formula.not
abbrev Expr := Formula Nat

def tag (h : Nat) (A : Expr) : Expr := if h = 0 then A else .const false
def box (A B : Expr) : Expr := (∼(∼A ⋎ .const false)) ⋎ ∼(B ⋎ ∼B)

def pack : Nat → Expr → Expr
  | 0, A => A
  | h + 1, A => box (pack h A) (tag h A)

def strip : Nat → Expr → Expr
  | 0, A => A
  | h+1, .or (.not (.or (.not A) _)) _ => strip h A
  | _+1, A => A

@[simp] theorem strip_pack (h : Nat) (A : Expr) : strip h (pack h A) = A := by
  induction h with
  | zero => rfl
  | succ h ih => exact ih

@[simp] theorem eval_box (A B : Expr) (x : Nat → Bool) : (box A B).eval x = A.eval x := by
  simp [box,eval]

@[simp] theorem eval_pack (h : Nat) (A : Expr) (x : Nat → Bool) : (pack h A).eval x = A.eval x := by
  induction h <;> simp_all [pack]

@[simp] theorem subst_pack (h : Nat) (A : Expr) (s : Nat → Expr) : (pack h A).subst s = pack h (A.subst s) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have e : (tag h A).subst s = tag h (A.subst s) := by unfold tag;split <;> rfl
    simp only [pack,box,subst,ih,e]

@[simp] theorem over_pack (h : Nat) (A : Expr) : (pack h A).Over fregeBasis ↔ A.Over fregeBasis := by
  induction h with
  | zero => exact Iff.rfl
  | succ h ih =>
    simp only [pack,box,Over,ih]
    unfold tag
    split <;> simp [Over, fregeBasis]

@[simp] theorem pack_depth (h : Nat) (A : Expr) : (pack h A).depth = A.depth + 2*h := by
  induction h with
  | zero => exact (Nat.add_zero _).symm
  | succ h ih =>
    have e : (tag h A).depth ≤ A.depth := by unfold tag;split;exact Nat.le_refl _;exact Nat.zero_le _
    change max (max ((pack h A).depth+1) (0+1)+1)
      (max (if (tag h A).isOr then (tag h A).depth else (tag h A).depth+1) ((tag h A).depth+1) + 1) = _
    split <;> omega

/-- The wrapper contains both polarities. At least one starts a fresh layer. -/
theorem signs (A : Expr) (h : A.Over fregeBasis) :
    (A.pushNot false).depth = (A.pushNot true).depth ∧
    (A.pushNot false).isOr = (A.pushNot true).isAnd ∧
    (A.pushNot false).isAnd = (A.pushNot true).isOr := by
  induction A with
  | var => simp [pushNot, literal, depth, isOr, isAnd]
  | const => simp [pushNot, depth, isOr, isAnd]
  | not A ih =>
    obtain ⟨e,x,y⟩ := ih h.2
    exact ⟨e.symm,y.symm,x.symm⟩
  | or A B ia ib =>
    obtain ⟨e,x,y⟩ := ia h.2.1
    obtain ⟨f,u,v⟩ := ib h.2.2
    refine ⟨?_,rfl,rfl⟩
    change ((A.pushNot false).and (B.pushNot false)).depth = ((A.pushNot true).or (B.pushNot true)).depth
    simp only [depth, e, f, y, v]
  | and | imp => exact absurd h.1 (by decide)

theorem pack_alt (h : Nat) (A : Expr) (ok : A.Over fregeBasis) :
    (pack h A).alternations = A.alternations + 2*h := by
  have formula (X Y : Expr) (y : Y.Over fregeBasis) :
      (box X Y).alternations = max ((if (X.pushNot true).isAnd then X.alternations else X.alternations + 1) + 1)
        (Y.alternations + 2) := by
    obtain ⟨e, a, b⟩ := signs Y y
    have excl : (Y.pushNot true).isOr = true → (Y.pushNot true).isAnd = false := by
      cases Y.pushNot true <;> simp [isOr,isAnd]
    change max (max (if (X.pushNot true).isAnd then X.alternations else X.alternations + 1) 1 + 1)
      (((Y.pushNot false).and (Y.pushNot true)).depth + 1) = _
    simp only [depth,e,b,alternations]
    by_cases hy : (Y.pushNot true).isOr = true
    · simp only [hy,excl hy,Bool.false_eq_true,↓reduceIte];split <;> omega
    · rw [ite_eq_right hy];split <;> split <;> omega
  induction h with
  | zero => exact (Nat.add_zero _).symm
  | succ h ih =>
    have good : (tag h A).Over fregeBasis := by unfold tag;split;exact ok;exact .head _
    rw [pack,formula _ _ good,ih]
    cases h with
    | zero => simp only [tag,↓reduceIte]; split <;> omega
    | succ h =>
      have top : ((pack (h+1) A).pushNot true).isAnd = false := rfl
      have z : (tag (h+1) A).alternations = 0 := rfl
      simp only [top,z,Bool.false_eq_true,↓reduceIte];omega

theorem pack_length (h : Nat) (A : Expr) : (pack (h+1) A).size = 3*A.size+8+10*h := by
  induction h with
  | zero => simp only [pack,tag,↓reduceIte,box,size];omega
  | succ h ih =>
    rw [pack]
    have z : (tag (h+1) A).size = 1 := rfl
    simp only [box,size,z];omega

theorem pack_cost (h : Nat) (A : Expr) : (pack h A).size ≤ (10*h+1) * A.size := by
  cases h with
  | zero => simp [pack]
  | succ h =>
    rw [pack_length, Nat.add_mul,Nat.mul_assoc,Nat.succ_mul h A.size]
    have first := Nat.le_mul_of_pos_right h A.size_pos
    have second := A.size_pos
    omega

theorem sub_pack (h : Nat) (A : Expr) : A ∈ (pack h A).subformulas := by
  induction h with
  | zero => exact mem_subformulas_self _
  | succ h ih => simp [pack, box, subformulas, ih]

def enter (h : Nat) : Rule :=
  ⟨[.var 0], pack h (.var 0), fun x assumed => by simpa only [eval_pack] using assumed _ (.head _)⟩

def leave (h : Nat) : Rule :=
  ⟨[pack h (.var 0)], .var 0, fun x assumed => by simpa only [eval_pack] using assumed _ (.head _)⟩

def raiseRule (h : Nat) (r : Rule) : Rule :=
  ⟨r.premises.map (pack h), pack h r.conclusion, fun x assumed => by
    rw [eval_pack]
    exact r.sound _ fun B hB => by simpa only [eval_pack] using assumed _ (List.mem_map_of_mem hB)⟩

def raiseSystem (h : Nat) (F : System) : System := enter h :: leave h :: F.map (raiseRule h)

theorem in_step {h : Nat} {F : System} {H : Expr → Prop} (A : Expr) :
    (raiseSystem h F).Infers H [A] (pack h A) := by
  have i := System.Infers.rule (F := raiseSystem h F) (Hypothesis := H) (fun _ => A)
    (show enter h ∈ raiseSystem h F from .head _)
  simpa only [enter, subst_pack, List.map_cons, List.map_nil, subst] using i

theorem out_step {h : Nat} {F : System} {H : Expr → Prop} (A : Expr) :
    (raiseSystem h F).Infers H [pack h A] A := by
  have i := System.Infers.rule (F := raiseSystem h F) (Hypothesis := H) (fun _ => A)
    (show leave h ∈ raiseSystem h F from .tail _ (.head _))
  simpa only [leave, subst_pack, List.map_cons, List.map_nil, subst] using i

theorem pack_derivation {F : System} {H : Expr → Prop} {lines : List Expr}
    (h : Nat) (pr : Derivation (F.Infers H) lines) :
    ∃ out, Derivation ((raiseSystem h F).Infers H) out ∧
      (∀ A ∈ lines, A ∈ out ∧ pack h A ∈ out) ∧ proofSize out ≤ (10*h+2)*proofSize lines ∧
      ∀ X ∈ out, ∃ A ∈ lines, X = A ∨ X = pack h A := by
  induction pr with
  | nil => exact ⟨[],.nil,by simp,by simp [proofSize],by simp⟩
  | @cons old ps B _ step sub ih =>
    obtain ⟨out,p,seen,cost,kind⟩ := ih
    have choice : Derivation ((raiseSystem h F).Infers H) (pack h B::B::out) ∨
        Derivation ((raiseSystem h F).Infers H) (B::pack h B::out) := by
      cases step with
      | @hypothesis B v =>
        exact .inl (.cons (.cons p (.hypothesis v) (List.nil_subset _)) (in_step B) (by simp))
      | @rule r σ mem =>
        let T := r.conclusion.subst σ
        have mid := System.Infers.rule (F := raiseSystem h F) (Hypothesis := H) σ
          (show raiseRule h r ∈ raiseSystem h F from .tail _ (.tail _ (List.mem_map_of_mem mem)))
        simp only [raiseRule,subst_pack,List.map_map,Function.comp_def] at mid
        refine .inr (.cons (.cons p mid ?_) (out_step T) (by simp [T]))
        intro X x
        obtain ⟨Y,y,rfl⟩ := List.mem_map.1 x
        exact (seen _ (sub (List.mem_map_of_mem y))).2
    have large : proofSize (B::old) = B.size + proofSize old := rfl
    rw [large,Nat.mul_add]
    have le : (pack h B).size + B.size ≤ (10*h+2)*B.size := by
      rw [show 10*h+2 = (10*h+1)+1 from rfl,Nat.succ_mul]
      exact Nat.add_le_add_right (pack_cost ..) _
    have done {A C : Expr} (e : A = B ∧ C = pack h B ∨ C = B ∧ A = pack h B)
        (v : Derivation ((raiseSystem h F).Infers H) (A::C::out)) :
        ∃ w, Derivation ((raiseSystem h F).Infers H) w ∧
          (∀ X ∈ B::old, X ∈ w ∧ pack h X ∈ w) ∧ proofSize w ≤ (10*h+2)*B.size+(10*h+2)*proofSize old ∧
          ∀ X ∈ w, ∃ Y ∈ B::old, X = Y ∨ X = pack h Y := by
      refine ⟨A::C::out,v,?_,?_,?_⟩
      · intro X x
        rcases List.mem_cons.1 x with rfl | m
        · rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
        · exact ⟨.tail _ (.tail _ (seen X m).1),.tail _ (.tail _ (seen X m).2)⟩
      · change A.size+(C.size+proofSize out) ≤ _
        rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
      · intro X x
        rcases List.mem_cons.1 x with ea | m
        · exact ⟨B,.head _,by grind⟩
        rcases List.mem_cons.1 m with ec | m
        · exact ⟨B,.head _,by grind⟩
        · obtain ⟨Y,y,g⟩ := kind X m
          exact ⟨Y,.tail _ y,g⟩
    rcases choice with v|v
    · exact done (.inr ⟨rfl,rfl⟩) v
    · exact done (.inl ⟨rfl,rfl⟩) v

theorem raise_complete {F : System} (h : Nat) (good : F.Complete fregeBasis) :
    (raiseSystem h F).Complete fregeBasis := by
  refine ⟨good.not_mem, good.or_mem, ?_, ?_⟩
  · intro r hr
    simp only [raiseSystem,List.mem_cons,List.mem_map] at hr
    rcases hr with rfl | rfl | ⟨s, hs, rfl⟩
    · simp [enter, over_pack, Over]
    · simp [leave, over_pack, Over]
    · intro A ha
      rcases List.mem_cons.1 ha with rfl | m
      · exact (over_pack ..).2 (good.rules_over _ hs _ (.head _))
      · obtain ⟨B,hB,rfl⟩ := List.mem_map.1 m
        exact (over_pack ..).2 (good.rules_over _ hs _ (.tail _ hB))
  · intro Γ A ok entails
    obtain ⟨lines,pr,target,allowed⟩ := good.derives Γ A ok entails
    obtain ⟨out,p,mem,_,w⟩ := pack_derivation h pr
    refine ⟨out,p,(mem _ target).1,fun X hx => ?_⟩
    obtain ⟨B,hB,rfl|rfl⟩ := w _ hx
    · exact allowed _ hB
    · exact (over_pack ..).2 (allowed _ hB)

theorem raise_proof {F : System} {d : Nat} {τ : CNF Nat} {lines} (h : Nat) (R : FregeRefutation F d τ lines) :
    ∃ out, FregeRefutation (raiseSystem h F) (d+2*h) τ out ∧
    proofSize out ≤ (10*h+2)*proofSize lines := by
  obtain ⟨out,p,mem,n,w⟩ := pack_derivation h R.refutation.1
  refine ⟨out, ⟨⟨p,(mem _ R.refutation.2).1⟩,fun X hx => ?_,fun X hx => ?_⟩, n⟩
  · obtain ⟨B,hB,rfl|rfl⟩ := w _ hx
    · exact R.basis _ hB
    · exact (over_pack ..).2 (R.basis _ hB)
  · obtain ⟨B,hB,rfl|rfl⟩ := w _ hx
    · exact Nat.le_trans (R.depth _ hB) (Nat.le_add_right ..)
    · rw [pack_depth]; exact Nat.add_le_add_right (R.depth _ hB) _

end DepthAudit
end

section

namespace DepthAudit
open ProofSystems DepthHierarchy Frege Frege.Formula

/-! ## Depth measures -/
/-- A common statement for the syntactic and De Morgan depth conventions. -/
structure Measure where
  cost : Expr → Nat
  clause : ∀ {C A}, A.IsClause C → cost A ≤ 1
  more : ∀ h A, A.Over fregeBasis → cost (pack h A) = cost A + 2*h

def raw : Measure := ⟨depth, fun e => e.depth_le, fun h A _ => pack_depth h A⟩
def alt : Measure := ⟨alternations, fun e => Nat.le_trans (alternations_le_depth _) e.depth_le, pack_alt⟩

theorem more_complete {F G : System} (good : F.Complete fregeBasis) (includeF : F ⊆ G)
    (inside : ∀ r ∈ G, ∀ A ∈ r.conclusion :: r.premises, A.Over fregeBasis) : G.Complete fregeBasis := by
  refine ⟨good.not_mem,good.or_mem,inside,fun Γ A written entails => ?_⟩
  obtain ⟨l,p,m,b⟩ := good.derives Γ A written entails
  refine ⟨l,p.mono ?_,m,b⟩
  intro ps B inf
  cases inf with
  | hypothesis hh => exact .hypothesis hh
  | rule σ hr => exact .rule σ (includeF hr)

abbrev Hyp (τ : CNF Nat) (A : Expr) := ∃ C ∈ τ, A.IsClause C
abbrev Good (m : Measure) (d : Nat) (A : Expr) := A.Over fregeBasis ∧ m.cost A ≤ d

structure Limited (F : System) (m : Measure) (d : Nat) (τ : CNF Nat) (ls : List Expr) : Prop where
  proof : F.Refutation τ ls
  good : ∀ A ∈ ls, Good m d A

end DepthAudit
end

section

/- A finite set of rules that rearranges top-level disjunctions without
   introducing an implication around the whole line. -/
namespace DepthAudit
open ProofSystems DepthHierarchy Frege Frege.Formula Frege.Shoenfield
local infixr:65 " ⋎ " => Formula.or
local notation "Z" => (Formula.const false : Expr)
private abbrev t : Expr := .var 3

def rotations : System :=
  [rule [p] ((p ⋎ q) ⋎ Z),                                     -- 0
   rule [p ⋎ Z] p,                                             -- 1
   rule [(Z ⋎ p) ⋎ q] (p ⋎ q),                                 -- 2
   rule [(p ⋎ p) ⋎ q] (p ⋎ q),                                 -- 3
   rule [(p ⋎ (q ⋎ r)) ⋎ t] ((p ⋎ q) ⋎ (r ⋎ t)),               -- 4
   rule [(p ⋎ (q ⋎ r)) ⋎ t] ((p ⋎ r) ⋎ (q ⋎ t)),               -- 5
   rule [p ⋎ q ⋎ r] ((p ⋎ q) ⋎ r),                             -- 6
   rule [q ⋎ p ⋎ r] ((p ⋎ q) ⋎ r),                             -- 7
   rule [((p ⋎ q) ⋎ r) ⋎ t] ((p ⋎ r) ⋎ (q ⋎ t))]               -- 8

theorem rotations_over : ∀ f ∈ rotations, ∀ A ∈ f.conclusion :: f.premises, A.Over fregeBasis := by
  simp [rotations,rule,Over,fregeBasis,t]

structure Flat (d : Nat) (A : Expr) : Prop where
  «over» : A.Over fregeBasis
  bound : ∀ B ∈ A.disjuncts, B.depth ≤ d

variable {A B C R : Expr} {d s : Nat}
theorem Flat.join (a : Flat d A) (b : Flat d B) : Flat d (A ⋎ B) :=
  ⟨⟨by decide,a.over,b.over⟩,List.forall_mem_append.2 ⟨a.bound,b.bound⟩⟩

theorem Flat.sides (h : Flat d (A ⋎ B)) : Flat d A ∧ Flat d B :=
  ⟨⟨h.over.2.1,(List.forall_mem_append.1 h.bound).1⟩,⟨h.over.2.2,(List.forall_mem_append.1 h.bound).2⟩⟩

theorem Flat.w (a : Flat d A) (h : A.size ≤ s) : A.Within fregeBasis s (d+1) :=
  ⟨a.over,h,depth_le_of_disjuncts a.bound⟩

theorem flatZ : Flat d Z := ⟨by simp [Over,fregeBasis],by simp [disjuncts,depth]⟩

theorem Flat.of_cap (a : A.Over fregeBasis) (h : (if A.isOr then A.depth else A.depth+1) ≤ d+1) :
    Flat d A := by
  induction A with
  | or A B i j =>
    have e := Nat.max_le.1 (show max (if A.isOr then A.depth else A.depth+1)
      (if B.isOr then B.depth else B.depth+1) ≤ d+1 from h)
    exact (i a.2.1 e.1).join (j a.2.2 e.2)
  | imp => exact absurd a.1 (by decide)
  | _ => exact ⟨a,fun B b => by obtain rfl := List.mem_singleton.1 b; exact Nat.le_of_succ_le_succ h⟩

abbrev Walk (s d : Nat) (X Y : Expr) (n : Nat) :=
  rotations.Derives (Within fregeBasis s (d+1)) [X] Y n

private theorem step (i : Fin 9) (a b c r : Expr) {X Y : Expr}
    (ok : Y.Within fregeBasis s (d+1))
    (e : (rotations.get i).premises.map (.subst ([a,b,c].getD · r)) = [X])
    (f : (rotations.get i).conclusion.subst ([a,b,c].getD · r) = Y) :
    Walk s d X Y 1 := by
  unfold Walk
  rw [← e,← f]
  exact System.Derives.rule _ _ (List.get_mem ..) (f.symm ▸ ok)

private theorem drop_one (a : Flat d A) (b : Flat d B) (v : A ∈ B.disjuncts)
    (r : Flat d R) (cap : ((A ⋎ B) ⋎ R).size ≤ s) : Walk s d ((A ⋎ B) ⋎ R) (B ⋎ R) (2*B.size) := by
  induction B generalizing R with
  | or B C left right =>
    obtain ⟨b,c⟩ := b.sides
    have last := ((b.join c).join r).w (s := s) (by simp only [size] at *;omega)
    rcases List.mem_append.1 v with x | x
    · have len : ((A ⋎ B) ⋎ (C ⋎ R)).size ≤ s := by simp only [size] at *;omega
      have fst := step 4 A B C R (X := (A ⋎ (B ⋎ C)) ⋎ R) (((a.join b).join (c.join r)).w len) rfl rfl
      have mid := left b x (c.join r) len
      have fin := step 6 B C R Z (X := B ⋎ C ⋎ R) last rfl rfl
      exact ((fst.trans mid).trans fin).le (by simp only [size];omega)
    · have len : ((A ⋎ C) ⋎ (B ⋎ R)).size ≤ s := by simp only [size] at *;omega
      have fst := step 5 A B C R (X := (A ⋎ (B ⋎ C)) ⋎ R) (((a.join c).join (b.join r)).w len) rfl rfl
      have mid := right c x (b.join r) len
      have fin := step 7 B C R Z (X := C ⋎ B ⋎ R) last rfl rfl
      exact ((fst.trans mid).trans fin).le (by simp only [size];omega)
  | _ =>
    obtain rfl := List.mem_singleton.1 v
    have len := (a.join r).w (s := s) (by simp only [size] at *;omega)
    exact (step 3 _ R Z Z (X := _) len rfl rfl).le (by simp only [size]; omega)

private theorem erase_part (a : Flat d A) (b : Flat d B) (v : A.disjuncts ⊆ Z :: B.disjuncts)
    (r : Flat d R) (cap : ((A ⋎ B) ⋎ R).size ≤ s) :
    Walk s d ((A ⋎ B) ⋎ R) (B ⋎ R) (A.size*(2*B.size+2)) := by
  have atom {X R : Expr} (r : Flat d R) (a : Flat d X) (m : X ∈ Z :: B.disjuncts)
      (len : ((X ⋎ B) ⋎ R).size ≤ s) : Walk s d ((X ⋎ B) ⋎ R) (B ⋎ R) (X.size*(2*B.size+2)) := by
    have le := Nat.le_mul_of_pos_left (2*B.size+2) X.size_pos
    rcases List.mem_cons.1 m with rfl | x
    · have ok := (b.join r).w (s := s) (by simp only [size] at *;omega)
      exact (step 2 B R Z Z (X := (Z ⋎ B) ⋎ R) ok rfl rfl).le (by omega)
    · exact (drop_one a b x r len).le (by omega)
  induction A generalizing R with
  | or A C l u =>
    obtain ⟨a,c⟩ := a.sides
    obtain ⟨m,n⟩ := List.append_subset.1 v
    have l1 : ((A ⋎ B) ⋎ (C ⋎ R)).size ≤ s := by simp only [size] at *;omega
    have l2 : ((C ⋎ B) ⋎ R).size ≤ s := by simp only [size] at *;omega
    have first := step 8 A C B R (X := ((A ⋎ C) ⋎ B) ⋎ R) (((a.join b).join (c.join r)).w l1) rfl rfl
    have later := step 7 C B R Z (X := B ⋎ C ⋎ R) (((c.join b).join r).w l2) rfl rfl
    have one := l a m (c.join r) l1
    have two := u c n r l2
    exact (((first.trans one).trans later).trans two).le (by simp only [size,Nat.add_mul,Nat.one_mul];omega)
  | _ => exact atom r a (v (.head _)) cap

theorem rearrange (a : A.Within fregeBasis s (d+1)) (b : B.Within fregeBasis s (d+1))
    (top : B.isOr = true ∨ B = Z) (v : A.disjuncts ⊆ Z :: B.disjuncts) :
    Walk (2*s+3) d A B (s*(2*s+2)+2) := by
  have fb : Flat d B := by
    rcases top with h|rfl
    · exact .of_cap b.over (by rw [h]; exact b.depth_le)
    · exact flatZ
  have fa : Flat d A := by
    refine ⟨a.over, fun C c => ?_⟩
    rcases List.mem_cons.1 (v c) with rfl | m
    · exact Nat.zero_le _
    · exact fb.bound _ m
  have cap : ((A ⋎ B) ⋎ Z).size ≤ 2*s+3 := by
    have := a.size_le; have := b.size_le; simp only [size]; omega
  have f := step 0 A B Z Z (X := A) (((fa.join fb).join flatZ).w cap) rfl rfl
  have l := step 1 B Z Z Z (X := B ⋎ Z) (b.mono (s' := 2*s+3) (by omega) (Nat.le_refl _)) rfl rfl
  have m := erase_part fa fb v flatZ cap
  exact ((f.trans m).trans l).le (by
    have := Nat.mul_le_mul a.size_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 b.size_le) 2)
    omega)

end DepthAudit
end

section

namespace DepthAudit
open ProofSystems DepthHierarchy LK Defender

/-! ## Depth after pushing negations -/
theorem alt_not {A : Expr} (ok : A.Over fregeBasis) : A.not.alternations = A.alternations := (signs A ok).1

theorem sub_alt {A : Expr} (a : A.Over fregeBasis) {B : Expr} (m : B ∈ A.subformulas) :
    B.alternations ≤ A.alternations := by
  induction A with
  | var | const => obtain rfl := List.mem_singleton.1 m; exact Nat.le_refl _
  | and | imp => exact absurd a.1 (by decide)
  | not A ih =>
    rcases List.mem_cons.1 m with rfl | e
    · exact Nat.le_refl _
    · rw [alt_not a.2]; exact ih a.2 e
  | or A C i j =>
    rcases List.mem_cons.1 m with rfl | e
    · exact Nat.le_refl _
    have both : max A.alternations C.alternations ≤ (A.or C).alternations :=
      Frege.Formula.le_depth_or (A.pushNot true) (C.pushNot true)
    rcases List.mem_append.1 e with p | p
    · exact Nat.le_trans (i a.2.1 p) (Nat.max_le.1 both).1
    · exact Nat.le_trans (j a.2.2 p) (Nat.max_le.1 both).2

theorem shape {A : Expr} (a : A.Over fregeBasis) :
    ((A.pushNot true).isOr → ∃ ts, merge A = .or ts) ∧
    ((A.pushNot false).isOr → ∃ ts, merge A = .and ts) := by
  induction A with
  | var | const => simp [Frege.Formula.pushNot,Frege.Formula.literal,Frege.Formula.isOr]
  | and | imp => exact absurd a.1 (by decide)
  | not A ih =>
    obtain ⟨x,y⟩ := ih a.2
    constructor
    · intro e; obtain ⟨t,h⟩ := y e; simp [merge,h]
    · intro e; obtain ⟨t,h⟩ := x e; simp [merge,h]
  | or A B => exact ⟨fun _ => ⟨_,rfl⟩,nofun⟩

theorem merge_alt {A : Expr} (a : A.Over fregeBasis) {d : Nat} (bound : A.alternations ≤ d) :
    DepthFanIn d 1 (merge A) := by
  induction A generalizing d with
  | var v => exact .lit _
  | const => exact .bottomOr (ls := []) (Nat.zero_le _)
  | and | imp => exact absurd a.1 (by decide)
  | not A ih => rw [alt_not a.2] at bound; exact (ih a.2 bound).neg
  | or A B ia ib =>
    have positive : 0 < (A.or B).alternations := depth_pos (B := (A.pushNot true).or (B.pushNot true)) rfl
    obtain _|d := d
    · omega
    have side : ∀ X : Expr, X.Over fregeBasis → (∀ {d}, X.alternations ≤ d → DepthFanIn d 1 (merge X)) →
        (if (X.pushNot true).isOr then X.alternations else X.alternations + 1) ≤ d + 1 →
          ∀ θ ∈ members (merge X), DepthFanIn d 1 θ := by
      intro X ok ih small θ m
      split at small
      · rename_i e
        obtain ⟨ts,h⟩ := (shape ok).1 e
        have deep := ih small
        rw [h] at m deep
        exact deep.disjunct m
      · have low := ih (Nat.le_of_succ_le_succ small)
        generalize merge X = φ at low m
        cases φ with
        | or => exact low.of_or m
        | _ => cases List.mem_singleton.1 m; exact low
    change max (if (A.pushNot true).isOr then A.alternations else A.alternations + 1)
      (if (B.pushNot true).isOr then B.alternations else B.alternations + 1) ≤ d+1 at bound
    exact .or (List.forall_mem_append.2
      ⟨side A a.2.1 (ia a.2.1) (Nat.max_le.1 bound).1, side B a.2.2 (ib a.2.2) (Nat.max_le.1 bound).2⟩)

/-- Number of syntactically distinct binary OR gates, sharing across all lines. -/
def gates (ls : List Expr) := ((ls.flatMap Frege.Formula.subformulas).eraseDups.filter Frege.Formula.isOr)

def Admitted (D : List (LK.Formula Nat)) (φ : LK.Formula Nat) :=
  (φ ∈ D ∨ DepthFanIn 0 1 φ) ∨ ∃ ts, φ = .and ts

theorem covered {D : List (LK.Formula Nat)} {A : Expr} (a : A.Over fregeBasis)
    (v : ∀ X ∈ A.subformulas, X.isOr → merge X ∈ D) :
    Admitted D (merge A) ∧ Admitted D (merge A).neg := by
  induction A with
  | var => exact ⟨.inl (.inr (.lit _)), .inl (.inr (DepthFanIn.neg (.lit _)))⟩
  | const => exact ⟨.inl (.inr (.bottomOr (ls := []) (Nat.zero_le _))),.inr ⟨[],by simp [merge]⟩⟩
  | and | imp => exact absurd a.1 (by decide)
  | or B C =>
    exact ⟨.inl (.inl (v _ (.head _) rfl)), .inr ⟨_,by rw [merge,LK.Formula.neg_or]⟩⟩
  | not Y ih =>
    have p := ih a.2 fun X m => v X (.tail _ m)
    rw [merge,LK.Formula.neg_neg]
    exact p.symm

end DepthAudit
end

section

/- Eliminate a fixed number of outer layers using two fixed unary rules.
   Every intermediate formula is a subformula of a given line. -/
namespace DepthAudit
open ProofSystems DepthHierarchy Frege Frege.Formula
abbrev Binary (F : System) := ∀ f ∈ F, f.premises.length ≤ 2
def more : Rule :=
  ⟨[.var 0], box (.var 0) (.var 1), fun x assumed => by simpa only [eval_box] using assumed _ (.head _)⟩

def less : Rule :=
  ⟨[box (.var 0) (.var 1)], .var 0, fun x assumed => by simpa only [eval_box] using assumed _ (.head _)⟩

def bridge (F : System) : System := more :: less :: F

theorem bridge_complete {F : System} (ok : F.Complete fregeBasis) : (bridge F).Complete fregeBasis := by
  refine more_complete ok (fun {_} x => .tail _ (.tail _ x)) ?_
  intro f m
  rcases List.mem_cons.1 m with rfl | m
  · simp [more,box,Over,fregeBasis]
  rcases List.mem_cons.1 m with rfl | m
  · simp [less,box,Over,fregeBasis]
  · exact ok.rules_over _ m

abbrev Downward (P : Expr → Prop) := ∀ {X Y}, P X → Y ∈ X.subformulas → P Y

variable {P : Expr → Prop} {F : System} {X Y : Expr} {h : Nat} {Γ : List Expr}

theorem wrapper_moves (F : System) (down : Downward P) (ok : P (pack h X)) :
    (bridge F).Derives P [X] (pack h X) h ∧ (bridge F).Derives P [pack h X] X h := by
  induction h with
  | zero => exact ⟨.mem (.head _),.mem (.head _)⟩
  | succ h ih =>
    let A := pack h X
    let B := tag h X
    let σ : Nat → Expr := fun i => if i = 0 then A else B
    change P (box A B) at ok
    have sub : A ∈ (box A B).subformulas := by simp [box, subformulas, mem_subformulas_self]
    have small := down ok sub
    obtain ⟨a,b⟩ := ih small
    have into : (bridge F).Derives P [A] (box A B) 1 :=
      System.Derives.rule more σ (show more ∈ bridge F from .head _) ok
    have out : (bridge F).Derives P [box A B] A 1 :=
      System.Derives.rule less σ (show less ∈ bridge F from .tail _ (.head _)) small
    exact ⟨a.trans into,(out.trans b).le (by omega)⟩

def project (h : Nat) (A : Expr) : Expr :=
  if pack h (strip h A) = A then strip h A else A

@[simp] theorem project_pack (h) (A : Expr) : project h (pack h A) = A := by simp [project]

theorem projections (h : Nat) (F : System) (down : Downward P) (ok : P X) :
    (bridge F).Derives P [project h X] X h ∧ (bridge F).Derives P [X] (project h X) h := by
  unfold project
  split
  · rename_i e
    have full := wrapper_moves F down (h := h) (X := strip h X) (by rw [e];exact ok)
    rw [e] at full
    exact full
  · exact ⟨.mem (.head _),.mem (.head _)⟩

theorem project_low {m : Measure} (h : Nat) (basis : X.Over fregeBasis) (low : m.cost X ≤ 1) :
    project h X = X := by
  unfold project
  split
  · rename_i e
    have k := (over_pack ..).1 (e.symm ▸ basis : (pack h (strip h X)).Over fregeBasis)
    have big := m.more h _ k
    rw [e] at big
    have : h = 0 := by omega
    rw [this];rfl
  · rfl

abbrev Part (m : Measure) (d : Nat) (A B : Expr) := Good m d B ∧ B ∈ A.subformulas

variable {m : Measure} {d : Nat} {τ : CNF Nat}
abbrev MonotoneCost (m : Measure) :=
  ∀ {A B : Expr}, A.Over fregeBasis → B ∈ A.subformulas → m.cost B ≤ m.cost A

theorem down_parts (M : MonotoneCost m) : Downward (Part m d X) := by
  intro A B a b
  have g := Within.subformula (A := A) (basis := fregeBasis) (s := A.size) (d := A.depth)
    ⟨a.1.1,Nat.le_refl _,Nat.le_refl _⟩ b
  exact ⟨⟨g.over,Nat.le_trans (M a.1.1 b) a.1.2⟩,subformulas_subset a.2 b⟩

theorem inner (good : Good m (d+2*h) (pack h X)) : Good m d X := by
  have e := (over_pack ..).1 good.1
  exact ⟨e,Nat.le_of_add_le_add_right (by rw [← m.more h X e]; exact good.2)⟩

theorem project_step {ps : List Expr} (hd : 1 ≤ d) (M : MonotoneCost m)
    (step : (raiseSystem h F).Infers (Hyp τ) ps X) (ok : ∀ A ∈ X::ps, Good m (d+2*h) A) :
    (bridge F).Derives (Part m d X) (ps.map (project h)) (project h X) (max h 1) ∨
      Hyp τ (project h X) ∧ Part m d X (project h X) := by
  cases step with
  | @hypothesis A hyp =>
    obtain ⟨C,c,g⟩ := hyp
    have basis := (ok _ (.head _)).1
    rw [project_low (m := m) _ basis (m.clause g)]
    exact .inr ⟨⟨C,c,g⟩,⟨basis,Nat.le_trans (m.clause g) hd⟩,mem_subformulas_self _⟩
  | @rule r σ mem =>
    simp only [raiseSystem,List.mem_cons,List.mem_map] at mem
    rcases mem with rfl | rfl | ⟨s,u,rfl⟩
    · simp only [enter,List.map_cons,List.map_nil,subst_pack,subst,project_pack] at ok ⊢
      exact .inl ((projections h F (down_parts M)
        ⟨inner (ok _ (.head _)),sub_pack h (σ 0)⟩).1.le (Nat.le_max_left ..))
    · simp only [leave,List.map_cons,List.map_nil,subst_pack,subst,project_pack] at ok ⊢
      exact .inl ((projections h F (down_parts M)
        ⟨inner (ok _ (.tail _ (.head _))),mem_subformulas_self (σ 0)⟩).2.le (Nat.le_max_left ..))
    · simp only [raiseRule,List.map_map,Function.comp_def,subst_pack,project_pack] at ok ⊢
      exact .inl ((System.Derives.rule s σ (show s ∈ bridge F from .tail _ (.tail _ u))
        ⟨inner (ok _ (.head _)),sub_pack h _⟩).le (Nat.le_max_right ..))

/-- Charge each new line to its current source line, including its symbols. -/
theorem append_bounded {n : Nat} {H : Expr → Prop}
    (base : X.Over fregeBasis) (run : F.Derives (Part m d X) Γ Y n) (pr : Derivation (F.Infers H) Γ) :
    ∃ out, Derivation (F.Infers H) out ∧ Y::Γ ⊆ out ∧ out.length ≤ Γ.length+n ∧
       proofSize out ≤ proofSize Γ + n*X.size ∧ ∀ B ∈ out, B ∈ Γ ∨ Part m d X B := by
  induction run with
  | mem a => exact ⟨_,pr,List.cons_subset.2 ⟨a,List.Subset.refl _⟩,Nat.le_add_right ..,Nat.le_add_right ..,
      fun B b => .inl b⟩
  | @step Γ Y n r σ mem sub fresh _ ih =>
    obtain ⟨out,p,t,l,c,w⟩ := ih (pr.cons (.rule σ mem) sub)
    refine ⟨out,p,?_,?_,?_,?_⟩
    · intro B b; rcases List.mem_cons.1 b with rfl|z
      · exact t (.head _)
      · exact t (.tail _ (.tail _ z))
    · rw [List.length_cons] at l;omega
    · have s := Within.subformula (A := X) (basis := fregeBasis) (s := X.size) (d := X.depth)
        ⟨base,Nat.le_refl _,Nat.le_refl _⟩ fresh.2
      change proofSize out ≤ (r.conclusion.subst σ).size + proofSize Γ + n*X.size at c
      rw [Nat.succ_mul];have := s.size_le;omega
    · intro B b
      rcases w B b with z|z
      · rcases List.mem_cons.1 z with rfl|u
        · exact .inr fresh
        · exact .inl u
      · exact .inr z

theorem project_derivation {ls : List Expr} (hd : 1 ≤ d) (M : MonotoneCost m)
    (pr : Derivation ((raiseSystem h F).Infers (Hyp τ)) ls)
    (ok : ∀ X ∈ ls, Good m (d+2*h) X) :
    ∃ out, Derivation ((bridge F).Infers (Hyp τ)) out ∧ ls.map (project h) ⊆ out ∧
      proofSize out ≤ max h 1 * proofSize ls ∧ out.length ≤ max h 1 * ls.length ∧
      ∀ B ∈ out, Good m d B ∧ B ∈ ls.flatMap subformulas := by
  induction pr with
  | nil => exact ⟨[],.nil,by simp,by simp [proofSize],by simp,by simp⟩
  | @cons old ps B _ step sub ih =>
    obtain ⟨out,p,t,c,l,w⟩ := ih (fun _ m => ok _ (.tail _ m))
    have budget : ∃ new, Derivation ((bridge F).Infers (Hyp τ)) new ∧ project h B::out ⊆ new ∧
        new.length ≤ out.length + max h 1 ∧ proofSize new ≤ proofSize out + max h 1*B.size ∧
        ∀ Y ∈ new, Y ∈ out ∨ Part m d B Y := by
      rcases project_step hd M step (fun _ m => ok _ (List.cons_subset_cons B sub m)) with run | ⟨hyp,g⟩
      · have ready : ps.map (project h) ⊆ out := fun {_} x => t (List.map_subset _ sub x)
        exact append_bounded (ok B (.head _)).1 (run.weaken ready) p
      · refine ⟨project h B::out,p.cons (.hypothesis hyp) (List.nil_subset _),List.Subset.refl _,?_,?_,?_⟩
        · rw [List.length_cons];omega
        · have y := Within.subformula (A := B) (basis := fregeBasis) (s := B.size) (d := B.depth)
            ⟨(ok B (.head _)).1,Nat.le_refl _,Nat.le_refl _⟩ g.2
          have e := Nat.le_trans y.size_le (Nat.le_mul_of_pos_left B.size (Nat.le_max_right h 1))
          change (project h B).size+proofSize out ≤ _;omega
        · intro Y m;rcases List.mem_cons.1 m with rfl | a
          · exact .inr g
          · exact .inl a
    obtain ⟨new,n,u,len,cost,known⟩ := budget
    refine ⟨new,n,fun {_} y => u (List.cons_subset_cons _ t y), ?_, ?_, ?_⟩
    · change proofSize new ≤ max h 1 * (B.size + proofSize old)
      rw [Nat.mul_add];omega
    · rw [List.length_cons,Nat.mul_succ];omega
    · intro Y y
      rcases known Y y with z|z
      · exact ⟨(w _ z).1,List.mem_append_right _ (w _ z).2⟩
      · exact ⟨z.1,List.mem_append_left _ z.2⟩

theorem project_small {ls : List Expr} (hd : 1 ≤ d) (zero : m.cost (.const false) = 0)
    (M : MonotoneCost m) (R : Limited (raiseSystem h F) m (d+2*h) τ ls) :
    ∃ out, Limited (bridge F) m d τ out ∧ proofSize out ≤ max h 1 * proofSize ls ∧
      out.length ≤ max h 1 * ls.length ∧ out.flatMap subformulas ⊆ ls.flatMap subformulas := by
  obtain ⟨out,p,t,c,l,w⟩ := project_derivation hd M R.proof.1 R.good
  have target := t (List.mem_map_of_mem R.proof.2)
  rw [project_low (m := m) (X := .const false) h (.head _) (by rw [zero];decide)] at target
  refine ⟨out,⟨⟨p,target⟩,fun _ y => (w _ y).1⟩,c,l,?_⟩
  intro Y y
  obtain ⟨Z,z,v⟩ := List.mem_flatMap.1 y
  obtain ⟨X,x,u⟩ := List.mem_flatMap.1 (w _ z).2
  exact List.mem_flatMap.2 ⟨X,x,subformulas_subset u v⟩

end DepthAudit
end

section
namespace DepthAudit
open ProofSystems DepthHierarchy Frege

private def neverZero : Expr → Bool
  | .var _ | .const false => false
  | _ => true

private def startsOr : Expr → Bool
  | .or _ _ => true
  | _ => false

def hasGate (r : Frege.Rule) : Bool := neverZero r.conclusion || r.premises.any startsOr

private theorem no_bad {h : Nat} {X : Expr} (x : X.alternations ≤ 1)
    (bad : X = .const false ∨ X = pack h (.const false)) : X = .const false := by
  rcases bad with e | rfl
  · exact e
  rw [pack_alt h (.const false) (.head _)] at x
  have : h = 0 := by omega
  rw [this]
  rfl

private theorem detect {h : Nat} {X : Expr}
    (bad : pack h X = .const false ∨ pack h X = pack h (.const false)) : X = .const false := by
  rcases bad with e | e
  · cases h with
    | zero => exact e
    | succ h => cases e
  · simpa only [strip_pack] using congrArg (strip h) e

private theorem positive {X : Expr} (top : startsOr X) (σ : Nat → Expr) : 0 < (X.subst σ).alternations := by
  cases X with
  | or X Y => exact Defender.depth_pos (B := ((X.subst σ).pushNot true).or ((Y.subst σ).pushNot true)) rfl
  | _ => cases top

/-- At the boundary only depth-zero instances can be used inside the wrapper. -/
theorem cutoff {F : Frege.System} {h d : Nat} {τ : CNF Nat} {ls}
    (needed : ∀ r ∈ F, hasGate r) (hd : d ≤ 2*h) (L : Limited (raiseSystem h F) alt d τ ls) : [] ∈ τ := by
  let bad (B : Expr) := B = .const false ∨ B = pack h (.const false)
  have low {X : Expr} (m : pack h X ∈ ls) : X.alternations = 0 := by
    have basis := (over_pack ..).1 (L.good _ m).1
    have deep : (pack h X).alternations ≤ d := (L.good _ m).2
    rw [pack_alt h X basis] at deep
    omega
  apply L.proof.1.forall_mem_within (P := fun B => bad B → [] ∈ τ) _ _ L.proof.2 (.inl rfl)
  intro ps B step b sub prior m
  cases step with
  | @hypothesis B hyp =>
    obtain ⟨C,c,t⟩ := hyp
    have e := no_bad (Nat.le_trans (Formula.alternations_le_depth _) t.depth_le) m
    subst B
    rcases t with ⟨rfl,_⟩ | ok
    · exact c
    · obtain ⟨⟨v,w⟩,_,e⟩ := List.mem_map.1 ((ok _).1 (.head _))
      cases w <;> cases e
  | @rule r σ mem =>
    simp only [raiseSystem,List.mem_cons,List.mem_map] at mem
    rcases mem with rfl | rfl | ⟨s,u,rfl⟩
    · simp only [enter,subst_pack,Formula.subst] at m
      exact prior _ (.head _) (.inl (detect m))
    · simp only [leave,List.map_cons,List.map_nil,subst_pack,Formula.subst] at m sub prior
      have e := no_bad (Nat.le_trans (Nat.le_of_eq (low (sub (.head _)))) (Nat.zero_le 1)) m
      exact prior _ (.head _) (.inr (congrArg (pack h) e))
    · simp only [raiseRule,subst_pack] at m
      have e := detect m
      rcases Bool.or_eq_true _ _ |>.mp (needed _ u) with yes | yes
      · have done : ∀ A : Expr, neverZero A → A.subst σ ≠ .const false := by
          intro A y
          cases A with
          | var => cases y
          | const b => cases b with
            | false => cases y
            | true => intro x;cases x
          | _ => intro x;cases x
        exact False.elim (done _ yes e)
      · obtain ⟨Y,y,top⟩ := List.any_eq_true.1 yes
        have seen := sub (List.mem_map_of_mem (List.mem_map_of_mem y))
        rw [subst_pack] at seen
        exact False.elim (Nat.ne_of_gt (positive top σ) (low seen))

end DepthAudit
end

section
namespace DepthHierarchy.Defender
open ProofSystems LK
variable {U : Type} {Φ : CNF U} {𝒟 : Formula U → Prop} {r : Nat}
variable (A : Defender Φ 𝒟 r) {K : Set (Formula U)}

open Classical in
/-- The answers about the subformulas of a scheme `B`, under the substitution `σ`, obey the truth tables. -/
theorem scheme_table (hK : A.Shows K) (σ : ℕ → Frege.Formula U) (B : Frege.Formula ℕ) (basis : (B.subst σ).Over fregeBasis)
    (respected : ∀ X ∈ B.subformulas, 𝒟 (merge (X.subst σ)))
    (decided : ∀ C ∈ B.subformulas, merge (C.subst σ) ∈ K ∨ (merge (C.subst σ)).neg ∈ K) :
    merge (B.subst σ) ∈ K ↔ B.eval (fun v => merge (σ v) ∈ K) = true := by
  induction B with
  | var v => simp [Frege.Formula.subst, Frege.Formula.eval]
  | const b =>
    obtain rfl : b = false := by simpa [Frege.Formula.subst, Frege.Formula.Over, fregeBasis] using basis
    exact iff_of_false (fun yes => by simpa using A.or_true (Θ := []) hK (respected _ (.head _)) yes) Bool.false_ne_true
  | not B ih =>
    have ih := ih basis.2 (fun X hX => respected X (.tail _ hX)) fun C hC => decided C (.tail _ hC)
    rw [Frege.Formula.eval, Bool.not_eq_true', ← Bool.not_eq_true, ← ih]
    exact ⟨fun no yes => A.one_value hK yes no, (decided B (.tail _ B.mem_subformulas_self)).resolve_left⟩
  | or B C ihB ihC =>
    have rB := fun X hX => respected X (.tail _ (List.mem_append_left _ hX))
    have rC := fun X hX => respected X (.tail _ (List.mem_append_right _ hX))
    have dB := fun X hX => decided X (.tail _ (List.mem_append_left _ hX))
    have dC := fun X hX => decided X (.tail _ (List.mem_append_right _ hX))
    rw [Frege.Formula.eval, Bool.or_eq_true, ← ihB basis.2.1 rB dB, ← ihC basis.2.2 rC dC,
      A.mem_iff_member hK (respected _ (Frege.Formula.mem_subformulas_self _)) (decided _ (.head _)),
      A.mem_iff_member hK (rB _ (Frege.Formula.mem_subformulas_self _)) (dB _ B.mem_subformulas_self),
      A.mem_iff_member hK (rC _ (Frege.Formula.mem_subformulas_self _)) (dC _ C.mem_subformulas_self)]
    change (∃ θ ∈ members (merge (B.subst σ)) ++ members (merge (C.subst σ)), θ ∈ K) ↔ _
    simp only [List.mem_append, or_and_right, exists_or]
  | and | imp => exact absurd basis.1 (by decide)

end DepthHierarchy.Defender

namespace DepthAudit
open ProofSystems DepthHierarchy LK Defender

theorem subst_member {A X : Expr} (σ : Nat → Expr) (m : X ∈ A.subformulas) :
    X.subst σ ∈ (A.subst σ).subformulas := by
  induction A with
  | var | const =>
    obtain rfl := List.mem_singleton.1 m
    exact Frege.Formula.mem_subformulas_self _
  | not A i =>
    rcases List.mem_cons.1 m with rfl | x
    · exact Frege.Formula.mem_subformulas_self _
    · exact .tail _ (i x)
  | and A B i j | or A B i j | imp A B i j =>
    rcases List.mem_cons.1 m with rfl | x
    · exact Frege.Formula.mem_subformulas_self _
    · rcases List.mem_append.1 x with y | y
      · exact .tail _ (List.mem_append_left _ (i y))
      · exact .tail _ (List.mem_append_right _ (j y))

variable {τ : CNF Nat} {r q S d h : Nat} {F : Frege.System}

abbrev Watches (r : Nat) (τ : CNF Nat) (M Xs : List Expr) :=
  ∀ D (a : Defender τ D r), (∀ X ∈ M, D (merge X)) →
    ∀ X ∈ Xs, ∀ K, a.Shows K → (merge X).neg ∉ K

/-- Inspect a scheme after substitution, leaving the interiors of its substituted variables opaque. -/
theorem read_step (hr : 4 ≤ r) (hq : 1 ≤ q) (span : q < r)
    (room : ∀ rule ∈ F, (schemes rule).eraseDups.length ≤ q) (hΦ : τ.WidthAtMost 3)
    {premises B} (step : F.Infers (Hyp τ) premises B) (basis : ∀ X ∈ B :: premises, X.Over fregeBasis) :
    ∃ M : List Expr, M.length ≤ q ∧ M ⊆ (B::premises).flatMap Frege.Formula.subformulas ∧
      ∀ D (A : Defender τ D r), (∀ X ∈ M, D (merge X)) →
        (∀ X ∈ premises, ∀ K, A.Shows K → (merge X).neg ∉ K) → ∀ K, A.Shows K → (merge B).neg ∉ K := by
  cases step with
  | @hypothesis B hyp =>
    refine ⟨[B], hq, List.cons_subset.2 ⟨List.mem_flatMap.2 ⟨B,.head _,B.mem_subformulas_self⟩, List.nil_subset _⟩, ?_⟩
    intro D A respected _ K hK no
    obtain ⟨C,hC,isClause⟩ := hyp
    obtain ⟨K, hK, kept, decided⟩ := A.move hK [_] (C.map .lit) (List.forall_mem_singleton.2 no)
      (by have := hΦ C hC; simp; omega)
    have no := kept _ (.head _)
    obtain ⟨l, hl, safe⟩ := A.safe hK hC
    have yes := (decided _ (List.mem_map_of_mem hl)).resolve_right safe
    have disjunct := (isClause.resolve_left (fun h => by simp [h.1] at hl) _).2 (List.mem_map_of_mem hl)
    have member : .lit l ∈ members (merge B) := members_disjunct disjunct (by rw [merge_literal]; exact .head _)
    exact A.one_value hK ((A.mem_iff_member hK (respected B (.head _)) (.inr no)).2 ⟨_, member, yes⟩) no
  | @rule rule σ mem =>
    refine ⟨(schemes rule).eraseDups.map (.subst σ), ?_, ?_, ?_⟩
    · rw [List.length_map]; exact room _ mem
    · intro X x
      obtain ⟨Y,y,rfl⟩ := List.mem_map.1 x
      obtain ⟨Z,z,t⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 y)
      exact List.mem_flatMap.2 ⟨Z.subst σ,List.mem_map_of_mem z,subst_member σ t⟩
    · intro D A ready accepted K hK no
      have respected (X) (m : X ∈ rule.conclusion :: rule.premises) (Y) (y : Y ∈ X.subformulas) :=
        ready _ (List.mem_map_of_mem (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨X,m,y⟩)))
      obtain ⟨K, hK, kept, decided⟩ := A.move hK [_] ((schemes rule).eraseDups.map fun C => merge (C.subst σ))
        (List.forall_mem_singleton.2 no) (by have := room rule mem; simp; omega)
      have decided := fun X hX C hC => List.forall_mem_map.1 decided C (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨X, hX, hC⟩))
      have table := fun X (hX : X ∈ rule.conclusion :: rule.premises) =>
        have line := List.mem_map_of_mem (f := Frege.Formula.subst σ) hX
        A.scheme_table hK σ X (basis _ line) (respected X hX) (decided X hX)
      refine A.one_value hK ((table _ (.head _)).2 (rule.sound _ fun X hX => (table X (.tail _ hX)).1 ?_)) (kept _ (.head _))
      exact (decided X (.tail _ hX) X X.mem_subformulas_self).resolve_right (accepted _ (List.mem_map_of_mem hX) K hK)

/-! ## Questions needed for a derivation -/
theorem read_proof {ls : List Expr} (hr : 4 ≤ r) (hq : 1 ≤ q) (span : q < r)
    (room : ∀ rule ∈ F, (schemes rule).eraseDups.length ≤ q) (width : τ.WidthAtMost 3)
    (pr : Derivation (F.Infers (Hyp τ)) ls) (basis : ∀ X ∈ ls, X.Over fregeBasis) :
    ∃ M : List Expr, M.length ≤ q * ls.length ∧ M ⊆ ls.flatMap Frege.Formula.subformulas ∧ Watches r τ M ls := by
  induction pr with
  | nil => exact ⟨[],by simp,by simp,fun _ _ _ _ m => by cases m⟩
  | @cons old ps B _ infer sub ih =>
    obtain ⟨N,len,within,prior⟩ := ih (fun _ x => basis _ (.tail _ x))
    have all := List.cons_subset_cons B sub
    obtain ⟨M,short,inside,now⟩ := read_step hr hq span room width infer (fun _ m => basis _ (all m))
    refine ⟨M++N, ?_, ?_, ?_⟩
    · rw [List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add len short
    · intro X m
      rcases List.mem_append.1 m with x | x
      · obtain ⟨Y,y,z⟩ := List.mem_flatMap.1 (inside x)
        exact List.mem_flatMap.2 ⟨Y,all y,z⟩
      · obtain ⟨Y,y,z⟩ := List.mem_flatMap.1 (within x)
        exact List.mem_flatMap.2 ⟨Y,.tail _ y,z⟩
    · intro D a good
      obtain ⟨left,right⟩ := List.forall_mem_append.1 good
      have prev := prior D a right
      exact List.forall_mem_cons.2 ⟨now D a left (fun X x => prev X (sub x)),prev⟩

theorem line_lower {ls : List Expr} (defend : Defensible τ d 1 S r) (hr : 4 ≤ r) (hq : 1 ≤ q) (span : q < r)
    (room : ∀ rule ∈ F, (schemes rule).eraseDups.length ≤ q) (width : τ.WidthAtMost 3) (R : Limited F alt d τ ls) :
    S < q * ls.length := by
  by_contra! few
  obtain ⟨M,len,sub,holds⟩ := read_proof hr hq span room width R.proof.1 (fun _ m => (R.good _ m).1)
  have deep : ∀ X ∈ M.map merge, DepthFanIn d 1 X := by
    refine List.forall_mem_map.2 fun X x => ?_
    obtain ⟨B,b,t⟩ := List.mem_flatMap.1 (sub x)
    have ok := (R.good _ b).1
    have comp := Frege.Formula.Within.subformula (A := B) (s := B.size) (d := B.depth)
      ⟨ok,Nat.le_refl _,Nat.le_refl _⟩ t
    exact merge_alt comp.over (Nat.le_trans (sub_alt ok t) (R.good B b).2)
  obtain ⟨a⟩ := defend _ (by rw [List.length_map]; exact Nat.le_trans len few) deep
  exact a.not_accepts_nil (by omega) (.inr (.bottomOr (ls := []) (by decide)))
    (holds _ a (fun _ x => .inl (List.mem_map_of_mem x)) _ R.proof.2)

theorem uniq {m : Measure} {ls} (R : Limited F m d τ ls) : Limited F m d τ ls.dedup := by
  refine ⟨⟨?_, List.mem_dedup.2 R.proof.2⟩,fun _ x => R.good _ (List.mem_dedup.1 x)⟩
  have pr : Derivation (F.Infers (Hyp τ)) ls := R.proof.1
  clear R
  induction pr with
  | nil => exact .nil
  | @cons old ps B _ infer sub ih =>
    by_cases e : B ∈ old
    · rw [List.dedup_cons_of_mem e]; exact ih
    · rw [List.dedup_cons_of_notMem e]
      exact .cons ih infer (fun {_} x => List.mem_dedup.2 (sub x))

theorem distinct_lines {ls : List Expr} (defend : Defensible τ d 1 S r) (hr : 4 ≤ r) (hq : 1 ≤ q)
    (span : q < r) (room : ∀ rule ∈ F, (schemes rule).eraseDups.length ≤ q) (width : τ.WidthAtMost 3)
    (R : Limited F alt d τ ls) : S < q * ls.dedup.length :=
  line_lower defend hr hq span room width (uniq R)

theorem shifted_lines {ls : List Expr} (defend : Defensible τ d 1 S r) (hr : 4 ≤ r) (hq : 1 ≤ q)
    (span : q < r) (hd : 1 ≤ d)
    (room : ∀ rule ∈ bridge F, (schemes rule).eraseDups.length ≤ q) (width : τ.WidthAtMost 3)
    (R : Limited (raiseSystem h F) alt (d+2*h) τ ls) : S < q * (max h 1 * ls.dedup.length) := by
  obtain ⟨out,proof,_,short,_⟩ := project_small hd (m := alt) rfl (fun a m => sub_alt a m) (uniq R)
  exact Nat.lt_of_lt_of_le (line_lower defend hr hq span room width proof) (Nat.mul_le_mul_left _ short)

end DepthAudit
end

section

namespace DepthAudit
open ProofSystems DepthHierarchy LK Defender

/-- The disjunction conditions need no work on formulas headed by AND. -/
def widen {τ : CNF Nat} {r : Nat} {D : List (LK.Formula Nat)}
    (b : Defender τ (fun φ => φ ∈ D ∨ DepthFanIn 0 1 φ) r) : Defender τ (Admitted D) r where
  Shows := b.Shows
  start := b.start
  move := b.move
  one_value := b.one_value
  safe := b.safe
  or_true := by
    intro K Θ hk good
    rcases good with good | ⟨_,absurd⟩
    · exact b.or_true hk good
    · cases absurd
  or_false := by
    intro K Θ hk good
    rcases good with good | ⟨_,absurd⟩
    · exact b.or_false hk good
    · cases absurd

/-- It suffices to budget one question per distinct OR subformula of a larger proof. -/
theorem gate_lower_support {τ : CNF Nat} {r S d : Nat} {F : Frege.System} {small big : List Expr}
    (defend : Defensible τ d 1 S r) (hr : 4 ≤ r) (room : ∀ rule ∈ F, (schemes rule).eraseDups.length < r) (width : τ.WidthAtMost 3)
    (R : Limited F alt d τ small)
    (sub : small.flatMap Frege.Formula.subformulas ⊆ big.flatMap Frege.Formula.subformulas) :
    S < (gates big).length := by
  by_contra! few
  let used := small.flatMap Frege.Formula.subformulas
  let nodes := (gates big).filter fun X => decide (X ∈ used)
  have deep : ∀ φ ∈ nodes.map merge, DepthFanIn d 1 φ := by
    refine List.forall_mem_map.2 fun X m => ?_
    have a : X ∈ used := of_decide_eq_true (List.mem_filter.1 m).2
    obtain ⟨B,b,x⟩ := List.mem_flatMap.1 a
    have ok := (R.good _ b).1
    have component := Frege.Formula.Within.subformula (A := B) (s := B.size) (d := B.depth)
      ⟨ok, Nat.le_refl _, Nat.le_refl _⟩ x
    exact merge_alt component.over (Nat.le_trans (sub_alt ok x) (R.good B b).2)
  have count : (nodes.map merge).length ≤ S := by
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) few
  obtain ⟨b⟩ := defend _ count deep
  let a := widen b
  have cognizant (B : Expr) (hb : B ∈ small) (Y : Expr) (y : Y ∈ B.subformulas) :
      Admitted (nodes.map merge) (merge Y) := by
    have ok := (R.good _ hb).1
    have component := Frege.Formula.Within.subformula (A := B) (s := B.size) (d := B.depth)
      ⟨ok,Nat.le_refl _,Nat.le_refl _⟩ y
    refine (covered component.over fun X x op => List.mem_map_of_mem ?_).1
    have m : X ∈ used := List.mem_flatMap.2 ⟨B,hb,Frege.Formula.subformulas_subset y x⟩
    exact List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_eraseDups.2 (sub m),op⟩,decide_eq_true m⟩
  obtain ⟨M,_,uses,close⟩ := read_proof hr (q := r-1) (by omega) (by omega)
    (fun f m => Nat.le_sub_one_of_lt (room f m)) width R.proof.1 (fun X x => (R.good X x).1)
  refine a.not_accepts_nil (by omega) (cognizant _ R.proof.2 _ (.head _))
    (close _ a ?_ _ R.proof.2)
  intro X x
  obtain ⟨Y,y,m⟩ := List.mem_flatMap.1 (uses x)
  exact cognizant Y y X m

theorem gate_lower {τ : CNF Nat} {r S d : Nat} {F : Frege.System} {ls : List Expr}
    (defend : Defensible τ d 1 S r) (hr : 4 ≤ r) (room : ∀ rule ∈ F, (schemes rule).eraseDups.length < r)
    (width : τ.WidthAtMost 3) (R : Limited F alt d τ ls) :
    S < (gates ls).length :=
  gate_lower_support defend hr room width R (List.Subset.refl _)

theorem shift_lower {τ : CNF Nat} {r S d h : Nat} {F : Frege.System} {ls : List Expr}
    (defend : Defensible τ d 1 S r) (hr : 4 ≤ r) (hd : 1 ≤ d)
    (room : ∀ rule ∈ bridge F, (schemes rule).eraseDups.length < r)
    (width : τ.WidthAtMost 3) (R : Limited (raiseSystem h F) alt (d+2*h) τ ls) :
    S < (gates ls).length := by
  obtain ⟨out,proof,_,_,sub⟩ := project_small hd (m := alt) rfl (fun a m => sub_alt a m) R
  exact gate_lower_support defend hr room width proof sub

theorem raw_to_alt {F : Frege.System} {d} {τ : CNF Nat} {ls} (R : FregeRefutation F d τ ls) :
    Limited F alt d τ ls := ⟨R.refutation, fun X x =>
      ⟨R.basis X x,Nat.le_trans (Frege.Formula.alternations_le_depth X) (R.depth X x)⟩⟩

theorem gates_le {ls : List Expr} : (gates ls).length ≤ Frege.proofSize ls :=
  Nat.le_trans (List.length_filter_le _ _) (Frege.distinctSubformulas_le_proofSize _)

end DepthAudit
end

section

namespace DepthHierarchy.ToFrege
open ProofSystems LK
open Frege.Formula (Within)
variable {d N : Nat}
local infixr:65 " ⋎ " => Frege.Formula.or
local prefix:max "∼" => Frege.Formula.not
def quick : Frege.System := sequentRules ++ DepthAudit.rotations

abbrev FlatStep (d N : Nat) (given : List (Frege.Formula Nat)) (A : Frege.Formula Nat) (n : Nat) : Prop :=
  quick.Derives (Within fregeBasis (2 * (3 * N) + 3) (d + 1)) given A n

theorem Fits.pick {Γ : Line Nat} (h : Fits d N Γ) (i : Fin 5) (A B C : Frege.Formula Nat)
    (e : line Γ = (sequentRules.get i).conclusion.subst ([A, B].getD · C)) :
    FlatStep d N ((sequentRules.get i).premises.map (.subst ([A, B].getD · C))) (line Γ) 1 := by
  have fits : (line Γ).Within fregeBasis (2 * (3 * N) + 3) (d + 1) := h.within.mono (by omega) (by omega)
  rw [e] at fits ⊢
  exact .rule _ _ (List.mem_append_left _ (List.get_mem ..)) fits

theorem Fits.rotate {Γ : Line Nat} (h : Fits d N Γ) {A : Frege.Formula Nat} (hA : A.Within fregeBasis (3 * N) (d + 1))
    (sub : A.disjuncts ⊆ .const false :: (line Γ).disjuncts) : FlatStep d N [A] (line Γ) (3 * N * (2 * (3 * N) + 2) + 2) :=
  (DepthAudit.rearrange hA h.within (by cases Γ with
     | nil => exact .inr rfl
     | cons => exact .inl rfl) sub).more_rules (List.subset_append_right _ _)
theorem flat_and {Θ Γ : Line Nat} (h : Fits d N (.and Θ :: Γ)) :
    FlatStep d N ((Θ.map (· :: Γ)).map line) (line (.and Θ :: Γ)) (Θ.length + 1) := by
  induction Θ with
  | nil => exact h.pick 2 (line Γ) (line Γ) (line Γ) (by rw [line_cons, write]; rfl)
  | cons θ Θ ih =>
    have shorter : Fits d N (.and Θ :: Γ) := by
      obtain ⟨deep, rest⟩ := List.forall_mem_cons.1 h.2
      refine ⟨Nat.le_trans (by simp only [Line.size_cons, Formula.size_and, List.map_cons, List.sum_cons]; omega) h.1, List.forall_mem_cons.2 ⟨?_, rest⟩⟩
      cases deep with | and all => exact .and fun θ hθ => all θ (.tail _ hθ)
    have last : FlatStep d N [line (θ :: Γ), line (.and Θ :: Γ)] (line (.and (θ :: Θ) :: Γ)) 1 := by
      rw [line_cons θ, line_cons (.and Θ), write]
      rcases complementary θ with e | e
      · exact h.pick 4 (write true θ) (disjunction (Θ.map (write false))) (line Γ) (by rw [line_cons, write, List.map_cons, e]; rfl)
      · rw [e]
        exact h.pick 3 (write false θ) (disjunction (Θ.map (write false))) (line Γ) (by rw [line_cons, write]; rfl)
    exact ((Frege.System.Derives.mem (n := 0) (.head _)).trans₂ ((ih shorter).weaken (List.subset_cons_self _ _)) last).le (by simp)

theorem flat_imitate {Φ : CNF Nat} {premises Γ} (step : Infers Φ premises Γ) (h : Fits d N Γ) (fits : ∀ Δ ∈ premises, Fits d N Δ) :
    FlatStep d N (premises.map line) (line Γ) (3 * N * (2 * (3 * N) + 2) + 2) ∨ ∃ A, (∃ C ∈ Φ, A.IsClause C) ∧
      Within fregeBasis (2 * (3 * N) + 3) (d + 1) A ∧ FlatStep d N [A] (line Γ) (3 * N * (2 * (3 * N) + 2) + 2) := by
  cases step with
  | @clause C hC =>
    have short := Nat.lt_of_lt_of_le (Line.length_lt_size _) h.1
    rw [List.length_map] at short
    have within : (Frege.Formula.ofClause C).Within fregeBasis (3 * N) (d + 1) :=
      (Frege.Formula.within_ofClause (by decide) (by decide) (by decide) (Nat.le_refl C.length)).mono (by omega) (by omega)
    refine .inr ⟨_, ⟨C, hC, Frege.Formula.isClause_ofClause C⟩, within.mono (by omega) (by omega),
      h.rotate within (Frege.Formula.disjuncts_ofClause_subset fun l hl => ?_)⟩
    rw [disjuncts_line]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hl, by simp [write]⟩)
  | excludedMiddle y =>
    exact .inl ((h.pick 1 (.var y) (.const false) (.const false) (by rw [line_cons, line_cons, write, write]; rfl)).le (by omega))
  | weaken sub =>
    refine .inl (h.rotate (fits _ (.head _)).within fun A => ?_)
    simp only [disjuncts_line, List.mem_append, List.mem_flatMap, List.mem_cons]
    exact fun hA => .inr (hA.imp_left (Exists.imp fun φ hφ => ⟨sub hφ.1, hφ.2⟩))
  | cut φ =>
    refine .inl (Frege.System.Derives.le (m := 1) ?_ (by omega))
    simp only [List.map_cons, List.map_nil, line_cons, write_neg, Bool.not_true]
    rcases complementary φ with e | e <;> rw [e]
    · exact h.pick 0 (write true φ) (line Γ) (line Γ) rfl
    · exact (show FlatStep d N [write false φ ⋎ line Γ, ∼(write false φ) ⋎ line Γ] _ _ from
        h.pick 0 (write false φ) (line Γ) (line Γ) rfl).weaken (by simp)
  | @or θ Θ Γ hθ =>
    refine .inl (h.rotate (fits _ (.head _)).within fun A hA => .tail _ ?_)
    refine List.mem_append.2 ((List.mem_append.1 hA).imp_left fun hA => ?_)
    rw [show write true (.or Θ) = line Θ by rw [write]; rfl, disjuncts_line]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨θ, hθ, hA⟩)
  | and Θ Γ =>
    refine .inl ((flat_and h).le ?_)
    have h₁ := Line.length_lt_size Θ
    have h₂ := h.1
    have := Nat.le_mul_of_pos_right (3 * N) (show 0 < 2 * (3 * N) + 2 by omega)
    rw [Line.size] at h₁
    rw [Line.size_cons, Formula.size_and] at h₂
    omega

/-- The fourteen simulation rules are already complete. -/
def adjacent := quick

open DepthAudit (Expr)
private abbrev Written (A : Expr) := A.Over fregeBasis

private abbrev restricted (H : Expr → Prop) (ps : List Expr) (X : Expr) :=
  adjacent.Infers H ps X ∧ Written X

private theorem close {Γ : List Expr} {H : Expr → Prop} {Y : Expr} {n : Nat}
    (h : adjacent.Derives Written Γ Y n)
    (past : ∀ X ∈ Γ, Derivable (restricted H) X) : Derivable (restricted H) Y := by
  induction h with
  | mem x => exact past _ x
  | step σ mem sub ok _ ih =>
    exact ih (List.forall_mem_cons.2 ⟨Derivable.infer ⟨.rule σ mem,ok⟩ (fun _ m => past _ (sub m)),past⟩)

private theorem finish {X Y : Expr} {H : Expr → Prop} (a : Written X) (b : Written Y)
    (incl : X.disjuncts ⊆ Y.disjuncts) (past : Derivable (restricted H) X) :
    Derivable (restricted H) Y := by
  let Z := Y ⋎ .const false
  let s := max X.size Z.size
  let d := max X.depth Z.depth
  have x : X.Within fregeBasis s (d+1) := ⟨a,Nat.le_max_left ..,Nat.le_succ_of_le (Nat.le_max_left ..)⟩
  have y : Z.Within fregeBasis s (d+1) :=
    ⟨⟨by decide,b,.head _⟩,Nat.le_max_right ..,Nat.le_succ_of_le (Nat.le_max_right ..)⟩
  have rot := DepthAudit.rearrange x y (.inl rfl) (fun {_} m => .tail _ (List.mem_append_left _ (incl m)))
  have middle : Derivable (restricted H) Z :=
    close ((rot.more_rules (List.subset_append_right sequentRules _)).mono fun _ p => p.over)
      (List.forall_mem_singleton.2 past)
  exact Derivable.infer ⟨.rule (fun _ => Y) (show DepthAudit.rotations.get ⟨1,by decide⟩ ∈ adjacent from
      List.mem_append_right _ (List.get_mem ..)),b⟩ (List.forall_mem_singleton.2 middle)

private theorem basic_steps {ps : List Expr} {X : Expr} {H : Expr → Prop}
    (step : (Frege.shoenfield fregeBasis).Infers H ps X) (written : ∀ Y ∈ X::ps, Written Y)
    (past : ∀ Y ∈ ps, Derivable (restricted H) Y) : Derivable (restricted H) X := by
  have target := written _ (.head _)
  cases step with
  | hypothesis g => exact Derivable.infer ⟨.hypothesis g,target⟩ nofun
  | @rule f σ mem =>
    have act (i : Fin 5) (U V W : Expr) (b : Written ((sequentRules.get i).conclusion.subst ([U,V].getD · W)))
        (ready : ∀ Y ∈ (sequentRules.get i).premises.map (.subst ([U,V].getD · W)),
          Derivable (restricted H) Y) : Derivable (restricted H) ((sequentRules.get i).conclusion.subst ([U,V].getD · W)) :=
      Derivable.infer ⟨.rule _ (List.mem_append_left _ (List.get_mem ..)),b⟩ ready
    let A := σ 0
    let B := σ 1
    let C := σ 2
    simp only [Frege.shoenfield,Frege.Shoenfield.core,fregeBasis,List.flatMap_cons,List.flatMap_nil,
      Frege.Shoenfield.defining,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · change Written (∼A ⋎ A) at target
      change Derivable (restricted H) (∼A ⋎ A)
      have b : Written (A ⋎ ∼A ⋎ A) := ⟨by decide,target.2.2,target⟩
      have yy : Derivable (restricted H) (A ⋎ ∼A ⋎ A) := act 1 A A A b (by simp [sequentRules,Frege.Shoenfield.rule])
      exact finish b target (by simp [Frege.Formula.disjuncts]) yy
    · change Written (B ⋎ A) at target
      exact finish target.2.2 target (List.subset_append_right ..) (past _ (.head _))
    · change Written A at target
      change Derivable (restricted H) A
      have a : Written (A ⋎ A) := written _ (.tail _ (.head _))
      exact finish a target (by simp [Frege.Formula.disjuncts]) (past _ (.head _))
    · change Written ((A ⋎ B) ⋎ C) at target
      change Derivable (restricted H) ((A ⋎ B) ⋎ C)
      have a : Written (A ⋎ B ⋎ C) := written _ (.tail _ (.head _))
      exact finish a target (by simp [Frege.Formula.disjuncts]) (past _ (.head _))
    · change Written (B ⋎ C) at target
      have left : Written (A ⋎ B) := written _ (.tail _ (.head _))
      have right : Written (∼A ⋎ C) := written _ (.tail _ (.tail _ (.head _)))
      have x : Derivable (restricted H) (A ⋎ B ⋎ C) :=
        finish left ⟨by decide,left.2.1,target⟩ (by simp [Frege.Formula.disjuncts]) (past _ (.head _))
      have y : Derivable (restricted H) (∼A ⋎ B ⋎ C) :=
        finish right ⟨by decide,right.2.1,target⟩ (by simp [Frege.Formula.disjuncts]) (past _ (.tail _ (.head _)))
      exact act 0 A (B ⋎ C) C target (List.forall_mem_cons.2 ⟨x,List.forall_mem_singleton.2 y⟩)
    · change Written (∼(.const false)) at target
      change Derivable (restricted H) (∼(.const false))
      have b : Written ((∼(.const false)) ⋎ ∼(.const false)) := ⟨by decide,target,target⟩
      have y : Derivable (restricted H) ((∼(.const false)) ⋎ ∼(.const false)) :=
        act 2 (∼(.const false)) A A b (by simp [sequentRules,Frege.Shoenfield.rule])
      exact finish b target (by simp [Frege.Formula.disjuncts]) y

theorem adjacent_complete : adjacent.Complete fregeBasis := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro f m
    rcases List.mem_append.1 m with m|m
    · have good : ∀ f ∈ sequentRules, ∀ A ∈ f.conclusion :: f.premises, A.Over fregeBasis := by
        simp [sequentRules,Frege.Shoenfield.rule,Frege.Formula.Over,fregeBasis]
      exact good _ m
    · exact DepthAudit.rotations_over _ m
  · intro Γ A basis entails
    have complete : (Frege.shoenfield fregeBasis).Complete fregeBasis := Frege.shoenfield_complete (by decide) (by decide)
    obtain ⟨lines,pr,target,allowed⟩ := complete.derives Γ A basis entails
    obtain ⟨out,p,t⟩ := pr.forall_mem_within (P := Derivable (restricted (· ∈ Γ)))
      (fun ps B infer b s => basic_steps infer (fun _ y => allowed _ (List.cons_subset.2 ⟨b,s⟩ y))) A target
    exact ⟨out,p.mono (fun _ _ m => m.1),t,p.forall_mem (fun _ _ g _ => g.2)⟩

def overhead (S : Nat) : Nat := ((3*S*(2*(3*S)+2)+2+1)*S) * (2*(3*S)+3)

theorem adjacent_simulates {d : Nat} {Φ : CNF Nat} {lines} (R : LK.Refutation (Depth d) Φ lines) :
    ∃ out, FregeRefutation adjacent (d+1) Φ out ∧ Frege.proofSize out ≤ overhead (LK.size lines) := by
  have fits : ∀ Γ ∈ lines, Fits d (LK.size lines) Γ := fun Γ hΓ => ⟨size_le_of_mem hΓ, R.allowed Γ hΓ⟩
  obtain ⟨out, pr, mem, short, within⟩ := Frege.System.translate (F := quick) (H := fun A => ∃ C ∈ Φ, A.IsClause C)
    R.derivation line fun premises Γ step sub => flat_imitate step (fits Γ (sub (.head _))) fun Δ hΔ => fits Δ (sub (.tail _ hΔ))
  refine ⟨out, ⟨⟨pr, mem (List.mem_map_of_mem (f := line) R.empty)⟩, fun A a => (within _ a).over,
    fun A a => (within _ a).depth_le⟩, ?_⟩
  · exact Nat.le_trans (Frege.proofSize_le (fun A a => (within A a).size_le))
      (Nat.mul_le_mul_right _ (Nat.le_trans short (Nat.mul_le_mul_left _ (length_le_size _))))

end DepthHierarchy.ToFrege
end

section
namespace DepthAudit
open ProofSystems DepthHierarchy LK Defender Frege ToFrege

/-! ## Quantitative conclusions -/
theorem actual_rules (h : Nat) :
    adjacent.length = 14 ∧ Binary adjacent ∧ (raiseSystem h adjacent).length = 16 ∧ Binary (raiseSystem h adjacent) := by
  refine ⟨by decide,by decide,by simp only [raiseSystem,List.length_cons,List.length_map]; decide,?_⟩
  intro f m
  simp only [raiseSystem,List.mem_cons,List.mem_map] at m
  rcases m with rfl|rfl|⟨s,hs,rfl⟩
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · simp only [raiseRule,List.length_map]; exact (show Binary adjacent by decide) _ hs

theorem rule_sizes : ∀ r ∈ bridge adjacent, (schemes r).eraseDups.length ≤ 10 := by decide

theorem shallow_iff {F : Frege.System} {h d : Nat} {τ : CNF Nat} (hd : d < 2*h) :
    (∃ ls, Limited (raiseSystem h F) alt d τ ls) ↔ [] ∈ τ := by
  constructor
  · rintro ⟨ls,R⟩
    have none (A : Expr) (m : pack h A ∈ ls) : False := by
      have basis := (over_pack ..).1 (R.good _ m).1
      have deep : (pack h A).alternations ≤ d := (R.good _ m).2
      rw [pack_alt h A basis] at deep
      omega
    obtain ⟨ps,step,sub⟩ := R.proof.1.exists_premises _ R.proof.2
    suffices ∀ ps Y, (raiseSystem h F).Infers (fun A => ∃ C ∈ τ, A.IsClause C) ps Y →
        Y ∈ ls → ps ⊆ ls → Y = .const false → [] ∈ τ from this ps _ step R.proof.2 sub rfl
    intro ps Y step target sub eq
    cases step with
    | hypothesis hyp =>
      subst Y
      obtain ⟨C,m,⟨rfl,_⟩|ok⟩ := hyp
      · exact m
      · obtain ⟨⟨v,b⟩,_,e⟩ := List.mem_map.1 ((ok _).1 (.head _))
        cases b <;> cases e
    | @rule r σ mem =>
      simp only [raiseSystem,List.mem_cons,List.mem_map] at mem
      rcases mem with rfl | rfl | ⟨s,_,rfl⟩
      · have x := target
        simp only [enter,subst_pack,Frege.Formula.subst] at x
        exact False.elim (none _ x)
      · have x := sub (List.mem_map_of_mem (List.Mem.head _))
        simp only [subst_pack,Frege.Formula.subst] at x
        exact False.elim (none _ x)
      · have x := target
        simp only [raiseRule,subst_pack] at x
        exact False.elim (none _ x)
  · intro empty
    exact ⟨[.const false], ⟨.cons .nil (.hypothesis ⟨[],empty,.inl ⟨rfl,rfl⟩⟩) (List.nil_subset _),.head _⟩,
      List.forall_mem_singleton.2 ⟨.head _,Nat.zero_le d⟩⟩

theorem threshold {h d : Nat} {τ : CNF Nat} :
    (∃ ls, Limited (raiseSystem h adjacent) alt d τ ls) ↔
      [] ∈ τ ∨ (1+2*h ≤ d ∧ ¬τ.Satisfiable) := by
  constructor
  · rintro ⟨ls,R⟩
    by_cases e : d ≤ 2*h
    · exact .inl (cutoff (by decide) e R)
    · exact .inr ⟨by omega,R.proof.unsatisfiable⟩
  · rintro (empty | ⟨le,unsat⟩)
    · exact ⟨[.const false], ⟨.cons .nil (.hypothesis ⟨[],empty,.inl ⟨rfl,rfl⟩⟩) (List.nil_subset _),.head _⟩,
        List.forall_mem_singleton.2 ⟨.head _,Nat.zero_le d⟩⟩
    · obtain ⟨_,pr⟩ := (LK.refutable_iff (Allowed := Depth 0) .lit).2 unsat
      obtain ⟨_,middle,_⟩ := adjacent_simulates pr
      obtain ⟨ls,last,_⟩ := raise_proof h middle
      exact ⟨ls,raw_to_alt ⟨last.refutation,last.basis,fun A a => Nat.le_trans (last.depth A a) le⟩⟩

/-- The factor (10*h+2) only depends on the fixed proof system. -/
def cost (h s : Nat) : Nat := (10*h+2) * overhead s

def Achieves (τ : CNF Nat) (c d n h : Nat) : Prop :=
  (∃ ls, FregeRefutation (raiseSystem h adjacent) (d+1+2*h) τ ls ∧
    Frege.proofSize ls ≤ cost h (τ.size ^ c)) ∧
  (∃ ls, FregeRefutation (raiseSystem h adjacent) (d+2*h) τ ls) ∧
  ∀ ls, Limited (raiseSystem h adjacent) alt (d+2*h) τ ls →
    2^(n+1) < (gates ls).length ∧ 2^(n+1) < 10 * (max h 1 * ls.dedup.length)

theorem shifted {τ c d n} (hd : 1 ≤ d) (hn : 3 ≤ n) (result : Separates τ c (d-1) 1 n) (h : Nat) :
    Achieves τ c d n h := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨src,pr,small⟩ := result.easy
  obtain ⟨out,r,u⟩ := adjacent_simulates (pr.mono fun _ => DepthFanIn.depth)
  obtain ⟨fin,rf,s⟩ := raise_proof h r
  refine ⟨⟨fin,rf,Nat.le_trans s ?_⟩, ?_, fun ls p => ?_⟩
  · have bound : Frege.proofSize out ≤ overhead (τ.size ^ c) := by
      refine Nat.le_trans u ?_
      unfold overhead
      gcongr
    unfold cost
    gcongr
  · obtain ⟨base,rb⟩ := (LK.refutable_iff (Allowed := Depth 0) .lit).2 pr.sound
    obtain ⟨mid,rm,_⟩ := adjacent_simulates rb
    obtain ⟨finalLines,last,_⟩ := raise_proof h rm
    exact ⟨finalLines,last.refutation,last.basis,fun A a => Nat.le_trans (last.depth A a) (by omega)⟩
  · rw [Nat.pow_succ]
    refine ⟨?_,shifted_lines result.hard (by omega) (by decide) (by omega) (Nat.succ_pos _) rule_sizes result.three p⟩
    exact shift_lower result.hard (by omega) (Nat.succ_pos _) (fun f m => Nat.lt_of_le_of_lt (rule_sizes f m) (by omega))
      result.three p

theorem family :
    ∃ c : Nat, ∃ τ : Nat → Nat → Nat → CNF Nat, 0 < c ∧
      Complexity.PolyTimeIn (fun (d, k, n) => (τ d k n).size) (fun ((d, k, n) : Nat × Nat × Nat) => τ d k n) ∧
      (∀ h, (raiseSystem h adjacent).Complete fregeBasis) ∧
      ∀ d n : Nat, 1 ≤ d → 3 ≤ n →
        Separates (τ (d-1) 1 n) c (d-1) 1 n ∧ ∀ h, Achieves (τ (d-1) 1 n) c d n h := by
  obtain ⟨c,τ,pos,time,sep⟩ := exists_separates
  refine ⟨c,τ,pos,time,fun h => raise_complete h adjacent_complete,fun d n hd hn => ?_⟩
  have p := sep (d-1) 1 n (by omega) (Nat.le_refl _) (by omega)
  exact ⟨p,shifted hd hn p⟩

theorem exp_dominates (k b : Nat) : ∃ n : Nat, b ≤ n ∧ n ^ k < 2 ^ n := by
  have square (i : Nat) (start : 4 ≤ i) : i*i ≤ 2^i := by
    induction i, start using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [Nat.pow_succ]; nlinarith
  let m := k+b+4
  have g : 4 ≤ m := by unfold m;omega
  have gt : k < m := by unfold m;omega
  have small : m ≤ 2^m := Nat.le_trans (Nat.le_mul_of_pos_left m (by omega)) (square m g)
  refine ⟨2^m, by unfold m at *;omega, ?_⟩
  rw [← Nat.pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left gt (by omega)) (square _ g))

/-- The same named instances cannot have polynomial-size proofs even one step earlier. -/
theorem sharp {τ : Nat → CNF Nat} {d c : Nat} (valid : ∀ n, 3 ≤ n → Separates (τ n) c (d-1) 1 n)
    (hd : 1 ≤ d) (h a b : Nat) : ∃ n, b ≤ n ∧ 3 ≤ n ∧
      ∀ ls, Limited (raiseSystem h adjacent) alt (d+2*h) (τ n) ls → (τ n).size^a < Frege.proofSize ls := by
  obtain ⟨n,hn,large⟩ := exp_dominates ((c*((d-1)+1))*a) (b+4)
  have result := valid n (by omega)
  refine ⟨n,by omega,by omega,fun ls p => ?_⟩
  have hard := ((shifted hd (by omega) result h).2.2 ls p).1
  have small := Nat.pow_le_pow_left result.small a
  rw [← Nat.pow_mul] at small
  exact Nat.lt_of_le_of_lt small (Nat.lt_trans large
    (Nat.lt_trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)) (Nat.lt_of_lt_of_le hard gates_le)))

/-! ## What a common family would imply -/
theorem transfer_barrier {F : Frege.System} {h d e S : Nat} {τ : CNF Nat} {ls}
    (hd : 1 ≤ d) (he : e ≤ 2*h)
    (lower : ∀ out, FregeRefutation (bridge F) d τ out → S ≤ Frege.proofSize out)
    (high : FregeRefutation (raiseSystem h F) (d+e) τ ls) :
    S ≤ max h 1 * Frege.proofSize ls := by
  have R : Limited (raiseSystem h F) raw (d+2*h) τ ls :=
    ⟨high.refutation,fun A m => ⟨high.basis _ m,Nat.le_trans (high.depth _ m) (by omega)⟩⟩
  obtain ⟨out,q,cheap,_⟩ := project_small hd (m := raw) rfl
    (fun _ member => Frege.Formula.depth_le_of_mem_subformulas member) R
  exact Nat.le_trans (lower out ⟨q.proof,fun A m => (q.good A m).1,fun A m => (q.good A m).2⟩) cheap

theorem short_rules (k : Nat) : ∀ f ∈ raiseSystem k (shoenfield fregeBasis), (schemes f).length ≤ 30*k+24 := by
  cases k with
  | zero => decide
  | succ k =>
    simp only [raiseSystem,shoenfield,Shoenfield.core,fregeBasis,List.flatMap_cons,List.flatMap_nil,
      Shoenfield.defining,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.forall_mem_cons,schemes,enter,leave,raiseRule,
      Shoenfield.rule,List.length_append,List.length_nil,Frege.Formula.length_subformulas,pack_length,
      Shoenfield.p,Shoenfield.q,Shoenfield.r,Frege.Formula.size]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by intro r m; cases m⟩ <;>
      omega

theorem small_bridge : ∀ f ∈ bridge (shoenfield fregeBasis), (schemes f).length ≤ 12 := by decide

/-- Even allowing a system-dependent size exponent and lower cutoffs on both d and n,
    no fixed additive depth allowance works for one family common to all complete systems. -/
theorem no_uniform_offset (k e : Nat) (he : e ≤ 2*k) :
    ¬ ∃ τ : Nat → Nat → CNF Nat, ∀ F : Frege.System, F.Complete fregeBasis → F.length ≤ 8 → Binary F →
      (∀ f ∈ F, (schemes f).length ≤ 30*k+24) → ∃ a : Nat, ∀ d n : Nat, 1 ≤ d → a ≤ d → a ≤ n →
        (τ d n).size ≤ n^(a*d) ∧
        (∃ ls, FregeRefutation F (d+e) (τ d n) ls ∧ proofSize ls ≤ (τ d n).size^a) ∧
        (∀ ls, FregeRefutation F d (τ d n) ls → 2^n ≤ proofSize ls) := by
  rintro ⟨τ,all⟩
  let base := Frege.shoenfield fregeBasis
  have complete : base.Complete fregeBasis := Frege.shoenfield_complete (by decide) (by decide)
  have binary : Binary (raiseSystem k base) := by
    intro f m
    simp only [raiseSystem,List.mem_cons,List.mem_map] at m
    rcases m with rfl|rfl|⟨s,hs,rfl⟩
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    · simp only [raiseRule,List.length_map]; exact (show Binary base by decide) _ hs
  obtain ⟨a,up⟩ := all _ (raise_complete k complete) (by simp only [raiseSystem,List.length_cons,List.length_map]; decide) binary (short_rules k)
  obtain ⟨b,down⟩ := all _ (bridge_complete complete) (by decide) (by decide)
    (fun f m => Nat.le_trans (small_bridge _ m) (by omega))
  let d := a+b+1
  have hd : 1 ≤ d := Nat.succ_pos _
  obtain ⟨n,hn,large⟩ := exp_dominates ((a*d)*a+1) (d+k+1)
  obtain ⟨size,⟨ls,r,s⟩,_⟩ := up d n hd (by unfold d;omega) (by unfold d at *;omega)
  have bl := (down d n hd (by unfold d;omega) (by unfold d at *;omega)).2.2
  have small := transfer_barrier (F := base) hd he bl r
  have le : proofSize ls ≤ n^((a*d)*a) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans s (Nat.pow_le_pow_left size a)
  have bound : max k 1 * proofSize ls ≤ n^((a*d)*a+1) := by
    rw [Nat.pow_succ, Nat.mul_comm _ n]
    exact Nat.mul_le_mul (by omega) le
  exact Nat.not_lt_of_le (Nat.le_trans small bound) large

end DepthAudit

#print axioms DepthAudit.actual_rules
#print axioms DepthAudit.family
#print axioms DepthAudit.no_uniform_offset
#print axioms DepthAudit.shallow_iff
#print axioms DepthAudit.sharp
#print axioms DepthAudit.threshold
end
#print axioms DepthAudit.pack_alt
#print axioms DepthAudit.raise_complete
#print axioms DepthAudit.raise_proof
#print axioms DepthAudit.transfer_barrier
#print axioms DepthAudit.bridge_complete
#print axioms DepthAudit.project_small
#print axioms DepthAudit.gate_lower
#print axioms DepthAudit.distinct_lines
#print axioms DepthAudit.shift_lower
#print axioms DepthHierarchy.ToFrege.adjacent_complete
#print axioms DepthHierarchy.ToFrege.adjacent_simulates

/-! ## Transport between clause listings -/
namespace DepthAudit
open ProofSystems DepthHierarchy Frege Frege.Formula

def carries (f : Nat → Nat) (τ ρ : CNF Nat) : Prop :=
  ∀ C ∈ τ, ∃ D ∈ ρ, ∀ l, l ∈ C.map (fun t => (f t.1,t.2)) ↔ l ∈ D

abbrev changeVars (f : Nat → Nat) (A : Expr) := A.subst (fun v => .var (f v))

theorem change_depth (f : Nat → Nat) (A : Expr) :
    (changeVars f A).depth = A.depth := by
  have o (B : Expr) : (changeVars f B).isOr = B.isOr := by cases B <;> rfl
  have a (B : Expr) : (changeVars f B).isAnd = B.isAnd := by cases B <;> rfl
  unfold changeVars at *
  induction A <;> simp_all only [subst, depth, o, a]

theorem change_clause {A : Expr} {C : Clause Nat} (f : Nat → Nat) (h : A.IsClause C) :
    (changeVars f A).IsClause (C.map (fun l => (f l.1,l.2))) := by
  rcases h with ⟨rfl,rfl⟩|ok
  · exact .inl ⟨rfl,rfl⟩
  have m (B : Expr) : (changeVars f B).disjuncts = B.disjuncts.map (changeVars f) := by
    unfold changeVars
    induction B <;> simp_all [subst,disjuncts]
  have lit (l : Literal Nat) : literal (f l.1, l.2) = changeVars f (literal l) := by
    rcases l with ⟨x,_|_⟩ <;> rfl
  refine .inr fun B => ?_
  rw [m, List.map_map]
  have same : (literal ∘ (fun l : Literal Nat => (f l.1,l.2))) = (changeVars f ∘ literal) := funext lit
  rw [same,← List.map_map]
  simp only [List.mem_map,ok]

theorem map_refutation {F : Frege.System} {τ ρ : CNF Nat} {d : Nat} {ls} {f : Nat → Nat}
    (map : carries f τ ρ) (r : FregeRefutation F d τ ls) :
    FregeRefutation F d ρ (ls.map (changeVars f)) ∧ proofSize (ls.map (changeVars f)) = proofSize ls := by
  refine ⟨⟨⟨System.derivation_subst (fun v => .var (f v)) r.refutation.1 ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rintro A ⟨C,i,h⟩
    obtain ⟨D,j,e⟩ := map C i
    exact ⟨D,j,(change_clause f h).congr e⟩
  · exact List.mem_map.2 ⟨_,r.refutation.2,rfl⟩
  · intro A i
    obtain ⟨B,j,rfl⟩ := List.mem_map.1 i
    have k (X : Expr) : (changeVars f X).Over fregeBasis ↔ X.Over fregeBasis := by
      unfold changeVars
      induction X <;> simp_all only [subst,Over]
    exact (k B).2 (r.basis B j)
  · intro A i
    obtain ⟨B,j,rfl⟩ := List.mem_map.1 i
    rw [change_depth]
    exact r.depth B j
  · have k (X : Expr) : (changeVars f X).size = X.size := by
      unfold changeVars
      induction X <;> simp_all only [subst,size]
    simp [proofSize,Function.comp_def,k]

theorem mapped_barrier {F : Frege.System} {h d e S : Nat} {τ ρ : CNF Nat} {ls} {f : Nat → Nat}
    (hd : 1 ≤ d) (he : e ≤ 2*h) (map : carries f τ ρ)
    (lower : ∀ out, FregeRefutation (bridge F) d ρ out → S ≤ Frege.proofSize out)
    (high : FregeRefutation (raiseSystem h F) (d+e) τ ls) :
    S ≤ max h 1 * Frege.proofSize ls := by
  obtain ⟨r,c⟩ := map_refutation map high
  rw [← c]
  exact transfer_barrier hd he lower r


theorem carries_named {T : ThreeCNF} {τ ρ : CNF Nat} {a b : T.Var → Nat}
    (h : T.Renamed a τ) (g : T.Renamed b ρ) : ∃ f, carries f τ ρ := by
  classical
  let f (v : Nat) := if e : ∃ x, a x = v then b (Classical.choose e) else 0
  have agree (x : T.Var) : f (a x) = b x := by
    have ex : ∃ y, a y = a x := ⟨x,rfl⟩
    unfold f
    rw [dif_pos ex,h.injective (Classical.choose_spec ex)]
  refine ⟨f, fun C i => ?_⟩
  obtain ⟨c,rfl⟩ := (h.mem_iff C).1 i
  refine ⟨_,(g.mem_iff _).2 ⟨c,rfl⟩,fun l => ?_⟩
  simp only [List.map_map,Function.comp_def,agree]

/-- The same obstruction if each system can choose even the actual representation
    of the proposed 3-CNF separately, with its own injective variable names. -/
theorem no_uniform_listing (k e : Nat) (he : e ≤ 2*k) :
    ¬ ∃ T : Nat → Nat → ThreeCNF, ∀ F : Frege.System, F.Complete fregeBasis → F.length ≤ 8 → Binary F →
      (∀ f ∈ F, (DepthHierarchy.Defender.schemes f).length ≤ 30*k+24) → ∃ a : Nat, ∀ d n : Nat, 1 ≤ d → a ≤ d → a ≤ n →
        ∃ τ : CNF Nat, (∃ names, (T d n).Renamed names τ) ∧ τ.size ≤ n^(a*d) ∧
        (∃ ls, FregeRefutation F (d+e) τ ls ∧ proofSize ls ≤ τ.size^a) ∧
        (∀ ls, FregeRefutation F d τ ls → 2^n ≤ proofSize ls) := by
  rintro ⟨T,all⟩
  let base := Frege.shoenfield fregeBasis
  have complete : base.Complete fregeBasis := Frege.shoenfield_complete (by decide) (by decide)
  have binary : Binary (raiseSystem k base) := by
    intro f m
    simp only [raiseSystem,List.mem_cons,List.mem_map] at m
    rcases m with rfl|rfl|⟨s,hs,rfl⟩
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    · simp only [raiseRule,List.length_map]; exact (show Binary base by decide) _ hs
  obtain ⟨a,up⟩ := all _ (raise_complete k complete) (by simp only [raiseSystem,List.length_cons,List.length_map]; decide) binary (short_rules k)
  obtain ⟨b,down⟩ := all _ (bridge_complete complete) (by decide) (by decide)
    (fun f m => Nat.le_trans (small_bridge _ m) (by omega))
  let d := a+b+1
  have hd : 1 ≤ d := Nat.succ_pos _
  obtain ⟨n,hn,large⟩ := exp_dominates ((a*d)*a+1) (d+k+1)
  obtain ⟨τ,⟨_,p⟩,size,⟨ls,r,s⟩,_⟩ := up d n hd (by unfold d;omega) (by unfold d at *;omega)
  obtain ⟨ρ,⟨_,q⟩,_,_,bl⟩ := down d n hd (by unfold d;omega) (by unfold d at *;omega)
  obtain ⟨f,map⟩ := carries_named p q
  have small := mapped_barrier (F := base) hd he map bl r
  have le : proofSize ls ≤ n^((a*d)*a) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans s (Nat.pow_le_pow_left size a)
  have bound : max k 1 * proofSize ls ≤ n^((a*d)*a+1) := by
    rw [Nat.pow_succ, Nat.mul_comm _ n]
    exact Nat.mul_le_mul (by omega) le
  exact Nat.not_lt_of_le (Nat.le_trans small bound) large

end DepthAudit
#print axioms DepthAudit.map_refutation
#print axioms DepthAudit.mapped_barrier
#print axioms DepthAudit.no_uniform_listing
