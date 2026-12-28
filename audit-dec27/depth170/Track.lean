import Pinned
import Shared.ProofSystems.Resolution

namespace Depth170
open ProofSystems FregeModP
open FregeModP.Formula
variable {q d : ℕ} {V W : Type}


/-- A closed, MOD-free, true formula. The two negations stop AND flattening. -/
def clock : ℕ → Formula q V
  | 0 => .const true
  | n+1 => .and (.const true) (.not (.not (clock n)))

theorem exactClock (n : ℕ) : (clock n : (Formula q V)).depth = n := by
  induction n with
  | zero => simp [clock, depth]
  | succ n ih => simp [clock, depth, isAnd, ih]

theorem clockSubst (n : ℕ) (s : V → Formula q W) : (clock n).subst s = clock n := by
  induction n with
  | zero => simp [clock, subst]
  | succ n ih => simp [clock, subst, ih]

theorem clockTrue (n : ℕ) (x : V → Bool) : (clock n : (Formula q V)).eval x = true ∧
    (clock n : (Formula q V)).ModFree := by
  induction n with
  | zero => simp [clock, eval, ModFree]
  | succ n ih => simp [clock, eval, ModFree, ih]

theorem blocked {n : ℕ} (s : ℕ → (Formula q V)) (P : List (Formula q ℕ)) (m : clock n ∈ P)
    (bound : ∀ A ∈ P.map (Formula.subst s), A.depth ≤ d) : n ≤ d := by
  have h := bound _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  rwa [clockSubst,exactClock] at h

theorem stepDepth (L : List (Formula q V)) (A : (Formula q V)) (r : ZMod q) :
    (Formula.iff (.mod r (L ++ [A])) (.or (.and (.mod r L) (.not A))
      (.and (.mod (r - 1) L) A))).depth =
      max ((L.map depth).foldr max 0 + 5) (A.depth + 4) := by
  have app (B : List (Formula q V)) : ((B ++ [A]).map depth).foldr max 0 =
      max ((B.map depth).foldr max 0) A.depth := by
    induction B with
    | nil => simp
    | cons a B ih => simp only [List.cons_append,List.map_cons,List.foldr_cons,ih,Nat.max_assoc]
  simp only [Formula.iff,depth,isAnd,isOr,app,↓reduceIte,Bool.false_eq_true]
  split <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

def wrap (A : (Formula q V)) : (Formula q V) := .not (.not A)
def result : Option (Formula q V) → (Formula q V)
  | none => .const false
  | some A => wrap A
def body : Option (Formula q V) → List (Formula q V)
  | none => []
  | some A => A.disjuncts

/-- Tests on instantiated early rules. Additional premises can include a closed gate. -/
inductive Pattern (ps : List (Formula q V)) : (Formula q V) → Prop
  | gate (A B : (Formula q V)) : Pattern ps (.and A B)
  | input {A B : (Formula q V)} : Formula.or A B ∈ ps → Pattern ps (wrap (.or A B))
  | rearrange {A B : (Formula q V)} : wrap A ∈ ps → A.disjuncts ⊆ B.disjuncts → Pattern ps (wrap B)
  | cut {A B : (Formula q V)} {D : Option (Formula q V)} (X : (Formula q V)) : wrap A ∈ ps → wrap B ∈ ps →
      (∀ u, X = .var u → A.disjuncts ⊆ X :: body D) → B.disjuncts ⊆ Formula.not X :: body D →
      Pattern ps (result D)

def Used (G : System q) (d : ℕ) (V : Type) : Prop :=
  ∀ r ∈ G, ∀ σ : ℕ → Formula q V, (∀ A ∈ r.premises.map (Formula.subst σ), A.depth ≤ d) →
    Pattern (r.premises.map (Formula.subst σ)) (r.conclusion.subst σ)

def inside (C : Clause V) (L : List (Formula q V)) := ∀ l ∈ C, literal l ∈ L

def Good (Φ P : CNF V) (A : (Formula q V)) : Prop :=
  (∀ X Y, A = .or X Y → ∃ C ∈ Φ, inside C (Formula.or X Y).disjuncts) ∧
  (∀ D, A = result D → ∃ C ∈ P, inside C (body D))

variable {Φ P Q : CNF V} {ps : List (Formula q V)} {A : (Formula q V)}

theorem mono (h : Good Φ P A) (sub : P ⊆ Q) : Good Φ Q A := by
  refine ⟨h.1, fun D eq => ?_⟩
  obtain ⟨C,m,w⟩ := h.2 D eq
  exact ⟨C, sub m, w⟩

theorem tagged {D : Option (Formula q V)} {C : Clause V} (m : C ∈ P) (w : inside C (body D)) :
    Good Φ P (result D) := by
  constructor
  · intro X Y eq; cases D <;> cases eq
  · intro E eq
    have same : D = E := by cases D <;> cases E <;> simp_all [result,wrap]
    exact same ▸ (show ∃ B ∈ P, inside B (body D) from ⟨C,m,w⟩)

theorem original {C : Clause V} (m : C ∈ Φ) (ne : C ≠ []) (h : A.IsClause C) :
    Good Φ P A := by
  rcases h with bad | shape
  · exact (ne bad.1).elim
  constructor
  · intro X Y eq; subst A
    exact ⟨C,m,fun l hl => (shape _).mpr (List.mem_map.mpr ⟨l,hl,rfl⟩)⟩
  intro D eq; subst A
  cases D with
  | none =>
    obtain ⟨⟨v,b⟩,_,e⟩ := List.mem_map.mp ((shape (.const false)).mp (by simp [result, disjuncts]))
    cases b <;> cases e
  | some B =>
    obtain ⟨⟨v,b⟩,_,e⟩ := List.mem_map.mp ((shape (wrap B)).mp (by simp [result,wrap,disjuncts]))
    cases b <;> cases e

theorem automatic (h : ModAxiom A) : Good Φ P A := by
  cases h <;> constructor
  all_goals first | (intro X Y eq; cases eq) | (intro D eq; cases D <;> cases eq)

theorem transferStep (p : Pattern ps A) (old : Derivation (Resolution.Infers Φ) P)
    (ok : ∀ B ∈ ps, Good Φ P B) :
    ∃ Q, Derivation (Resolution.Infers Φ) Q ∧ P ⊆ Q ∧ Q.length ≤ P.length+1 ∧ Good Φ Q A := by
  classical
  have keep : P ⊆ P := List.Subset.refl _
  cases p with
  | gate X Y =>
    refine ⟨P, old, keep, by omega, ?_⟩
    constructor
    · intro X Y eq; cases eq
    · intro D eq; cases D <;> cases eq
  | @input X Y mem =>
    obtain ⟨C,m,w⟩ := (ok _ mem).1 X Y rfl
    exact ⟨C::P, .cons old (.clause m (.refl _)) (List.nil_subset _),
      List.subset_cons_of_subset _ keep, by simp,
      tagged (D := some (.or X Y)) List.mem_cons_self w⟩
  | @rearrange X Y mem sub =>
    obtain ⟨C,m,w⟩ := (ok _ mem).2 (some X) rfl
    exact ⟨P,old,keep,by omega, tagged (D := some Y) m (fun l hl => sub (w l hl))⟩
  | @cut X Y D T hx hy subx suby =>
    obtain ⟨B,b,w⟩ := (ok _ hx).2 (some X) rfl
    obtain ⟨C,c,v⟩ := (ok _ hy).2 (some Y) rfl
    by_cases right : inside C (body D)
    · exact ⟨P,old,keep,by omega,tagged c right⟩
    unfold inside at right
    obtain ⟨⟨u,s⟩,no⟩ := Classical.not_forall.mp right
    obtain ⟨m,absent⟩ := Classical.not_imp.mp no
    have e := (List.mem_cons.mp (suby (v _ m))).resolve_right absent
    cases s <;> simp [literal] at e
    subst T
    let R := (B ++ C).filter (fun l => decide (literal l ∈ body D))
    have pos : B ⊆ (u,true)::R := by
      intro l g
      rcases List.mem_cons.mp (subx u rfl (w _ g)) with eq | yes
      · obtain ⟨a,bit⟩ := l
        cases bit <;> simp [literal] at eq
        subst a; exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_filter.mpr
        ⟨List.mem_append.mpr (.inl g), by simp [yes]⟩)
    have neg : C ⊆ (u,false)::R := by
      intro l g
      rcases List.mem_cons.mp (suby (v _ g)) with eq | yes
      · obtain ⟨a,bit⟩ := l
        cases bit <;> simp [literal] at eq
        subst a; exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_filter.mpr
        ⟨List.mem_append.mpr (.inr g), by simp [yes]⟩)
    exact ⟨R::P, .cons old (.resolve u pos neg) (by simp [List.cons_subset,b,c]),
      List.subset_cons_of_subset _ keep, by simp,
      tagged List.mem_cons_self (fun _ g => of_decide_eq_true (List.mem_filter.mp g).2)⟩


theorem useOne {G : System q} (allowed : Used G d V)
    (nonempty : ∀ C ∈ Φ, C ≠ [])
    (old : Derivation (Resolution.Infers Φ) P)
    (ok : ∀ B ∈ ps, Good Φ P B) (depths : ∀ B ∈ ps, B.depth ≤ d)
    (h : G.Infers (fun A => ∃ C ∈ Φ, A.IsClause C) ps A) :
    ∃ Q, Derivation (Resolution.Infers Φ) Q ∧ P ⊆ Q ∧ Q.length ≤ P.length+1 ∧ Good Φ Q A := by
  cases h with
  | hypothesis h =>
    obtain ⟨C,m,form⟩ := h
    exact ⟨P,old,.refl _,by omega,original m (nonempty C m) form⟩
  | modAxiom m => exact ⟨P,old,.refl _,by omega,automatic m⟩
  | rule s mem => exact transferStep (allowed _ mem s depths) old ok

theorem allLines {G : System q} {L : List (Formula q V)} (allowed : Used G d V)
    (nonempty : ∀ C ∈ Φ, C ≠ [])
    (deriv : Derivation (G.Infers fun A => ∃ C ∈ Φ, A.IsClause C) L)
    (depths : ∀ B ∈ L, B.depth ≤ d) :
    ∃ P, Derivation (Resolution.Infers Φ) P ∧ P.length ≤ L.length ∧ ∀ B ∈ L, Good Φ P B := by
  induction deriv with
  | nil => exact ⟨[],.nil,Nat.le_refl _,fun _ m => by cases m⟩
  | @cons tail premises C _ r sub ih =>
    have earlier (B) (m : B ∈ tail) := depths _ (List.mem_cons_of_mem _ m)
    obtain ⟨P,old,le,ok⟩ := ih earlier
    obtain ⟨Q,dq,incl,short,good⟩ :=
      useOne allowed nonempty old (fun B m => ok B (sub m)) (fun B m => earlier B (sub m)) r
    refine ⟨Q,dq, by simp only [List.length_cons]; omega, ?_⟩
    intro B m
    rcases List.mem_cons.mp m with rfl | prev
    · exact good
    exact mono (ok B prev) incl

theorem transfer {G : System q} {L : List (Formula q V)} (allowed : Used G d V)
    (nonempty : ∀ C ∈ Φ, C ≠ []) (proof : G.Refutation Φ d L) :
    ∃ P, Resolution.Refutation Φ P ∧ P.length ≤ proofSize L := by
  obtain ⟨P,deriv,le,ok⟩ := allLines allowed nonempty proof.derivation proof.depth_le
  obtain ⟨C,m,h⟩ := (ok _ proof.false_mem).2 none rfl
  have bad : C = [] := by
    cases C with
    | nil => rfl
    | cons a C => cases h a List.mem_cons_self
  subst C
  refine ⟨P,⟨deriv,m⟩,Nat.le_trans le ?_⟩
  clear proof ok le
  induction L with
  | nil => exact Nat.le_refl _
  | cons A L ih =>
    have a : 1 ≤ A.size := by cases A <;> simp [size]
    simp only [proofSize,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

#print axioms useOne
#print axioms allLines
#print axioms transfer

#print axioms exactClock
#print axioms clockSubst
#print axioms clockTrue
#print axioms blocked
#print axioms stepDepth
#print axioms original
#print axioms automatic
#print axioms transferStep
end Depth170
