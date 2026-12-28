import Shared.ProofSystems.FregeDepth
import Shared.ProofSystems.FregeComplete

namespace Audit171
open ProofSystems ProofSystems.Frege
abbrev A := Formula Nat
abbrev L := Literal Nat
abbrev bot : A := .const false
abbrev lit : L → A := Formula.literal
infixr:40 " ⋎ " => Formula.or

inductive Flat : A → Prop
  | zero : Flat bot
  | atom (l : L) : Flat (lit l)
  | join {P Q : A} : Flat P → Flat Q → Flat (P ⋎ Q)

theorem Flat.bound {P : A} (h : Flat P) : P.alternations ≤ 1 := by
  have helper : (P.pushNot true).depth ≤ 1 ∧
      ((P.pushNot true).isOr = false → (P.pushNot true).depth = 0) := by
    induction h with
    | zero => exact ⟨by decide, fun _ => rfl⟩
    | atom l => rcases l with ⟨i, _|_⟩ <;> exact ⟨Nat.zero_le _, fun _ => rfl⟩
    | @join X Y _ _ x y =>
      refine ⟨?_, fun bad => by contradiction⟩
      have part (Z : A) (z : Z.depth ≤ 1 ∧ (Z.isOr = false → Z.depth = 0)) :
          (if Z.isOr then Z.depth else Z.depth+1) ≤ 1 := by
        cases hz : Z.isOr with
        | false => simp [z.2 hz]
        | true => exact z.1
      exact Nat.max_le.mpr ⟨part _ x, part _ y⟩
  exact helper.1

abbrev X : A := .var 0
abbrev Y : A := .var 1
abbrev P : A := .var 2

def startR : Rule where
  premises := [X]
  conclusion := X ⋎ bot
  sound := by intro x h; simpa [Formula.eval] using h X (by simp)
def addR : Rule where
  premises := [P]
  conclusion := X ⋎ P
  sound := by intro x h; simp only [Formula.eval, Bool.or_eq_true]; exact Or.inr (h P (by simp))
def skipR : Rule where
  premises := [Y ⋎ P]
  conclusion := Y ⋎ (X ⋎ P)
  sound := by
    intro x h
    have a := h _ List.mem_cons_self
    simp only [Formula.eval, Bool.or_eq_true] at a ⊢
    exact a.imp_right Or.inr
def turnR : Rule where
  premises := [(X ⋎ Y) ⋎ P]
  conclusion := Y ⋎ (X ⋎ P)
  sound := by
    intro x h
    have a := h _ List.mem_cons_self
    simp only [Formula.eval, Bool.or_eq_true] at a ⊢
    rcases a with (u | v) | w
    · exact .inr (.inl u)
    · exact .inl v
    · exact .inr (.inr w)
def resolveR : Rule where
  premises := [X ⋎ P, (.not X) ⋎ P]
  conclusion := P
  sound := by
    intro x h
    have a := h _ List.mem_cons_self
    have b := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    cases hx : X.eval x <;> simp [Formula.eval] at hx a b ⊢ <;> simp_all

def rules : System := [startR,addR,skipR,turnR,resolveR]
def sub (x y p : A) : Nat → A
  | 0 => x
  | 1 => y
  | _ => p

def hyp (Φ : CNF Nat) (B : A) := ∃ C ∈ Φ, B.IsClause C
def Has (Φ : CNF Nat) (B : A) := ∃ l, Derivation (rules.Infers (hyp Φ)) l ∧ B ∈ l ∧ ∀ z ∈ l, Flat z
variable {Φ : CNF Nat} {B C E : A}

theorem append {l m : List A} (x : Derivation (rules.Infers (hyp Φ)) l)
    (y : Derivation (rules.Infers (hyp Φ)) m) : Derivation (rules.Infers (hyp Φ)) (l++m) := by
  induction x with
  | nil => exact y
  | cons _ i s ih => exact .cons ih i (fun _ h => List.mem_append_left _ (s h))

theorem Has.flat (u : Has Φ B) : Flat B := by
  obtain ⟨_,_,mem,h⟩ := u
  exact h _ mem

theorem one (u : Has Φ B) (i : rules.Infers (hyp Φ) [B] C) (f : Flat C) : Has Φ C := by
  obtain ⟨l,h,m,g⟩ := u
  exact ⟨C::l,.cons h i (by simpa using m),List.mem_cons_self,List.forall_mem_cons.mpr ⟨f,g⟩⟩

theorem resolve {i : Nat} (u : Has Φ (.var i ⋎ B)) (v : Has Φ ((.not (.var i)) ⋎ B)) (f : Flat B) :
    Has Φ B := by
  obtain ⟨l,h,m,g⟩ := u
  obtain ⟨k,h',m',g'⟩ := v
  have z : rules.Infers (hyp Φ) [.var i ⋎ B, (.not (.var i)) ⋎ B] B :=
    .rule (r:=resolveR) (sub (.var i) bot B) (by simp [rules])
  refine ⟨B::(l++k),.cons (append h h') z ?_,List.mem_cons_self,
    List.forall_mem_cons.mpr ⟨f,List.forall_mem_append.mpr ⟨g,g'⟩⟩⟩
  simp [m,m']

def form : List L → A
  | [] => bot
  | [l] => lit l
  | x::y::r => lit x ⋎ form (y::r)

theorem form_flat : ∀ l, Flat (form l)
  | [] => .zero
  | [x] => .atom x
  | x::y::r => .join (.atom x) (form_flat (y::r))

theorem disj : ∀ (x : L) (r : List L), (form (x::r)).disjuncts = (x::r).map lit
  | (i, false), [] => rfl
  | (i, true), [] => rfl
  | x, y::r => by
      have h : (lit x).disjuncts = [lit x] := by rcases x with ⟨i, _|_⟩ <;> rfl
      change (lit x).disjuncts ++ (form (y::r)).disjuncts = _
      rw [h, disj y r]
      rfl

def shift : List L → A → A
  | [], p => p
  | x::r, p => form (x::r) ⋎ p

def pack (l : List L) (p : A) : A := l.foldl (fun z x => lit x ⋎ z) p

theorem pack_flat (l : List L) (p : A) (h : Flat p) : Flat (pack l p) := by
  induction l generalizing p with
  | nil => exact h
  | cons x r ih => exact ih _ (.join (.atom x) h)

theorem scan {s t : List L} (h : s.Sublist t) (p : A) (f : Flat p) (a : Has Φ (shift s p)) :
    Has Φ (pack t p) := by
  induction h generalizing p with
  | slnil => exact a
  | @cons s t x _ ih =>
    apply ih _ (.join (.atom x) f)
    cases s with
    | nil =>
      exact one a (.rule (r:=addR) (sub (lit x) bot p) (by simp [rules])) (.join (.atom x) f)
    | cons y r =>
      exact one a (.rule (r:=skipR) (sub (lit x) (form (y::r)) p) (by simp [rules]))
        (.join (form_flat _) (.join (.atom x) f))
  | @cons_cons s t x _ ih =>
    apply ih _ (.join (.atom x) f)
    cases s with
    | nil => exact a
    | cons y r =>
      exact one a (.rule (r:=turnR) (sub (lit x) (form (y::r)) p) (by simp [rules]))
        (.join (form_flat _) (.join (.atom x) f))

theorem leaf {c t : List L} (h : c ∈ Φ) (subc : c ⊆ t) : Has Φ (pack t bot) := by
  let s := t.filter (fun l => decide (l ∈ c))
  have mem (l : L) : l ∈ s ↔ l ∈ c := by
    simp only [s,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨subc m,m⟩⟩
  apply scan (s:=s) List.filter_sublist _ .zero
  have copy : (form s).IsClause c := by
    cases eq : s with
    | nil =>
      left
      refine ⟨?_,rfl⟩
      cases c with
      | nil => rfl
      | cons x xs => exact False.elim (by have := (mem x).mpr List.mem_cons_self; simp [eq] at this)
    | cons x xs =>
      right
      intro Z
      rw [disj, ←eq]
      simp only [List.mem_map,mem,lit]
  have beginLine : Has Φ (form s) :=
    ⟨[form s],.cons .nil (.hypothesis ⟨_,h,copy⟩) (by simp),List.mem_cons_self,by simp [form_flat]⟩
  cases eq : s with
  | nil => rw [eq] at beginLine; exact beginLine
  | cons x xs =>
    rw [eq] at beginLine
    exact one beginLine (.rule (r:=startR) (sub (form (x::xs)) bot bot) (by simp [rules]))
      (.join (form_flat _) .zero)

def blockers (n : Nat) (x : Nat → Bool) : List L :=
  (List.range n).map (fun i => (i, !(x i)))

theorem eliminate (n : Nat) (h : ∀ x, Has Φ (pack (blockers n x) bot)) : Has Φ bot := by
  induction n with
  | zero => exact h (fun _ => false)
  | succ n ih =>
    apply ih
    intro x
    have both (b : Bool) : Has Φ (lit (n,b) ⋎ pack (blockers n x) bot) := by
      let y : Nat → Bool := fun i => if i = n then !b else x i
      have eq : blockers (n+1) y = blockers n x ++ [(n,b)] := by
        have first : blockers n y = blockers n x := by
          apply List.map_congr_left
          intro i m
          simp [y, Nat.ne_of_lt (List.mem_range.mp m)]
        unfold blockers at first ⊢
        rw [List.range_succ,List.map_append,first]
        simp [y]
      have q := h y
      rw [eq] at q
      unfold pack at q
      rw [List.foldl_append] at q
      exact q
    exact resolve (i:=n) (both true) (both false) (pack_flat _ _ .zero)

theorem depth_one (n : Nat) (bound : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < n)
    (unsat : ¬ Φ.Satisfiable) :
    ∃ lines, rules.Refutation Φ lines ∧ ∀ Z ∈ lines, Z.alternations ≤ 1 := by
  have base : Has Φ bot := by
    apply eliminate n
    intro x
    have bad : ∃ c ∈ Φ, ¬ Clause.Holds c x := by
      apply Classical.byContradiction
      intro h
      exact unsat ⟨x, fun c mc => Classical.byContradiction (fun y => h ⟨c,mc,y⟩)⟩
    obtain ⟨c,mc,fail⟩ := bad
    apply leaf mc
    intro l ml
    refine List.mem_map.mpr ⟨l.1,List.mem_range.mpr (bound c mc l ml),?_⟩
    have ne : x l.1 ≠ l.2 := fun eq => fail ⟨l,ml,eq⟩
    rcases l with ⟨i,b⟩
    cases hx : x i <;> cases b <;> simp_all
  obtain ⟨l,de,m,f⟩ := base
  exact ⟨l,⟨de,m⟩,fun _ h => (f _ h).bound⟩

def basis : List Connective := [.const false,.const true,.not,.and,.or,.imp]
theorem over (a : A) : a.Over basis := by
  induction a with
  | var => trivial
  | const b => cases b <;> simp [Formula.Over,basis]
  | _ => simp_all only [Formula.Over]; simp_all [basis]

def gate : A := .and (.const true) (.or (.const true) (.const true))
def ax : Rule where
  premises := []
  conclusion := gate
  sound := by intro _ _; rfl

def need (r : Rule) : Rule where
  premises := gate :: r.premises
  conclusion := r.conclusion
  sound := fun x h => r.sound x (fun _ m => h _ (List.mem_cons_of_mem _ m))

def guarded (F : System) : System := ax :: F.map need

theorem gated {F : System} {H : A → Prop} {l : List A}
    (h : Derivation (F.Infers H) l) :
    Derivation ((guarded F).Infers H) (l ++ [gate]) := by
  induction h with
  | nil => exact .cons .nil (.rule (r:=ax) Formula.var (by simp [guarded])) (by simp [ax])
  | cons _ i s ih =>
    cases i with
    | hypothesis m => exact .cons ih (.hypothesis m) (by simp)
    | @rule r σ m =>
      refine .cons ih (.rule (r:=need r) σ (List.mem_cons_of_mem _ (List.mem_map_of_mem m))) ?_
      intro a mem
      change a ∈ gate :: r.premises.map (Formula.subst σ) at mem
      rcases List.mem_cons.mp mem with rfl | inOld
      · simp
      · exact List.mem_append_left _ (s inOld)

theorem complete_guard {F : System} (h : F.Complete basis) : (guarded F).Complete basis := by
  refine ⟨h.not_mem,h.or_mem,fun _ _ _ _ => over _,?_⟩
  intro Γ B ok entail
  obtain ⟨l,de,m,_⟩ := h.derives Γ B ok entail
  exact ⟨_,gated de,List.mem_append_left _ m,fun _ _ => over _⟩

theorem extend {F G : System} {H : A → Prop} {l : List A}
    (subsys : F ⊆ G) (h : Derivation (F.Infers H) l) : Derivation (G.Infers H) l := by
  induction h with
  | nil => exact .nil
  | cons _ i s ih =>
    cases i with
    | hypothesis m => exact .cons ih (.hypothesis m) s
    | rule σ m => exact .cons ih (.rule σ (subsys m)) s

theorem complete_fast {F : System} (h : F.Complete basis) : (rules ++ F).Complete basis := by
  refine ⟨h.not_mem,h.or_mem,fun _ _ _ _ => over _,?_⟩
  intro Γ B ok entail
  obtain ⟨l,de,m,z⟩ := h.derives Γ B ok entail
  exact ⟨_,extend (fun _ u => List.mem_append_right _ u) de,m,z⟩

theorem no_gate {F : System} {H : A → Prop} {l : List A} (d : Derivation ((guarded F).Infers H) l)
    (sh : ∀ Z ∈ l, Z.alternations ≤ 1) : ∀ Z ∈ l, H Z := by
  induction d with
  | nil => simp
  | @cons earlier prem line _ j incl ih =>
    have old := ih (fun _ mm => sh _ (List.mem_cons_of_mem _ mm))
    have absent : gate ∉ (line::earlier) := fun m => (by decide : ¬ gate.alternations ≤ 1) (sh gate m)
    refine List.forall_mem_cons.mpr ⟨?_,old⟩
    cases j with
    | hypothesis h => exact h
    | @rule r σ m =>
      rcases List.mem_cons.mp m with rfl | lifted
      · exact False.elim (absent List.mem_cons_self)
      · obtain ⟨r',_,rfl⟩ := List.mem_map.mp lifted
        exact False.elim (absent (List.mem_cons_of_mem _ (incl List.mem_cons_self)))

theorem no_shallow {F : System} {l : List A} (ne : [] ∉ Φ)
    (h : (guarded F).Refutation Φ l) (sh : ∀ Z ∈ l, Z.alternations ≤ 1) : False := by
  obtain ⟨c,mc,isc⟩ := no_gate h.1 sh _ h.2
  cases isc with
  | inl t => exact ne (t.1 ▸ mc)
  | inr t =>
    obtain ⟨⟨i,b⟩,_,e⟩ := List.mem_map.mp ((t bot).mp (by simp [Formula.disjuncts]))
    cases b <;> contradiction

def Shallow (F : System) (Γ : CNF Nat) (k : Nat) : Prop :=
  ∃ l, F.Refutation Γ l ∧ ∀ Z ∈ l, Z.alternations ≤ k

theorem compare_systems (F : System) (n : Nat) (bound : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < n)
    (unsat : ¬ Φ.Satisfiable) (ne : [] ∉ Φ) :
    Shallow (rules ++ F) Φ 1 ∧ ¬ Shallow (guarded (rules ++ F)) Φ 1 ∧
    Shallow (guarded (rules ++ F)) Φ 2 := by
  obtain ⟨l,⟨d,z⟩,sh⟩ := depth_one n bound unsat
  have de := extend (G := rules ++ F) (fun _ m => List.mem_append_left _ m) d
  refine ⟨⟨l,⟨de,z⟩,sh⟩,?_,⟨l++[gate],⟨gated de,List.mem_append_left _ z⟩,?_⟩⟩
  · rintro ⟨w,r,ss⟩
    exact no_shallow ne r ss
  · intro W m
    rcases List.mem_append.mp m with a | b
    · exact Nat.le_trans (sh _ a) (by decide)
    · rw [List.mem_singleton.mp b]
      decide

#print axioms Flat.bound
#print axioms scan
#print axioms leaf
#print axioms eliminate
#print axioms depth_one
#print axioms complete_fast
#print axioms complete_guard
#print axioms no_shallow
#print axioms compare_systems

/- Two parts of the independent lower bound. Here ok means an assignment
   extends the restriction. The predicate test is the line being forced. -/
theorem private_flip {core : CNF Nat} {c : Clause Nat} {i : Nat} {b : Bool}
    {ok test : (Nat → Bool) → Prop}
    (force : ∀ x, ok x → core.Holds x → test x)
    (necessary : ∃ x, ok x ∧ (∀ u ∈ core, u ≠ c → Clause.Holds u x) ∧ ¬ test x)
    (live : ∀ x, ok x → ok (fun j => if j = i then b else x j))
    (appears : (i,b) ∈ c)
    (single : ∀ u ∈ core, u ≠ c → ∀ l ∈ u, l.1 ≠ i) :
    ∃ x y, ok x ∧ ok y ∧ ¬ test x ∧ test y ∧ ∀ j, j ≠ i → y j = x j := by
  obtain ⟨x,hx,others,fail⟩ := necessary
  refine ⟨x,_,hx,live x hx,fail,force _ (live x hx) ?_,fun j ne => by simp [ne]⟩
  intro u m
  by_cases h : u = c
  · subst u
    exact ⟨(i,b),appears,by simp⟩
  · obtain ⟨l,ml,t⟩ := others u m h
    exact ⟨l,ml,by simp [single u m h l ml,t]⟩

theorem sum_bound {T B : Nat} (μ : A → Nat) (l : List A) (small : ∀ Z ∈ l, B * μ Z ≤ T) :
    B * (l.map μ).sum ≤ l.length * T := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun v h => small _ (List.mem_cons_of_mem _ h))) (small _ List.mem_cons_self)

theorem middle {F : System} {l : List A} {T B : Nat} (μ : A → Nat)
    (d : F.Refutation Φ l) (pos : 0 < B) (large : 1 ≤ T) (endCost : T < μ bot)
    (arity : ∀ r ∈ F, r.premises.length ≤ B)
    (copyCost : ∀ Z, hyp Φ Z → μ Z ≤ 1)
    (stepCost : ∀ r ∈ F, ∀ σ : Nat → A, μ (r.conclusion.subst σ) ≤
      ((r.premises.map (Formula.subst σ)).map μ).sum) :
    ∃ Z ∈ l, T < B * μ Z ∧ μ Z ≤ T := by
  apply Classical.byContradiction
  intro none
  have all : ∀ k : List A, Derivation (F.Infers (hyp Φ)) k → k ⊆ l → ∀ W ∈ k, B * μ W ≤ T := by
    intro k de
    induction de with
    | nil => simp
    | @cons prev prem line _ h s ih =>
      intro subk
      have earlier := ih (fun _ m => subk (List.mem_cons_of_mem _ m))
      refine List.forall_mem_cons.mpr ⟨?_,earlier⟩
      apply Nat.le_of_not_lt
      intro gt
      apply none
      refine ⟨line,subk List.mem_cons_self,gt,?_⟩
      cases h with
      | hypothesis y => exact Nat.le_trans (copyCost _ y) large
      | @rule r σ mem =>
        apply Nat.le_of_mul_le_mul_left _ pos
        exact Nat.le_trans (Nat.mul_le_mul_left B (stepCost r mem σ))
          (Nat.le_trans (sum_bound μ _ (fun v m => earlier v (s m)))
            (Nat.mul_le_mul_right T (by rw [List.length_map]; exact arity r mem)))
  have bottom := all _ d.1 (List.Subset.refl _) _ d.2
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_mul_of_pos_left _ pos) bottom) endCost

#print axioms private_flip
#print axioms sum_bound
#print axioms middle
end Audit171
