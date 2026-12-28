-- Prepend the upstream declarations via extract.py.

namespace Copies

/-- A correctly evaluated occurrence, with OR and implication expanded
into NOT and AND, and with no assumption that different nodes share names. -/
inductive Occ (v : V → Bool) : Formula V → Bool → Prop
  | input (i : V) : Occ v (.var i) (v i)
  | fixed (b : Bool) : Occ v (.const b) b
  | neg {A a} : Occ v A a → Occ v (.not A) (!a)
  | conj {A B a b} : Occ v A a → Occ v B b → Occ v (.and A B) (a && b)
  | disj {A B a b} : Occ v A a → Occ v B b → Occ v (.or A B) (!(!a && !b))
  | arrow {A B a b} : Occ v A a → Occ v B b → Occ v (.imp A B) (!(a && !b))

theorem correct {v : V → Bool} {A : Formula V} {a : Bool} (h : Occ v A a) : a = A.eval v := by
  induction h with
  | input | fixed => rfl
  | neg _ ih => simp [Formula.eval, ih]
  | conj _ _ ih jh => simp [Formula.eval, ih, jh]
  | @disj A B x y _ _ ih jh | @arrow A B x y _ _ ih jh =>
    simp only [Formula.eval, ← ih, ← jh]
    cases x <;> cases y <;> rfl

theorem copies {v : V → Bool} {A : Formula V} {a b : Bool}
    (ha : Occ v A a) (hb : Occ v A b) : a = b := (correct ha).trans (correct hb).symm

theorem guarded (g : Bool) (op : Bool → Bool → Bool) (a b c d x y : Bool)
    (left : g = true ∨ a = c) (right : g = true ∨ b = d)
    (out : g = true ∨ x = op a b) (rep : g = true ∨ y = op c d) :
    g = true ∨ x = y := by
  by_cases hit : g = true
  · exact .inl hit
  right
  rw [out.resolve_left hit, rep.resolve_left hit, left.resolve_left hit, right.resolve_left hit]

theorem and_clauses (a b c : Bool) :
    ((c = true → a = true) ∧ (c = true → b = true) ∧
      (a = true → b = true → c = true)) ↔ c = (a && b) := by
  cases a <;> cases b <;> cases c <;> decide

theorem constants (p : Bool) : (p && !p) = false ∧ (!(p && !p)) = true := by
  cases p <;> decide

theorem lit (x : ℕ → Bool) (i : ℕ) (a : Bool) :
    (Formula.literal (i,a)).eval x = true ↔ x i = a := by
  cases a <;> simp [Formula.eval, Formula.literal]

variable {cs : List (Formula V)} {v : V → Bool} {x : ℕ → Bool}

def recorded (cs : List (Formula V)) (v : V → Bool) (x : ℕ → Bool) (A : Formula V) :=
  Occ v A (x ((cs.flatMap Formula.subformulas).idxOf A))

theorem self_mem (A : Formula V) : A ∈ A.subformulas := by
  cases A <;> simp [Formula.subformulas]

theorem no_fault (A : Formula V)
    (h : ∀ B ∈ A.subformulas, recorded cs v x B) :
    ∀ D ∈ faults (hasValue cs) A, D.eval x ≠ true := by
  have atRoot (C : Formula V) (hc : C ∈ A.subformulas) :
      x ((cs.flatMap Formula.subformulas).idxOf C) = C.eval v := correct (h C hc)
  cases A with
  | var => simp [faults]
  | const b =>
    have hc := atRoot (.const b) (by simp [Formula.subformulas])
    cases b <;> simp [faults, hasValue, Formula.literal, hc, Formula.eval]
  | not A =>
    have hc := atRoot (.not A) (by simp [Formula.subformulas])
    have ha := atRoot A (by rw [Formula.subformulas]; exact .tail _ (self_mem A))
    simp only [Formula.eval] at hc
    cases e : A.eval v <;> simp [faults, hasValue, Formula.eval, Formula.literal, hc, ha, e]
  | and A B | or A B | imp A B =>
    have ha := atRoot A (by rw [Formula.subformulas]; exact .tail _ (List.mem_append_left _ (self_mem A)))
    have hb := atRoot B (by rw [Formula.subformulas]; exact .tail _ (List.mem_append_right _ (self_mem B)))
    have hc := atRoot _ (by rw [Formula.subformulas]; exact .head _)
    cases e : A.eval v <;> cases f : B.eval v <;> simp [faults, hasValue, Formula.eval, Formula.literal, hc, ha, hb, e, f]

theorem closure {A B : Formula V} (mem : B ∈ A.subformulas) :
    B.subformulas ⊆ A.subformulas := by
  induction A with
  | var | const => simp [Formula.subformulas] at mem; subst B; exact List.Subset.refl _
  | not A ih =>
    rw [Formula.subformulas] at mem ⊢
    rcases List.mem_cons.mp mem with rfl | h
    · rw [Formula.subformulas]; exact List.Subset.refl _
    · exact fun _ m => .tail _ (ih h m)
  | and A C l r | or A C l r | imp A C l r =>
    rw [Formula.subformulas] at mem ⊢
    rcases List.mem_cons.mp mem with rfl | h
    · rw [Formula.subformulas]; exact List.Subset.refl _
    · rcases List.mem_append.mp h with h | h
      · exact fun _ m => .tail _ (List.mem_append_left _ (l h m))
      · exact fun _ m => .tail _ (List.mem_append_right _ (r h m))

theorem no_violation
    (roots : ∀ C ∈ cs, Occ v C true)
    (occ : ∀ C ∈ cs, ∀ A ∈ C.subformulas, recorded cs v x A) :
    ∀ D ∈ violations cs, D.eval x ≠ true := by
  intro D mem
  rcases List.mem_append.mp mem with unit | gate
  · obtain ⟨C,h,rfl⟩ := List.mem_map.mp unit
    intro fired
    have valid := copies (occ C h C (self_mem C)) (roots C h)
    have invalid := (lit _ _ _).mp fired
    exact Bool.noConfusion (invalid.symm.trans valid)
  · obtain ⟨A,inA,fault⟩ := List.mem_flatMap.mp gate
    obtain ⟨C,hC,sub⟩ := List.mem_flatMap.mp inA
    exact no_fault (v := v) A (fun _ m => occ _ hC _ (closure sub m)) D fault

/-- Every site constraint contributes a copy of one and the same unit fault. -/
theorem repeated (sites tables : List (Formula V))
    (inside : ∀ C ∈ sites, Formula.const true ∈ C.subformulas) :
    sites.length ≤ (violations (sites ++ tables)).count
      (hasValue (sites ++ tables) (.const true) false) := by
  have many (has : Formula V → Bool → Formula ℕ) :
      sites.length ≤ ((sites.flatMap Formula.subformulas).flatMap (faults has)).count
        (has (.const true) false) := by
    induction sites with
    | nil => exact Nat.zero_le _
    | cons C rest ih =>
      have head : 0 < (C.subformulas.flatMap (faults has)).count (has (.const true) false) := by
        apply List.count_pos_iff.mpr
        exact List.mem_flatMap.mpr ⟨_, inside C (.head _), by simp [faults]⟩
      have tail := ih (fun D m => inside D (.tail _ m))
      rw [List.length_cons, List.flatMap_cons, List.flatMap_append, List.count_append]
      omega
  have copies := many (hasValue (sites ++ tables))
  unfold violations
  rw [List.count_append, List.flatMap_append, List.flatMap_append, List.count_append]
  omega

open ProofSystems
abbrev Form := Formula Nat
def ren (f : Nat → Nat) (A : Form) := A.subst (fun i => .var (f i))

theorem ren_subst (f : Nat → Nat) (σ : Nat → Form) (A : Form) :
    ren f (A.subst σ) = A.subst (fun i => ren f (σ i)) := by
  unfold ren
  induction A <;> simp_all [Formula.subst]

theorem ren_step {F : System} {Γ : List Form} {A : Form} (f : Nat → Nat)
    (inf : F.Infers (fun _ => False) Γ A) :
    F.Infers (fun _ => False) (Γ.map (ren f)) (ren f A) := by
  cases inf with
  | hypothesis h => exact h.elim
  | rule σ h =>
    simp only [List.map_map, Function.comp_def, ren_subst]
    exact .rule _ h

theorem ren_proof {F : System} {Γ : List Form} {A : Form} (f : Nat → Nat)
    (h : F.Proof A Γ) : F.Proof (ren f A) (Γ.map (ren f)) := by
  refine ⟨?_, List.mem_map_of_mem h.2⟩
  have lines := h.1
  clear h
  induction lines with
  | nil => exact .nil
  | cons _ inf sub ih => exact .cons ih (ren_step f inf) (List.map_subset _ sub)

theorem ren_size (f : Nat → Nat) (Γ : List Form) :
    proofSize (Γ.map (ren f)) = proofSize Γ := by
  have once (A : Form) : (ren f A).size = A.size := by
    unfold ren
    induction A <;> simp_all [Formula.subst, Formula.size]
  simp [proofSize, Function.comp_def, once]

theorem ren_vars (f : Nat → Nat) (A : Form) :
    (ren f A).vars = A.vars.map f := by
  unfold ren
  induction A <;> simp_all [Formula.subst, Formula.vars]

theorem ren_extended {F : System} {Γ : List Form} {A B : Form} (f : Nat → Nat)
    (inj : ∀ i j, f i = f j → i = j)
    (avoid : ∀ i, i ∉ A.vars → f i ∉ B.vars)
    (h : ExtendedProof F A Γ) :
    ExtendedDerivation F B (Γ.map (ren f)) ∧ ren f A ∈ Γ.map (ren f) := by
  refine ⟨?_, List.mem_map_of_mem h.2⟩
  have lines := h.1
  clear h
  induction lines with
  | nil => exact .nil
  | infer _ inf sub ih => exact .infer ih (ren_step f inf) (List.map_subset _ sub)
  | @name earlier v C _ fresh ih =>
    rw [List.map_cons]
    change ExtendedDerivation F B (iff (.var (f v)) (ren f C) :: _)
    refine .name (f v) _ ih ?_
    intro D mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact avoid v (fresh A (.head _))
    obtain ⟨E,he,rfl⟩ := List.mem_map.mp (show D ∈ (C :: earlier).map (ren f) from mem)
    rw [ren_vars]
    intro held
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp held
    exact fresh E (.tail _ he) (inj i v eq ▸ hi)

#print axioms correct
#print axioms copies
#print axioms guarded
#print axioms and_clauses
#print axioms constants
#print axioms no_fault
#print axioms no_violation
#print axioms repeated
#print axioms ren_proof
#print axioms ren_size
#print axioms ren_extended
end Copies
end Superquadratic
