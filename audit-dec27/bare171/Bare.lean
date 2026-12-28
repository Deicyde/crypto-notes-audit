import Invariant

/-! Dispatch against all of the original rules, with arbitrary substitutions. -/
namespace Bare171
open ProofSystems ProofSystems.Frege Formula

variable {Φ : CNF Nat} {A P Q : Form}

theorem ax_cert {r : Rule} (σ : Nat → Form) (empty : r.premises = [])
    (suffix : Tail Φ (r.conclusion.subst σ)) : Cert Φ (r.conclusion.subst σ) := by
  have ok : Valid Φ (r.conclusion.subst σ) := by
    intro x _
    rw [eval_subst]
    exact r.sound _ (by rw [empty]; simp)
  exact ⟨fun _ => ok,fun _ _ _ _ _ _ => ok,suffix⟩

theorem tail_atom (sep : Separated Φ) (P : Form) (a : Atom Q) : Tail Φ (P.or Q) := by
  obtain ⟨i,hi⟩ := a.one
  have loc : Local Φ Q.vars := (sep.pair i i).down (hi.trans (by simp))
  exact ⟨guard_local loc,tail_local loc⟩

theorem tail_imp (A P Q : Form) : Tail Φ (A.or (P.imp Q)) := by
  refine ⟨?_,True.intro⟩
  intro X Y eq
  contradiction

theorem tail_em (sep : Separated Φ) (h : Low (P.not.or P)) : Tail Φ (P.not.or P) :=
  tail_atom sep _ (both (low_or.mp h).2 (low_or.mp h).1)

theorem tail_and_left (sep : Separated Φ) (h : Low ((P.and Q).not.or P)) :
    Tail Φ ((P.and Q).not.or P) :=
  tail_atom sep _ (both (low_or.mp h).2 (room_neg_and.mp (low_or.mp h).1).1)

theorem tail_and_right (sep : Separated Φ) (h : Low ((P.and Q).not.or Q)) :
    Tail Φ ((P.and Q).not.or Q) :=
  tail_atom sep _ (both (low_or.mp h).2 (room_neg_and.mp (low_or.mp h).1).2)

theorem deep_and (h : Low (P.not.or (Q.not.or (P.and Q)))) : False :=
  no_and (room_or.mp (low_or.mp h).2).2

theorem deep_imp (h : Low ((P.imp Q).not.or (P.not.or Q))) : False :=
  no_neg_imp (low_or.mp h).1

theorem defining (sep : Separated Φ) {c : Connective} {r : Rule} (mem : r ∈ Shoenfield.defining c)
    (σ : Nat → Form) (low : Low (r.conclusion.subst σ)) : Cert Φ (r.conclusion.subst σ) := by
  cases c with
  | const b =>
    cases b <;> simp only [Shoenfield.defining,List.mem_singleton] at mem <;> subst r <;>
      exact ax_cert σ rfl True.intro
  | not | or => simp [Shoenfield.defining] at mem
  | and =>
    simp only [Shoenfield.defining,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ax_cert σ rfl (tail_and_left sep (P := σ 0) (Q := σ 1) low)
    · exact ax_cert σ rfl (tail_and_right sep (P := σ 0) (Q := σ 1) low)
    · exact False.elim (deep_and (P := σ 0) (Q := σ 1) low)
  | imp =>
    simp only [Shoenfield.defining,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ax_cert σ rfl (tail_imp (σ 0) (σ 0) (σ 1))
    · exact ax_cert σ rfl (tail_imp (σ 1).not (σ 0) (σ 1))
    · exact False.elim (deep_imp (P := σ 0) (Q := σ 1) low)

theorem core (sep : Separated Φ) {r : Rule} (mem : r ∈ Shoenfield.core)
    (σ : Nat → Form) (low : Low (r.conclusion.subst σ))
    (prev : ∀ B ∈ r.premises.map (Formula.subst σ), Low B ∧ Cert Φ B) :
    Cert Φ (r.conclusion.subst σ) := by
  simp only [Shoenfield.core,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact ax_cert σ rfl (tail_em sep (P := σ 0) low)
  · exact Cert.expand (σ 1) (prev _ List.mem_cons_self).2
  · exact Cert.contract (P := σ 0) (prev _ List.mem_cons_self).2
  · exact Cert.associate (P := σ 0) (Q := σ 1) (R := σ 2) (prev _ List.mem_cons_self).2
  · have a := prev _ List.mem_cons_self
    have b := prev _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact Cert.cut (P := σ 0) (Q := σ 1) (R := σ 2) sep a.1 b.1 a.2 b.2

theorem all_lines (sep : Separated Φ) {basis : List Connective} {lines : List Form}
    (der : Derivation ((shoenfield basis).Infers (fun A => ∃ C ∈ Φ, A.IsClause C)) lines)
    (depth : ∀ A ∈ lines, Low A) : ∀ A ∈ lines, Cert Φ A := by
  refine der.forall_mem_within fun ps A inf m earlier old => ?_
  cases inf with
  | hypothesis hyp =>
    obtain ⟨C,hc,e⟩ := hyp
    exact hypothesis sep hc e
  | @rule r σ mem =>
    rcases List.mem_append.mp mem with hr | hr
    · exact core sep hr σ (depth _ m) fun B hB => ⟨depth _ (earlier hB), old _ hB⟩
    · obtain ⟨c,_,inc⟩ := List.mem_flatMap.mp hr
      exact defining sep inc σ (depth _ m)

theorem no_depth_one (sep : Separated Φ) (basis : List Connective) (lines : List Form)
    (refute : (shoenfield basis).Refutation Φ lines)
    (depth : ∀ A ∈ lines, A.alternations ≤ 1) : False := by
  have bot := all_lines sep refute.1 depth _ refute.2
  have empty : (Formula.const (V := Nat) false).vars ⊆ [0,0] := List.nil_subset _
  have nope := bot.inside ((sep.pair 0 0).down empty) (fun _ => false) ((sep.small 0 0).down empty)
  cases nope

#print axioms tail_and_left
#print axioms tail_and_right
#print axioms deep_and
#print axioms deep_imp
#print axioms defining
#print axioms core
#print axioms all_lines
#print axioms no_depth_one
#print axioms ProofSystems.Frege.shoenfield_complete
end Bare171
