import Tree

namespace Critical169
open Tree
variable {X : Type}

/-- Occurrences, including the location in the tree. -/
inductive Gap : Tree X → Type
  | body (u : Clause X) : Gap (.leaf u)
  | gate (u : Clause X) (i : Fin u.n) : Gap (.leaf u)
  | seek (l r : Tree X) : Gap (.fork l r)
  | exclude (l r : Tree X) : Gap (.fork l r)
  | sendL (l r : Tree X) : Gap (.fork l r)
  | sendR (l r : Tree X) : Gap (.fork l r)
  | left {l r : Tree X} (j : Gap l) : Gap (.fork l r)
  | right {l r : Tree X} (j : Gap r) : Gap (.fork l r)

/-- At the root the first link is vacuous and not printed. -/
def available {T : Tree X} : Gap T → Prop → Prop
  | .seek .., t => t
  | _, _ => True

theorem active {T : Tree X} (j : Gap T) : available j True := by
  cases j <;> exact True.intro

/-- Evaluate the very same clauses, omitting the chosen occurrence. -/
def erased (x : X) : {T : Tree X} → Gap T → Prop → Prop → Prop
  | _, .body u, s, t => ∀ i, t → u.lit i x → s
  | _, .gate u i, s, t => (s ∨ u.holds x) ∧ ∀ j, j ≠ i → t → u.lit j x → s
  | _, .seek l r, s, _ => ∃ a b c d : Prop,
      (b → d → s) ∧ (a → s ∨ d) ∧ (c → s ∨ b) ∧ fits x l a b ∧ fits x r c d
  | _, .exclude l r, s, t => ∃ a b c d : Prop,
      (t → b ∨ d) ∧ (a → s ∨ d) ∧ (c → s ∨ b) ∧ fits x l a b ∧ fits x r c d
  | _, .sendL l r, s, t => ∃ a b c d : Prop,
      (t → b ∨ d) ∧ (b → d → s) ∧ (c → s ∨ b) ∧ fits x l a b ∧ fits x r c d
  | _, .sendR l r, s, t => ∃ a b c d : Prop,
      (t → b ∨ d) ∧ (b → d → s) ∧ (a → s ∨ d) ∧ fits x l a b ∧ fits x r c d
  | _, .left (r := r) j, s, t => ∃ a b c d : Prop,
      link s t a b c d ∧ erased x j a b ∧ fits x r c d
  | _, .right (l := l) j, s, t => ∃ a b c d : Prop,
      link s t a b c d ∧ fits x l a b ∧ erased x j c d

theorem breakOne [Nonempty X] {T : Tree X} (j : Gap T) (ok : ready T) (t : Prop)
    (seekable : t → ∃ x, allAt x T) (avail : available j t) :
    ∃ x, erased x j False t := by
  induction j generalizing t with
  | body u =>
    obtain ⟨x,h⟩ := ok.1
    exact ⟨x,fun i _ hi => h ⟨i,hi⟩⟩
  | gate u i =>
    obtain ⟨x,h,rest⟩ := ok.2 i
    exact ⟨x,.inr ⟨i,h⟩,fun j ne _ => rest j ne⟩
  | seek l r =>
    obtain ⟨x,h⟩ := seekable avail
    exact ⟨x,False,False,False,False,fun h => h.elim,fun h => h.elim,fun h => h.elim,
      (root x l).2 h.1,(root x r).2 h.2⟩
  | exclude l r =>
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨x,True,True,True,True,fun _ => .inl trivial,fun _ => .inr trivial,
      fun _ => .inr trivial,skip x l _,skip x r _⟩
  | sendL l r =>
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨x,True,True,True,False,fun _ => .inl trivial,fun _ => id,
      fun _ => .inr trivial,skip x l _,skip x r _⟩
  | sendR l r =>
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨x,True,False,True,True,fun _ => .inr trivial,fun h => h.elim,
      fun _ => .inr trivial,skip x l _,skip x r _⟩
  | @left l r j ih =>
    obtain ⟨x,h⟩ := ih ok.1.2 True (fun _ => ok.1.1) (active j)
    exact ⟨x,False,True,True,False,⟨fun _ => .inl trivial,fun _ => id,
      fun p => p.elim,fun _ => .inr trivial⟩,h,skip x r _⟩
  | @right l r j ih =>
    obtain ⟨x,h⟩ := ih ok.2.2 True (fun _ => ok.2.1) (active j)
    exact ⟨x,True,False,False,True,⟨fun _ => .inr trivial,fun p => p.elim,
      fun _ => .inr trivial,fun p => p.elim⟩,skip x l _,h⟩

theorem rootCritical [Nonempty X] (T : Tree X) (ok : ready T)
    (no : ∀ x, ¬ allAt x T) :
    (∀ x, ¬ fits x T False False) ∧
    (∀ j : Gap T, available j False → ∃ x, erased x j False False) :=
  ⟨fun x h => no x ((root x T).1 h), fun j => breakOne j ok False (fun h => h.elim)⟩

#print axioms active
#print axioms breakOne
#print axioms rootCritical
end Critical169
