import Rank

namespace Audit166.Binary

variable {H B : Type}

/-- The distinguished lanes are z=0, o=1. The permutation g is the inverse
    rotation followed by the swap when acting on lane sets on the right. -/
structure Shift (H : Type) where
  z : H
  o : H
  diff : z ≠ o
  g : H → H
  back : H → H
  left : ∀ i, back (g i) = i
  right : ∀ i, g (back i) = i
  fix : back o = o

variable (d : Shift H)

def extra (S : Mask H) : Mask H := fun i => S i ∨ (S d.z ∧ i = d.o)
def drop (S : Mask H) : Mask H := fun i => S (d.back i) ∧ d.back i ≠ d.z
def isolated (S : Mask H) := S d.z ∧ S (d.g d.z) ∧ ¬S d.o

def retreat : Nat → H → H
  | 0, i => i
  | n+1, i => retreat n (d.back i)

def walk (S : Mask H) : Nat → Mask H
  | 0 => S
  | n+1 => drop d (walk S n)

def covers (L : Nat) := ∀ i, i ≠ d.o → ∃ n, 1 ≤ n ∧ n ≤ L ∧ retreat d n i = d.z

theorem walk_keep (S : Mask H) (n : Nat) (h : S d.o) : walk d S n d.o := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [walk,drop,d.fix]
    exact ⟨ih,Ne.symm d.diff⟩

theorem walk_avoid (S : Mask H) (n : Nat) (i : H) (h : walk d S n i) :
    ∀ k, 1 ≤ k → k ≤ n → retreat d k i ≠ d.z := by
  induction n generalizing i with
  | zero => intros; omega
  | succ n ih =>
    intro k lo hi
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact h.2
      | succ k => exact ih _ h.1 _ (by omega) (by omega)

theorem walk_end {L : Nat} (hc : covers d L) (S : Mask H) (h : S d.o) :
    walk d S L = fun i => i = d.o := by
  funext i
  apply propext
  constructor
  · intro left
    apply Classical.byContradiction
    intro ne
    obtain ⟨k,lo,hi,eq⟩ := hc i ne
    exact walk_avoid d S L i left k lo hi eq
  · rintro rfl
    exact walk_keep d S L h

theorem extra_safe (S : Mask H) : ¬isolated d (extra d S) := by
  rintro ⟨hz,_,no⟩
  rcases hz with z|⟨z,_⟩ <;> exact no (Or.inr ⟨z,rfl⟩)

theorem drop_safe (S : Mask H) : ¬drop d S (d.g d.z) := by
  intro h
  exact h.2 (d.left d.z)

theorem extra_same {S : Mask H} (h : S d.o ∨ ¬S d.z) : extra d S = S := by
  funext i
  apply propext
  constructor
  · rintro (m|⟨z,rfl⟩)
    · exact m
    · exact h.resolve_right (fun nz => nz z)
  · exact Or.inl

/-- After the first bit 0 identifies the two column copies, the rows with
    first bit 1 impose exactly these equalities. The only freedom is at the
    isolated vertices. This statement also works for non-numeric labels. -/
theorem kernel {L : Nat} (hc : covers d L) (b : Mask H → B) :
    (∀ S, b (extra d S) = b (drop d S)) ↔
    (∀ S, ¬isolated d S → b S = b (fun _ => False)) := by
  constructor
  · intro edge
    have base : b (fun i => i = d.o) = b (fun _ => False) := by
      let Z : Mask H := fun i => i = d.z
      have emp : drop d Z = fun _ => False := by
        funext i
        apply propext
        exact ⟨fun h => h.2 h.1,False.elim⟩
      have zero : b (extra d Z) = b (fun _ => False) := by rw [edge,emp]
      have hv : extra d Z d.o := Or.inr ⟨rfl,rfl⟩
      have eq (n : Nat) : b (walk d (extra d Z) n) = b (fun _ => False) := by
        induction n with
        | zero => exact zero
        | succ n ih =>
          rw [walk,←edge,extra_same d (Or.inl (walk_keep d _ _ hv)),ih]
      rw [← walk_end d hc _ hv]
      exact eq L
    have reach (S : Mask H) (so : S d.o) : b S = b (fun _ => False) := by
      have eq (n : Nat) : b S = b (walk d S n) := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [walk,←edge,extra_same d (Or.inl (walk_keep d _ _ so))]
          exact ih
      rw [eq L,walk_end d hc S so,base]
    have missing (S : Mask H) (miss : ¬S (d.g d.z)) : b S = b (fun _ => False) := by
      let T : Mask H := fun i => S (d.g i) ∨ i = d.z
      have e : drop d T = S := by
        funext i
        apply propext
        constructor
        · rintro ⟨hi,ne⟩
          have m := hi.resolve_right ne
          rwa [d.right] at m
        · intro si
          refine ⟨Or.inl (by rw [d.right]; exact si),?_⟩
          intro h
          have := d.right i
          rw [h] at this
          exact miss (this.symm ▸ si)
      rw [← e,← edge]
      exact reach _ (Or.inr ⟨Or.inr rfl,rfl⟩)
    intro S ok
    by_cases so : S d.o
    · exact reach S so
    by_cases sz : S d.z
    · exact missing S (fun sg => ok ⟨sz,sg,so⟩)
    have move := edge S
    rw [extra_same d (Or.inr sz)] at move
    exact move.trans (missing _ (drop_safe d S))
  · intro supp S
    exact (supp _ (extra_safe d S)).trans (supp _ (fun h => drop_safe d S h.2.1)).symm

#print axioms walk_keep
#print axioms walk_avoid
#print axioms walk_end
#print axioms extra_safe
#print axioms drop_safe
#print axioms extra_same
#print axioms kernel

end Audit166.Binary
