import Std

/- Prenex Boolean semantics with the assignment given in binder order.
   A slot records whether its quantifier is universal and whether it is retained. -/
namespace Canonical

def game : List Bool → (List Bool → Prop) → Prop
  | [], P => P []
  | q::qs, P =>
    if q then ∀ b : Bool, game qs (fun xs => P (b::xs))
         else ∃ b : Bool, game qs (fun xs => P (b::xs))

def keepQ : List (Bool × Bool) → List Bool
  | [] => []
  | (q,k)::qs => if k then q :: keepQ qs else keepQ qs

def keepX : List (Bool × Bool) → List Bool → List Bool
  | (_,k)::qs, x::xs => if k then x :: keepX qs xs else keepX qs xs
  | _, _ => []

theorem trim (slots : List (Bool × Bool)) (F : List Bool → Prop) :
    game (slots.map Prod.fst) (fun xs => F (keepX slots xs)) ↔ game (keepQ slots) F := by
  induction slots generalizing F with
  | nil => rfl
  | cons pair slots ih =>
    rcases pair with ⟨q,k⟩
    cases q <;> cases k <;> simp only [List.map_cons, game, keepX, keepQ, Bool.false_eq_true,
        ite_false, ite_true]
    · simp [ih F]
    · exact exists_congr (fun x => ih (fun xs => F (x::xs)))
    · simp [ih F]
    · exact forall_congr' (fun x => ih (fun xs => F (x::xs)))

theorem tail_rule (front back : List Bool) (G : List Bool → Prop) :
    game (front ++ back) G ↔ game front (fun xs => game back (fun ys => G (xs ++ ys))) := by
  induction front generalizing G with
  | nil => rfl
  | cons q qs ih =>
    cases q <;> simp only [List.cons_append,game,Bool.false_eq_true,ite_false,ite_true]
    · exact exists_congr (fun x => ih (fun xs => G (x::xs)))
    · exact forall_congr' (fun x => ih (fun xs => G (x::xs)))

/-- Last two binders are p (existential) and q (universal), in either order.
    Choosing p true makes the guards and padding hold independently of q. -/
theorem guards (b : Bool) (P : Prop) (G : Bool → Bool → Prop)
    (necessary : ∀ p q, G p q → P) (sufficient : P → ∀ q, G true q) :
    (if b then ∀ q, ∃ p, G p q else ∃ p, ∀ q, G p q) ↔ P := by
  cases b
  · change (∃ p, ∀ q, G p q) ↔ P
    exact ⟨fun ⟨p,hp⟩ => necessary p false (hp false), fun h => ⟨true,sufficient h⟩⟩
  · change (∀ q, ∃ p, G p q) ↔ P
    constructor
    · intro h
      obtain ⟨p,hp⟩ := h false
      exact necessary p false hp
    · exact fun h q => ⟨true,sufficient h q⟩

/-- At every assignment, split a clause into its two extensions by a new name. -/
theorem split_clause (C : Prop) (y : Bool) :
    ((C ∨ y = false) ∧ (C ∨ y = true)) ↔ C := by
  cases y <;> simp

theorem congr_game (qs : List Bool) (F G : List Bool → Prop)
    (h : ∀ xs, xs.length = qs.length → (F xs ↔ G xs)) :
    game qs F ↔ game qs G := by
  induction qs generalizing F G with
  | nil => exact h [] rfl
  | cons q qs ih =>
    have step (x : Bool) := ih (fun xs => F (x::xs)) (fun xs => G (x::xs))
      (fun xs hx => h (x::xs) (by simp [hx]))
    cases q
    · exact exists_congr step
    · exact forall_congr' step

def endBits (b p q : Bool) := if b then [q,p] else [p,q]

theorem transfer (slots : List (Bool × Bool)) (b : Bool) (F G : List Bool → Prop)
    (necessary : ∀ xs, xs.length = slots.length → ∀ p q,
      G (xs ++ endBits b p q) → F (keepX slots xs))
    (sufficient : ∀ xs, xs.length = slots.length → F (keepX slots xs) →
      ∀ q, G (xs ++ endBits b true q)) :
    game (slots.map Prod.fst ++ [b,!b]) G ↔ game (keepQ slots) F := by
  rw [tail_rule]
  refine Iff.trans (congr_game _ _ _ ?_) (trim slots F)
  intro xs hx
  rw [List.length_map] at hx
  have same := guards b (F (keepX slots xs)) (fun p q => G (xs ++ endBits b p q))
    (necessary xs hx) (sufficient xs hx)
  cases b <;> exact same

#print axioms congr_game
#print axioms trim
#print axioms tail_rule
#print axioms guards
#print axioms split_clause
#print axioms transfer
end Canonical
