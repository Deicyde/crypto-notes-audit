import Std
import Shared.Complexity.Definitions.Formula

/-! A minimum-size certificate for padding by a disjoint clause.
The syntax, literal count and evaluator come directly from the source. -/
namespace Menu
open Complexity
abbrev Fn (α : Type) := (α → Bool) → Bool

variable {α β : Type}

def Minimum (f : Fn α) (s : Nat) : Prop :=
  (∃ F : DeMorganFormula α, F.eval = f ∧ F.size = s) ∧
  ∀ G : DeMorganFormula α, G.eval = f → s ≤ G.size

def substLeaf (r : α → β ⊕ Bool) : DeMorganFormula α → DeMorganFormula β
  | .const b => .const b
  | .lit i b =>
    match r i with
    | .inr x => .const (x == b)
    | .inl j => .lit j b
  | .and F G => .and (substLeaf r F) (substLeaf r G)
  | .or F G => .or (substLeaf r F) (substLeaf r G)

def rename (r : α → β) := substLeaf (fun i => .inl (r i))

def left (y : β → Bool) := substLeaf (fun i : α ⊕ β =>
  match i with | .inl a => .inl a | .inr b => .inr (y b))

def right (x : α → Bool) := substLeaf (fun i : α ⊕ β =>
  match i with | .inl a => .inr (x a) | .inr b => .inl b)

theorem rename_ok (r : α → β) (F : DeMorganFormula α) (z : β → Bool) :
    (rename r F).eval z = F.eval (z ∘ r) ∧ (rename r F).size = F.size := by
  unfold rename
  induction F with
  | const => exact ⟨rfl, rfl⟩
  | lit i b => cases b <;> exact ⟨rfl, rfl⟩
  | and _ _ a b | or _ _ a b =>
    simp [substLeaf, DeMorganFormula.eval, DeMorganFormula.size, a, b]

theorem split_ok (x : α → Bool) (y : β → Bool) (F : DeMorganFormula (α ⊕ β)) :
    (left y F).eval x = F.eval (Sum.elim x y) ∧
    (right x F).eval y = F.eval (Sum.elim x y) ∧
    (left y F).size + (right x F).size = F.size := by
  unfold left right
  induction F with
  | const => exact ⟨rfl, rfl, rfl⟩
  | lit i b => cases i <;> cases b <;> exact ⟨rfl, rfl, rfl⟩
  | and _ _ a b | or _ _ a b =>
    simp only [substLeaf, DeMorganFormula.eval, DeMorganFormula.size, a.1, a.2.1, b.1, b.2.1]
    have h := a.2.2
    have k := b.2.2
    simp only [true_and]
    omega

def gate (unit a b : Bool) := if unit then a && b else a || b
def join (unit : Bool) (f : Fn α) (g : Fn β) : Fn (α ⊕ β) :=
  fun z => gate unit (f (z ∘ Sum.inl)) (g (z ∘ Sum.inr))

theorem add_exact {f : Fn α} {g : Fn β} {s t : Nat} {u : Bool}
    (a : Minimum f s) (b : Minimum g t) {x : α → Bool} {y : β → Bool}
    (hx : f x = u) (hy : g y = u) : Minimum (join u f g) (s+t) := by
  obtain ⟨⟨F, rfl, rfl⟩, hf⟩ := a
  obtain ⟨⟨G, rfl, rfl⟩, hg⟩ := b
  let L := rename (Sum.inl : α → α ⊕ β) F
  let R := rename (Sum.inr : β → α ⊕ β) G
  constructor
  · refine ⟨if u then .and L R else .or L R, ?_, ?_⟩
    · funext z
      have e₁ := (rename_ok (Sum.inl : α → α ⊕ β) F z).1
      have e₂ := (rename_ok (Sum.inr : β → α ⊕ β) G z).1
      cases u <;> simp [DeMorganFormula.eval, L, R, join, gate, e₁, e₂]
    · have e₁ := (rename_ok (Sum.inl : α → α ⊕ β) F (Sum.elim x y)).2
      have e₂ := (rename_ok (Sum.inr : β → α ⊕ β) G (Sum.elim x y)).2
      cases u <;> simp [DeMorganFormula.size, L, R, e₁, e₂]
  · intro H eq
    rw [← (split_ok x y H).2.2]
    apply Nat.add_le_add
    · apply hf
      funext z
      rw [(split_ok z y H).1, eq]
      change gate u (F.eval z) (G.eval y) = _
      rw [hy]
      cases u <;> simp [gate]
    · apply hg
      funext z
      rw [(split_ok x z H).2.1, eq]
      change gate u (F.eval x) (G.eval z) = _
      rw [hx]
      cases u <;> simp [gate]

def Vars : Nat → Type
  | 0 => Unit
  | i+1 => Vars i ⊕ Unit

def clause : (i : Nat) → Fn (Vars i)
  | 0 => fun z => z ()
  | i+1 => join true (clause i) (fun z : Unit → Bool => z ())

theorem clause_all (i : Nat) (z : Vars i → Bool) : clause i z = true ↔ ∀ a, z a = true := by
  induction i with
  | zero => exact ⟨fun h => fun | () => h, fun h => h ()⟩
  | succ i ih =>
    change (clause i (fun a => z (.inl a)) && z (.inr ())) = true ↔ _
    rw [Bool.and_eq_true, ih]
    exact ⟨fun h => fun | .inl a => h.1 a | .inr () => h.2,
      fun h => ⟨fun a => h (.inl a), h (.inr ())⟩⟩

theorem const_zero (F : DeMorganFormula α) (h : F.size = 0) (x y : α → Bool) :
    F.eval x = F.eval y := by
  induction F with
  | const => rfl
  | lit => simp [DeMorganFormula.size] at h
  | and _ _ a b | or _ _ a b =>
    simp only [DeMorganFormula.size, Nat.add_eq_zero_iff] at h
    simp only [DeMorganFormula.eval, a h.1, b h.2]

theorem atom : Minimum (fun z : Unit → Bool => z ()) 1 := by
  refine ⟨⟨.lit () true, by funext z; simp [DeMorganFormula.eval], rfl⟩, fun G e => ?_⟩
  apply Nat.one_le_iff_ne_zero.mpr
  intro h
  have k := const_zero G h (fun _ => false) (fun _ => true)
  rw [e] at k
  contradiction

theorem clause_exact (i : Nat) : Minimum (clause i) (i+1) := by
  induction i with
  | zero => exact atom
  | succ i ih =>
    exact add_exact ih atom ((clause_all i (fun _ => true)).mpr (fun _ => rfl))
      (y := fun _ => true) rfl

theorem pad_exact {f : Fn α} {s : Nat} (m : Minimum f s) {x : α → Bool} (hx : f x = false)
    (i : Nat) : Minimum (join false f (clause i)) (s+(i+1)) := by
  apply add_exact m (clause_exact i) hx (y := fun _ => false)
  apply Bool.eq_false_iff.mpr
  intro hc
  have a := (clause_all i _).mp hc
  cases i with
  | zero => exact Bool.false_ne_true (a ())
  | succ => exact Bool.false_ne_true (a (.inr ()))

theorem pad_recover (i : Nat) (ρ : Vars i → Option Bool) (h : ¬∀ a, ρ a = some true)
    (f : Fn α) (x : α → Bool) :
    join false f (clause i) (Sum.elim x (fun a => (ρ a).getD false)) = f x := by
  have aux : clause i (fun a => (ρ a).getD false) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    have k := (clause_all i _).mp hc
    apply h
    intro a
    have t := k a
    cases e : ρ a <;> simp [e] at t ⊢
    exact t
  change gate false (f x) (clause i (fun a => (ρ a).getD false)) = f x
  simp [aux, gate]

-- Homogeneous estimate for pN, 1, the active pair count, and sqrt(E).
theorem survival (r d m e : Nat) (h : 600*d ≤ r)
    (b : r ≤ 9*(m+d)) (k : m ≤ 440*e+32*d) : r ≤ 8000*e := by omega

theorem constant_margin : 144 * 2 * 8000^2 < 20000000000 := by decide

#print axioms add_exact
#print axioms clause_exact
#print axioms pad_exact
#print axioms pad_recover
#print axioms survival
#print axioms constant_margin
end Menu
