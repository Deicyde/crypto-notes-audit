import Std

namespace Matching153

/-- In the split graph, each old vertex has d+1 ports and d links. -/
inductive Node (V : Type) (d : Nat)
  | port (u : V) (i : Fin (d+1))
  | link (u : V) (j : Fin d)

open Node
variable {V : Type} {d : Nat}

def skip (c : Fin (d+1)) (j : Fin d) : Fin (d+1) :=
  ⟨if j.val < c.val then j.val else j.val+1, by split <;> omega⟩

def back (c i : Fin (d+1)) (h : i ≠ c) : Fin d :=
  ⟨if i.val < c.val then i.val else i.val-1, by split <;> omega⟩

theorem skip_ne (c : Fin (d+1)) (j : Fin d) : skip c j ≠ c := by
  intro eq
  have h := congrArg Fin.val eq
  simp only [skip] at h
  split at h <;> omega

theorem back_skip (c : Fin (d+1)) (j : Fin d) (h : skip c j ≠ c) :
    back c (skip c j) h = j := by
  apply Fin.ext
  simp only [skip, back]
  split <;> (try split) <;> omega

theorem skip_back (c i : Fin (d+1)) (h : i ≠ c) : skip c (back c i h) = i := by
  apply Fin.ext
  simp only [skip, back]
  split <;> (try split) <;> omega

def near (i : Fin (d+1)) (j : Fin d) := i.val = j.val ∨ i.val = j.val+1

theorem skip_near (c : Fin (d+1)) (j : Fin d) : near (skip c j) j := by
  simp only [near, skip]
  split <;> omega

theorem near_colors (i : Fin (d+1)) (j : Fin d) (h : near i j) :
    (∃ c, skip c j = i) ∧ (∃ c, skip c j ≠ i) := by
  let a : Fin (d+1) := ⟨0, by omega⟩
  let b : Fin (d+1) := ⟨d, by omega⟩
  have ha : (skip a j).val = j.val+1 := by simp [skip, a]
  have hb : (skip b j).val = j.val := by simp [skip, b, j.isLt]
  rcases h with f | f
  · exact ⟨⟨b, by omega⟩, a, by omega⟩
  · exact ⟨⟨a, by omega⟩, b, by omega⟩

/-- The four cases of split σ Set.univ in Graph/DegreeThree.lean. -/
def edge (σ : Fin (d+1) → V → V) : Node V d → Node V d → Prop
  | .port u i, .port w k => i = k ∧ σ i u = w
  | .port u i, .link w j => u = w ∧ near i j
  | .link u j, .port w i => u = w ∧ near i j
  | .link _ _, .link _ _ => False

/-- Select the same external color at every old vertex. -/
def partner (σ : Fin (d+1) → V → V) (c : Fin (d+1)) : Node V d → Node V d
  | .port u i => if h : i = c then .port (σ c u) c else .link u (back c i h)
  | .link u j => .port u (skip c j)

theorem inverse (σ τ : Fin (d+1) → V → V) (inv : ∀ c u, τ c (σ c u) = u)
    (c : Fin (d+1)) (a : Node V d) : partner τ c (partner σ c a) = a := by
  cases a with
  | port u i =>
    by_cases h : i = c
    · subst i
      simp [partner, inv]
    · simp [partner, h, skip_back]
  | link u j => simp [partner, skip_ne, back_skip]

theorem inside (σ : Fin (d+1) → V → V) (c : Fin (d+1)) (a : Node V d) :
    edge σ a (partner σ c a) := by
  cases a with
  | port u i =>
    by_cases h : i = c
    · subst i
      simp [partner, edge]
    · simp only [partner, dite_eq_right h, edge, true_and]
      have := skip_near c (back c i h)
      rw [skip_back] at this
      exact this
  | link u j => exact ⟨rfl, skip_near c j⟩

theorem port_link (σ : Fin (d+1) → V → V) (c i : Fin (d+1)) (u : V) (j : Fin d) :
    partner σ c (.port u i) = .link u j ↔ skip c j = i := by
  by_cases h : i = c
  · subst i
    simp [partner, skip_ne]
  · simp only [partner, dite_eq_right h, Node.link.injEq, true_and]
    constructor
    · intro hj
      rw [← hj, skip_back]
    · intro hi
      subst i
      exact back_skip _ _ _

theorem both (σ : Fin (d+1) → V → V) (hd : 1 ≤ d)
    (a b : Node V d) (h : edge σ a b) :
    (∃ c, partner σ c a = b) ∧ (∃ c, partner σ c a ≠ b) := by
  cases a <;> cases b
  case port.port u i w k =>
    obtain ⟨rfl, rfl⟩ := h
    let j : Fin (d+1) := ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩
    have diff : i ≠ j := by
      intro eq
      have h := congrArg Fin.val eq
      simp only [j] at h
      split at h <;> omega
    exact ⟨⟨i, by simp [partner]⟩, j, by simp [partner, diff]⟩
  case port.link u i w j =>
    obtain ⟨rfl, hnear⟩ := h
    obtain ⟨⟨c, hc⟩, c', hc'⟩ := near_colors i j hnear
    exact ⟨⟨c, (port_link ..).mpr hc⟩, c', fun he => hc' ((port_link ..).mp he)⟩
  case link.port u j w i =>
    obtain ⟨rfl, hnear⟩ := h
    obtain ⟨⟨c, hc⟩, c', hc'⟩ := near_colors i j hnear
    exact ⟨⟨c, by simp [partner, hc]⟩, c', by simp [partner, hc']⟩
  case link.link => exact False.elim h

#print axioms near_colors
#print axioms inverse
#print axioms inside
#print axioms both

abbrev Graph (W : Type) := W → W → Prop

def single {W : Type} (f : W → W) : Graph W := fun a b => f a = b

def delete {W : Type} (X : Graph W) (a b : W) : Graph W :=
  fun u v => X u v ∧ ¬(u = a ∧ v = b)

/-- These are the only two kinds of inputs we need from the separation promise.
    An isolated right vertex witnesses surplus one via L = ∅ and R = {b}. -/
structure Test {W : Type} (Γ : Graph W) (accept : Graph W → Prop) : Prop where
  yes : ∀ f g : W → W, (∀ a, g (f a) = a) → (∀ b, f (g b) = b) →
    (∀ a, Γ a (f a)) → accept (single f)
  no : ∀ X : Graph W, (∀ a b, X a b → Γ a b) → (∃ b, ∀ a, ¬X a b) → ¬accept X

/-- Each edge can flip the answer by itself. There is also a positive input omitting it. -/
theorem essential (σ τ : Fin (d+1) → V → V) (left : ∀ c u, τ c (σ c u) = u)
    (right : ∀ c u, σ c (τ c u) = u) (hd : 1 ≤ d)
    (accept : Graph (Node V d) → Prop) (test : Test (edge σ) accept)
    (a b : Node V d) (h : edge σ a b) :
    (∃ X, (∀ u v, X u v → edge σ u v) ∧ X a b ∧ accept X ∧ ¬accept (delete X a b)) ∧
    (∃ Y, (∀ u v, Y u v → edge σ u v) ∧ ¬Y a b ∧ accept Y) := by
  have ok (c) := test.yes (partner σ c) (partner τ c)
    (inverse σ τ left c) (inverse τ σ right c) (inside σ c)
  have sub (c u v) (hv : single (partner σ c) u v) : edge σ u v := hv ▸ inside σ c u
  obtain ⟨⟨c,hc⟩,c',hc'⟩ := both σ hd a b h
  refine ⟨⟨single (partner σ c), sub c, hc, ok c, ?_⟩,
          single (partner σ c'), sub c', hc', ok c'⟩
  apply test.no _ (fun u v hx => sub c u v hx.1)
  refine ⟨b, fun u hu => hu.2 ⟨?_, rfl⟩⟩
  calc u = partner τ c (partner σ c u) := (inverse σ τ left c u).symm
       _ = partner τ c (partner σ c a) := congrArg (partner τ c) (Eq.trans hu.1 hc.symm)
       _ = a := inverse σ τ left c a

#print axioms essential
end Matching153

namespace Matching153
open Node
variable {V : Type} {d : Nat}

/-- Per old vertex there are d+1 external edges and four blocks of d internal edges. -/
inductive Code (V : Type) (d : Nat)
  | external (u : V) (c : Fin (d+1))
  | fromPort (u : V) (j : Fin d) (upper : Bool)
  | toPort (u : V) (j : Fin d) (upper : Bool)

def slot (j : Fin d) (b : Bool) : Fin (d+1) := ⟨j.val + (if b then 1 else 0), by split <;> omega⟩

def decode (σ : Fin (d+1) → V → V) : Code V d → Node V d × Node V d
  | .external u i => (.port u i, .port (σ i u) i)
  | .fromPort u j b => (.port u (slot j b), .link u j)
  | .toPort u j b => (.link u j, .port u (slot j b))

theorem slot_unique (j : Fin d) (a b : Bool) (h : slot j a = slot j b) : a = b := by
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp [slot] at hv ⊢

theorem decode_inj (σ : Fin (d+1) → V → V) (a b : Code V d)
    (h : decode σ a = decode σ b) : a = b := by
  cases a <;> cases b <;> simp only [decode, Prod.mk.injEq, Node.port.injEq, Node.link.injEq,
    Code.external.injEq, Code.fromPort.injEq, Code.toPort.injEq] at h ⊢ <;> grind [slot_unique]

theorem decoded (σ : Fin (d+1) → V → V) (a b : Node V d) :
    edge σ a b ↔ ∃ k, decode σ k = (a,b) := by
  constructor
  · intro h
    cases a <;> cases b
    case port.port u i w k =>
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨.external u i, rfl⟩
    case port.link u i w j =>
      obtain ⟨rfl, left | right⟩ := h
      · exact ⟨.fromPort u j false, by simp [decode, slot, Fin.ext_iff, left]⟩
      · exact ⟨.fromPort u j true, by simp [decode, slot, Fin.ext_iff, right]⟩
    case link.port u j w i =>
      obtain ⟨rfl, left | right⟩ := h
      · exact ⟨.toPort u j false, by simp [decode, slot, Fin.ext_iff, left]⟩
      · exact ⟨.toPort u j true, by simp [decode, slot, Fin.ext_iff, right]⟩
    case link.link => exact False.elim h
  · rintro ⟨k,hk⟩
    have good : edge σ (decode σ k).1 (decode σ k).2 := by
      cases k with
      | external => exact ⟨rfl,rfl⟩
      | fromPort u j b => cases b <;> simp [decode, edge, near, slot]
      | toPort u j b => cases b <;> simp [decode, edge, near, slot]
    rw [hk] at good
    exact good

#print axioms decode_inj
#print axioms decoded
end Matching153
