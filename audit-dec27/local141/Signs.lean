import Local
import Cuts

/-! Rounded singleton weights. Pick one fixing test first and read each
coordinate at its first test taking value zero or one. -/
namespace TractableCSP.Local141
open Finset Classical

theorem no_three_cuts {n : ℕ} {f : (Fin n → Color) → Color}
    (e : Idem f) (h : IsTaylor f) : ¬ Separates f := by
  intro all
  obtain ⟨i,hi⟩ := dictator all e
  obtain ⟨p,q,hp,hq,he⟩ := h.2 i
  have eq := he 0 1
  rw [hi,hi] at eq
  simp [hp,hq] at eq

section Indicator
variable {R : Type} [CommRing R] [Nontrivial R]

def Hit (x : ℕ → R) (i : ℕ) := x i = 0 ∨ x i = 1

noncomputable def first (x : ℕ → R) : ℕ :=
  if h : ∃ i, Hit x i then Nat.find h else 0

noncomputable def bit (x : ℕ → R) : ℤ := if x (first x) = 1 then 1 else 0

omit [Nontrivial R] in
theorem binary (x : ℕ → R) : bit x = 0 ∨ bit x = 1 := by unfold bit; split <;> simp

omit [Nontrivial R] in
theorem first_zero {x : ℕ → R} (h : Hit x 0) : first x = 0 := by
  unfold first
  rw [dite_eq_left (show ∃ i, Hit x i from ⟨_,h⟩)]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' _ h)

theorem on_zero {x : ℕ → R} (h : x 0 = 0) : bit x = 0 := by
  simp [bit, first_zero (Or.inl h : Hit x 0), h]

omit [Nontrivial R] in
theorem on_one {x : ℕ → R} (h : x 0 = 1) : bit x = 1 := by
  simp [bit, first_zero (Or.inr h : Hit x 0), h]

theorem complementary {x y : ℕ → R} (h : ∀ i, x i + y i = 1) (hx : ∃ i, Hit x i) :
    bit x + bit y = 1 := by
  have flip (i) : (x i = 0 ↔ y i = 1) ∧ (x i = 1 ↔ y i = 0) := by
    have t := h i
    exact ⟨⟨fun e => by simpa [e] using t, fun e => by simpa [e] using t⟩,
      ⟨fun e => by simpa [e] using t, fun e => by simpa [e] using t⟩⟩
  have same : Hit x = Hit y := by
    funext i
    exact propext (by rw [Hit,Hit,(flip i).1,(flip i).2,or_comm])
  have hi : Hit x (first x) := by
    unfold first
    rw [dite_eq_left hx]
    exact Nat.find_spec hx
  have hf : first x = first y := by unfold first; rw [same]
  unfold bit
  rw [← hf]
  rcases hi with e|e
  · simp [e,(flip (first x)).1.mp e]
  · simp [e,(flip (first x)).2.mp e]

end Indicator

section Reserve
variable {A : Type} [Fintype A] [DecidableEq A]

def corrected (w : A → ℤ) (r a : A) := if a = r then 1 - ∑ b ∈ univ.erase r, w b else w a

theorem normalized (w : A → ℤ) (r : A) : ∑ a, corrected w r a = 1 := by
  rw [← sum_erase_add _ _ (mem_univ r)]
  have eq : ∑ a ∈ univ.erase r, corrected w r a = ∑ a ∈ univ.erase r, w a :=
    sum_congr rfl fun a ha => ite_eq_right (mem_erase.mp ha).1
  rw [eq,corrected,ite_eq_left rfl]
  omega

theorem unchanged {w : A → ℤ} (r : A) (h : ∑ a, w a = 1) : corrected w r = w := by
  funext a
  unfold corrected
  split
  · subst a
    rw [← sum_erase_add _ _ (mem_univ r)] at h
    omega
  · rfl

theorem transport {B : Type} [Fintype B] [DecidableEq B] (f : A ≃ B) (w : A → ℤ)
    (v : B → ℤ) (h : ∀ a, w a = v (f a)) (r a : A) :
    corrected w r a = corrected v (f r) (f a) := by
  have eq : ∑ x ∈ univ.erase r, w x = ∑ y ∈ univ.erase (f r), v y := by
    apply sum_bij' (fun x _ => f x) (fun y _ => f.symm y)
    · simp
    · intro y hy
      simpa [Equiv.symm_apply_eq] using hy
    · simp
    · simp
    · exact fun x _ => h x
  simp only [corrected,eq,Equiv.apply_eq_iff_eq,h a]
end Reserve

#print axioms no_three_cuts
#print axioms binary
#print axioms first_zero
#print axioms on_zero
#print axioms on_one
#print axioms complementary
#print axioms normalized
#print axioms unchanged
#print axioms transport
end TractableCSP.Local141
