import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! A three-element idempotent algebra cannot preserve all three two-block
partitions with a Taylor operation. -/

namespace TractableCSP.Local141
open Finset
abbrev Color := Fin 3
variable {n : ℕ} {f : (Fin n → Color) → Color}

def Separates (f : (Fin n → Color) → Color) : Prop :=
  ∀ (a : Color) (x y : Fin n → Color), (∀ i, x i = a ↔ y i = a) → (f x = a ↔ f y = a)

def Idem (f : (Fin n → Color) → Color) : Prop := ∀ a, f (fun _ => a) = a

def Wins (f : (Fin n → Color) → Color) (S : Finset (Fin n)) : Prop :=
  f (fun i => if i ∈ S then 0 else 1) = 0

theorem present (h : Separates f) (e : Idem f) (x : Fin n → Color) :
    ∃ i, x i = f x := by
  by_contra! miss
  obtain ⟨b,hb⟩ := (show ∀ a : Color, ∃ b : Color, b ≠ a by decide) (f x)
  exact hb ((e b).symm.trans ((h (f x) x (fun _ => b) (by intro i; simp [miss i,hb])).mp rfl))

theorem two (h : Separates f) (e : Idem f) (S : Finset (Fin n)) (a b : Color) (ne : a ≠ b) :
    let x := fun i => if i ∈ S then a else b
    f x = a ↔ f x ≠ b := by
  intro x
  constructor
  · exact fun ha hb => ne (ha.symm.trans hb)
  · intro nb
    obtain ⟨i,hi⟩ := present h e x
    unfold x at hi
    split at hi
    · exact hi.symm
    · exact (nb hi.symm).elim

theorem winner (h : Separates f) (e : Idem f) (S : Finset (Fin n)) (a : Color)
    (x : Fin n → Color) (hx : ∀ i, x i = a ↔ i ∈ S) : f x = a ↔ Wins f S := by
  obtain ⟨b,ba,bz⟩ := (show ∀ c : Color, ∃ b : Color, b ≠ c ∧ b ≠ 0 by decide) a
  let y : Fin n → Color := fun i => if i ∈ S then a else b
  let z : Fin n → Color := fun i => if i ∈ S then 0 else b
  have xy := h a x y (by intro i; rw [hx]; simp [y,ba])
  have yz := h b y z (by intro i; by_cases hi : i ∈ S <;> simp [hi,y,z,ba.symm,bz.symm])
  have zt := h 0 z (fun i => if i ∈ S then 0 else 1)
    (by intro i; by_cases hi : i ∈ S <;> simp [z,hi,bz])
  exact xy.trans ((two h e S a b ba.symm).trans
    (yz.not.trans ((two h e S 0 b bz.symm).symm.trans zt)))

theorem keep_one (h : Separates f) (e : Idem f) (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S)
    (win : Wins f (insert i S)) : Wins f {i} ∨ Wins f S := by
  let t : Fin n → Color := fun j => if j = i then 0 else if j ∈ S then 1 else 2
  have left := winner h e {i} 0 t (by
    intro j
    by_cases hji : j = i <;> by_cases hj : j ∈ S <;> simp [hji,hj,t])
  have right := winner h e S 1 t (by
    intro j
    by_cases hji : j = i
    · subst j; simp [hi,t]
    · by_cases hj : j ∈ S <;> simp [hji,hj,t])
  have out : f t ≠ 2 := by
    let u : Fin n → Color := fun j => if j ∈ insert i S then 0 else 2
    have hu : f u = 0 := (winner h e (insert i S) 0 u (by intro j; by_cases he : j = i <;> by_cases hj : j ∈ S <;> simp [u,he,hj])).mpr win
    have ht := h 2 t u (by
      intro j
      by_cases hji : j = i <;> by_cases hj : j ∈ S <;> simp [t,u,hji,hj])
    intro eq
    exact (by decide : (0:Color) ≠ 2) (hu.symm.trans (ht.mp eq))
  rw [← left,← right]
  exact (show ∀ a : Color, a ≠ 2 → a = 0 ∨ a = 1 by decide) _ out

theorem dictator (h : Separates f) (e : Idem f) : ∃ i, ∀ x, f x = x i := by
  have pick (S : Finset (Fin n)) (win : Wins f S) : ∃ i, Wins f {i} := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Wins,notMem_empty,↓reduceIte] at win
      exact False.elim ((by decide : (1:Color) ≠ 0) ((e 1).symm.trans win))
    | insert j T hj ih =>
      rcases keep_one h e j T hj win with first | rest
      · exact ⟨j,first⟩
      · exact ih rest
  obtain ⟨i,hi⟩ := pick univ (by simpa only [Wins,mem_univ,↓reduceIte] using e 0)
  refine ⟨i,fun x => ?_⟩
  by_contra diff
  let T := univ.filter (fun j => x j = f x)
  have miss : i ∉ T := by simp [T,Ne.symm diff]
  let y : Fin n → Color := fun j => if j = i then 0 else if j ∈ T then 1 else 2
  have hy0 : f y = 0 := (winner h e {i} 0 y (by
    intro j
    by_cases hji : j = i <;> by_cases hj : j ∈ T <;> simp [y,hji,hj])).mpr hi
  have hy1 : f y = 1 := (winner h e T 1 y (by
    intro j
    by_cases hji : j = i
    · subst j; simp [y,miss]
    · by_cases hj : j ∈ T <;> simp [y,hji,hj])).mpr
      ((winner h e T (f x) x (by intro j; simp [T])).mp rfl)
  exact (by decide : (0:Color) ≠ 1) (hy0.symm.trans hy1)

#print axioms present
#print axioms two
#print axioms winner
#print axioms keep_one
#print axioms dictator
end TractableCSP.Local141
