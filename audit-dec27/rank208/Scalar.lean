import Table

namespace Rank208
open FourierGrowth

def free (k : ℕ) := [0,3,5,6,9,10,17,20,27,29].contains k
def high (k : ℕ) := [11,13,14,16,19,21,22,23,30].contains k

def pinned {R : Type} [Zero R] [One R] (f : Bits 5 → R) : Prop :=
  ∀ k, k < 32 → free k = false → f (point 5 k) = if high k then 1 else 0

theorem mask_point {k : ℕ} (h : k < 32) : mask 5 (point 5 k) = k := by
  have ok : ∀ i : Fin 32, mask 5 (point 5 i.val) = i.val := by decide +kernel
  exact ok ⟨k,h⟩

def filled {R : Type} [Zero R] [One R] (f : Bits 5 → R) : ℕ → R :=
  let g := fun i => f (point 5 i)
  row 1 (g 0) (g 3) (g 5) (g 6) (g 9) (g 10) (g 17) (g 20) (g 27) (g 29)

theorem representation {R : Type} [Zero R] [One R] {f : Bits 5 → R} (h : pinned f) :
    (fun x => filled f (mask 5 x)) = f := by
  have he (k : ℕ) (hk : k < 32) : filled f k = f (point 5 k) := by
    have entry := h k hk
    interval_cases k <;> first | rfl | exact (entry (by decide)).symm
  funext x
  rw [he _ (mask_lt 5 x), point_mask]

theorem no_scalar (K : Type) [Field K] (f : Bits 5 → Bool) (h : HasDegree K f 3) :
    ¬ pinned (fun x => if f x then (1:K) else 0) := by
  let u := fun x => if f x then (1:K) else 0
  intro p
  have t : test 5 4 (filled u) :=
    (degree_iff (n := 5) (d := 3) _).mp (by rw [representation (f := u) p]; exact h)
  have square (i : ℕ) : (2*u (point 5 i)-1)^2 = 1 := by
    unfold u
    split <;> ring
  exact forbidden t (square 0) (square 5) (square 9) (square 10) (square 27) (square 29)

theorem map_test {R S : Type} [AddCommGroup R] [AddCommGroup S] (g : R →+ S)
    {n d : ℕ} (f : ℕ → R) (h : test n d f) : test n d (fun k => g (f k)) := by
  induction n generalizing d f with
  | zero =>
    cases d
    · rw [test] at h ⊢
      rw [h, map_zero]
    · exact trivial
  | succ n ih =>
    cases d with
    | zero => rw [test] at h ⊢; exact ⟨ih _ h.1, ih _ h.2⟩
    | succ k =>
      rw [test] at h ⊢
      exact ⟨ih _ h.1,by simpa only [map_sub] using ih _ h.2⟩

#print axioms mask_point
#print axioms representation
#print axioms no_scalar
#print axioms map_test
end Rank208
