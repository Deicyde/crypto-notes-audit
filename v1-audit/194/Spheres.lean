import Std
set_option autoImplicit false

namespace Spheres

-- Group elements 1, a, b, ab, ba, aba as permutations of three letters.
abbrev Idx := Fin 6

def perm (i : Idx) (x : Fin 3) : Fin 3 :=
  (#[#[0,1,2], #[1,0,2], #[0,2,1], #[1,2,0], #[2,0,1], #[2,1,0]] :
    Array (Array (Fin 3)))[i.val]![x.val]!

def ra (i : Idx) : Idx := (#[1,0,4,5,2,3] : Array Idx)[i.val]'i.isLt
def rb (i : Idx) : Idx := (#[2,3,0,1,5,4] : Array Idx)[i.val]'i.isLt

theorem table :
    (∀ i j : Idx, i = j ∨ ∃ x, perm i x ≠ perm j x) ∧
    (∀ i x, perm (ra i) x = perm i (perm 1 x) ∧ perm (rb i) x = perm i (perm 2 x)) ∧
    (∀ i, ra (ra i) = i ∧ rb (rb i) = i ∧ ra (rb (ra i)) = rb (ra (rb i))) := by
  decide
#print axioms table

-- Compare the lifted paths aba and bab. The two equations at i count
-- a-edges and b-edges, respectively, with initial vertex i.
def cycle (c : Idx → Int) : Prop := ∀ i : Idx,
  c i + c (ra (rb i)) - c (rb i) = 0 ∧
  c (ra i) - c i - c (rb (ra i)) = 0

theorem kernel (c : Idx → Int) :
    cycle c ↔ c 0 = c 1 + c 2 ∧ c 3 = -c 2 ∧ c 4 = -c 1 ∧ c 5 = -c 1 - c 2 := by
  have all (p : Idx → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 := by
    constructor
    · exact fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
    · rintro ⟨h0,h1,h2,h3,h4,h5⟩ ⟨i, hi⟩
      match i with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | 3 => exact h3
      | 4 => exact h4
      | 5 => exact h5
      | n+6 => omega
  have A : ra 0 = 1 ∧ ra 1 = 0 ∧ ra 2 = 4 ∧ ra 3 = 5 ∧ ra 4 = 2 ∧ ra 5 = 3 := by decide
  have B : rb 0 = 2 ∧ rb 1 = 3 ∧ rb 2 = 0 ∧ rb 3 = 1 ∧ rb 4 = 5 ∧ rb 5 = 4 := by decide
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := A
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := B
  unfold cycle
  rw [all]
  simp only [a0,a1,a2,a3,a4,a5,b0,b1,b2,b3,b4,b5]
  omega
#print axioms kernel

def four (i : Idx) : Int := (#[1,0,1,-1,0,-1] : Array Int)[i.val]'i.isLt

theorem example_cycle : cycle four ∧ four 0 = 1 := by
  rw [kernel]
  decide
#print axioms example_cycle

end Spheres
