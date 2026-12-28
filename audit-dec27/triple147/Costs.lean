import Three
namespace Triple147

theorem complement_force {ι : Type} (f : Gate ι) (x : Pt ι) (S : List ι)
    (agrees : ∀ i ∈ S, x i = f.sign i) (no : ¬ f.test x) :
    ∀ y, (∀ i, i ∉ S → y i = x i) → ¬ f.test y := by
  classical
  intro y hy test
  apply no
  apply f.mono y x _ test
  intro i h
  by_cases hi : i ∈ S
  · exact agrees i hi
  · exact (hy i hi).symm.trans h

theorem four_budget (n k agree : Nat) (hn : 22*k ≤ 3*n+1) (ha : n ≤ 2*agree) :
    let common := min agree (4*k)
    common + 2*(4*k-common) + 3*k ≤ n := by
  dsimp
  omega

theorem round_four (k : Nat) :
    22*k ≤ 3*((22*k+1)/3)+1 ∧ 2*((22*k+1)/3) ≤ 15*k := by omega

/-- Twice the bound on the cost of a layer. -/
def cost (w : Nat) : Nat :=
  if 4 ≤ w ∧ w % 3 = 1 then 15 * 4^((w-4)/3) else 2 * (w%3 + 1) * 4^(w/3)

theorem numeric :
    ∀ u v w : Fin 13, u.val+v.val+w.val ≤ 12 →
      cost u.val * cost v.val * cost w.val ≤ 4*960 := by decide +kernel

theorem thick (x y z : Nat) (budget : x+y+z+1 ≤ 13) :
    cost x * cost y * cost z ≤ 4*960 :=
  numeric ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ (by change x+y+z ≤ 12; omega)

theorem gates (x y z : Nat) (parity : 4*999 < cost x * cost y * cost z) :
    14 ≤ x+y+z+1 := by
  by_cases h : x+y+z+1 ≤ 13
  · have := thick x y z h
    omega
  · omega

#print axioms complement_force
#print axioms four_budget
#print axioms round_four
#print axioms numeric
#print axioms thick
#print axioms gates
end Triple147
