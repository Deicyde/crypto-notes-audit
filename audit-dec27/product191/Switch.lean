import Algebra

namespace Product191

/-- Matrix numerators over odd common denominators. The tracked exponent
    records the number of switch letters. -/
def Marked (M : Mat) (k : Nat) : Prop :=
  M.a % 2 = 1 ∧ M.b % 2 = 0 ∧ ∃ z : Int, z % 2 = 1 ∧ det M = 2^k*z

theorem marked_mul {M N : Mat} {k l : Nat} (hM : Marked M k) (hN : Marked N l) :
    Marked (mul M N) (k+l) := by
  obtain ⟨a,b0,z,zo,e⟩ := hM
  obtain ⟨a',b',w,wo,f⟩ := hN
  refine ⟨?_,?_,z*w,?_,?_⟩
  · simp only [mul]
    rw [Int.add_emod, Int.mul_emod, Int.mul_emod M.b, a,b0,a']
    simp
  · simp only [mul]
    rw [Int.add_emod, Int.mul_emod, Int.mul_emod M.b, b0,b']
    simp
  · rw [Int.mul_emod, zo,wo]; decide
  · rw [det_mul, e, f, Int.pow_add]
    grind

def word : List (Mat × Nat) → Mat
  | [] => ⟨1,0,0,1⟩
  | (M,_) :: tail => mul (word tail) M

theorem marked_word (xs : List (Mat × Nat)) (h : ∀ p ∈ xs, Marked p.1 p.2) :
    Marked (word xs) (xs.map Prod.snd).sum := by
  induction xs with
  | nil => exact ⟨rfl,rfl,1,rfl,rfl⟩
  | cons p xs ih =>
    obtain ⟨M,k⟩ := p
    obtain ⟨hd,tl⟩ := List.forall_mem_cons.mp h
    rw [word, List.map_cons, List.sum_cons, Nat.add_comm]
    exact marked_mul (ih tl) hd

theorem odd_three (k : Nat) (z w : Int) (zo : z%2=1) (wo : w%2=1)
    (h : 2^k*z = 8*w) : k = 3 := by
  match k with
  | 0 => change 1*z = 8*w at h; omega
  | 1 => change 2*z = 8*w at h; omega
  | 2 => change 4*z = 8*w at h; omega
  | 3 => rfl
  | k+4 =>
    rw [Int.pow_add, show (2:Int)^4=16 from rfl] at h
    have e : 16 * (2^k*z) = 8*w := by grind
    omega

theorem target_count (K X D : Int) (k : Nat) (odd : D%2=1)
    (h : Marked (scale D (target K X)) k) : X%2=1 ∧ k=3 := by
  obtain ⟨a,_,z,zo,e⟩ := h
  have xo : X%2=1 := by
    simp only [scale,target] at a
    rw [Int.mul_emod, odd, Int.one_mul, Int.emod_emod] at a
    exact a
  refine ⟨xo, odd_three k z (D*D*(X-128*c K)) zo ?_ ?_⟩
  · have y : (X-128*c K)%2=1 := by omega
    rw [Int.mul_emod, Int.mul_emod D D, odd,y]; decide
  · rw [← e,det_scale,det_target]
    grind

end Product191

#print axioms Product191.marked_mul
#print axioms Product191.marked_word
#print axioms Product191.odd_three
#print axioms Product191.target_count
