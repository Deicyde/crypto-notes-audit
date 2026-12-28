import LibraryPrefix
namespace Widen.Library
open Complexity.WordRAM
variable {W : Nat} (c : Nat) (p : Program) (n : Nat) (tail : List Nat)

theorem initialized (posn : 0 < n) (nfits : n < 2^(c * bits n)) (wide : c * bits n < W)
    (src : List Nat) :
    Rel (prelude165 c).length (p.run (c*bits n) src [] 0)
      ((widen c p).run W (n::tail) [] (4*bits n+5)) := by
  have nn := Nat.lt_of_lt_of_le nfits (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt wide))
  rw [show 4*bits n + 5 = 3+4*bits n+2 by omega, run_add,
      reach c p n tail posn nn _ (Nat.le_refl _)]
  let a := frame (W := W) c n (bits n)
  have ia : a.pc = 7 := ite_eq_right (Nat.lt_irrefl _)
  let b := (Instr.op .shiftLeft 0 2 4).exec (n::tail) a
  let f := (Instr.op .sub 0 0 2).exec (n::tail) b
  have first : step (widen c p) (n::tail) a = b := by rw [step,ia]; rfl
  have second : step (widen c p) (n::tail) b = f := by
    rw [step,show b.pc = 8 by change a.pc+1 = 8; rw [ia]]; rfl
  have start : iterate165 (step (widen c p) (n::tail)) 2 a = f := by
    simp only [iterate165, first, second]
  rw [start]
  refine ⟨?_,⟨?_,?_⟩,?_,rfl,rfl⟩
  · change a.pc+1+1 = 9; rw [ia]
  · exact mask_formula wide
  · intro j
    exact (BitVec.setWidth_zero W (c*bits n)).symm
  · intro j
    exact BitVec.setWidth_zero _ _

theorem transfer (positive : 0 < n) (nfits : n < 2^(c*bits n)) (wide : c*bits n < W)
    (t u : Nat) (x y : List Nat) (k limit : Nat) (time : 4*bits n+5+2*k ≤ limit)
    (v : List Nat) (old : p.Outputs (c*bits n)
      ([n,t] ++ x ++ cut (c*bits n) y ++ [u % 2^(c*bits n)]) [] v k) :
    (widen c p).Outputs W ([n,t] ++ x ++ y ++ [u]) [] v limit := by
  exact verdict (Nat.le_of_lt wide) (library_layout _ n t u x y) (prelude165 c) p _
    (initialized c p n (t::(x ++ y ++ [u])) positive nfits wide _) k v old time

#print axioms initialized
#print axioms transfer
end Widen.Library
