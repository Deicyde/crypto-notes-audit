import Std
set_option autoImplicit false
namespace Actions

abbrev MapN (n : Nat) := Fin n → Fin n
variable {n : Nat}

def rotate (a : MapN n) : Prop := ∀ x, a (a (a x)) = x
def swap (a : MapN n) : Prop := ∀ x, a (a x) = x
def cycle (a : MapN n) : Prop := ∀ x, a (a (a (a (a x)))) = x
def braid (a b : MapN n) : Prop := ∀ x, a (b (a x)) = b (a (b x))
def link (a b u : MapN n) : Prop := ∀ x, a x = u (b x)
def stable (a u v t : MapN n) : Prop :=
  ∀ x, t (a x) = u (v (u (v (u (v (t x))))))

namespace Five
def a : MapN 5 := fun x => (#[1,2,3,4,0] : Array (Fin 5))[x.val]'x.isLt
def b : MapN 5 := fun x => (#[2,0,4,1,3] : Array (Fin 5))[x.val]'x.isLt
def u : MapN 5 := fun x => (#[2,4,1,0,3] : Array (Fin 5))[x.val]'x.isLt
def t : MapN 5 := fun x => (#[0,2,1,4,3] : Array (Fin 5))[x.val]'x.isLt

theorem deletesLast :
    cycle a ∧ cycle b ∧ cycle u ∧ swap t ∧
    braid a b ∧ braid u u ∧ link a b u ∧ stable a u u t ∧ ¬ swap a := by
  unfold cycle swap braid link stable
  decide
#print axioms deletesLast
end Five

namespace Eight
def a : MapN 8 := fun x => (#[1,0,5,4,3,2,7,6] : Array (Fin 8))[x.val]'x.isLt
def b : MapN 8 := fun x => (#[4,6,5,7,0,2,1,3] : Array (Fin 8))[x.val]'x.isLt
def u : MapN 8 := fun x => (#[3,7,2,6,1,5,0,4] : Array (Fin 8))[x.val]'x.isLt
def v : MapN 8 := fun x => (#[0,1,4,2,3,6,7,5] : Array (Fin 8))[x.val]'x.isLt
def t : MapN 8 := fun x => (#[0,1,2,3,7,5,4,6] : Array (Fin 8))[x.val]'x.isLt

theorem allFive :
    swap a ∧ swap b ∧ rotate u ∧ rotate v ∧ rotate t ∧
    braid a b ∧ braid u v ∧ link a b u ∧ stable a u v t ∧ a 0 ≠ 0 := by
  unfold swap rotate braid link stable
  decide
#print axioms allFive
end Eight

-- Exponent sums in a,b,u,v. The stable letter always has exponent zero.
theorem sums (a b u v : Int) :
    let w := a-b
    let x := u-v
    let y := u-a+b
    let z := a-3*u-3*v
    u = w+y ∧ v = w+y-x ∧ a = z+6*w+6*y-3*x ∧ b = z+5*w+6*y-3*x ∧
    2*a = 12*w-6*x+12*y+2*z := by
  simp only
  omega
#print axioms sums
end Actions
