import Std

namespace Discs189

/-- Strict upper entries of an upper unitriangular 4-by-4 matrix. -/
structure Upper where
  x12 : Bool
  x23 : Bool
  x34 : Bool
  x13 : Bool
  x24 : Bool
  x14 : Bool
deriving DecidableEq

namespace Upper

def mul (X Y : Upper) : Upper where
  x12 := xor X.x12 Y.x12
  x23 := xor X.x23 Y.x23
  x34 := xor X.x34 Y.x34
  x13 := xor (xor X.x13 Y.x13) (X.x12 && Y.x23)
  x24 := xor (xor X.x24 Y.x24) (X.x23 && Y.x34)
  x14 := xor (xor X.x14 Y.x14) (xor (X.x12 && Y.x24) (X.x13 && Y.x34))

instance : Mul Upper := ⟨mul⟩
instance : OfNat Upper 1 := ⟨⟨false,false,false,false,false,false⟩⟩

def A : Upper := ⟨true,false,false,false,false,false⟩
def B : Upper := ⟨false,true,false,false,false,false⟩
def C : Upper := ⟨false,false,true,false,false,false⟩
def R : Upper := ⟨false,false,false,true,false,false⟩
def Z : Upper := ⟨false,false,false,false,false,true⟩

/-- With the source convention [a,b] = a⁻¹b⁻¹ab, the commutator
is characterized by ab = ba[a,b]. -/
theorem witness : A*B = (B*A)*R ∧ R*C = (C*R)*Z ∧
    R*R = 1 ∧ Z*A = A*Z ∧ Z*B = B*Z ∧ Z ≠ 1 ∧ Z*Z = 1 := by
  decide +kernel

end Upper

variable {G : Type} [Mul G] [OfNat G 1]

structure Laws (G : Type) [Mul G] [OfNat G 1] : Prop where
  assoc : ∀ x y z : G, x*y*z = x*(y*z)
  right : ∀ x : G, x*1 = x
  cancelL : ∀ x y z : G, x*y = x*z → y = z
  cancelR : ∀ x y z : G, y*x = z*x → y = z

variable {a b c r z s t : G}

theorem move_pair (l : Laws G) (ax : z*a = a*z*s) (bx : z*b = b*z*t)
    (sc : ∀ y, s*y=y*s) : z*(a*b) = (a*b)*z*(s*t) := by
  rw [← l.assoc z a b, ax, l.assoc (a*z) s b, sc b, ← l.assoc (a*z) b s,
    l.assoc a z b, bx, ← l.assoc a (b*z) t, ← l.assoc a b z,
    l.assoc ((a*b)*z) t s, ← sc t]

/-- The image of z need only commute with the images of a and b.
The error terms when lifting are central. -/
theorem commutes (l : Laws G) (ab : a*b = b*a*r)
    (ax : z*a = a*z*s) (bx : z*b = b*z*t) (sc : ∀ y, s*y=y*s) (tc : ∀ y, t*y=y*t) :
    z*r = r*z := by
  have lhs := move_pair l ax bx sc
  have rhs := move_pair l bx ax tc
  rw [ab, ← l.assoc z (b*a) r, rhs, ← sc t,
    l.assoc ((b*a)*z) (s*t) r, l.assoc s t r, tc r, ← l.assoc s r t, sc r,
    l.assoc r s t, ← l.assoc ((b*a)*z) r (s*t)] at lhs
  have eq := l.cancelR (s*t) _ _ lhs
  rw [l.assoc (b*a) z r, l.assoc (b*a) r z] at eq
  exact l.cancelL (b*a) _ _ eq

/-- The lift of R² is central. The lift of Z = [R,C] has square one. -/
theorem square (l : Laws G) (rc : r*c = c*r*z)
    (comm : z*r = r*z) (central : (r*r)*c = c*(r*r)) : z*z = 1 := by
  have twice : (r*r)*c = (c*(r*r))*(z*z) := by
    rw [l.assoc r r c, rc, ← l.assoc r (c*r) z, ← l.assoc r c r, rc,
      l.assoc (c*r) z r, comm, ← l.assoc (c*r) r z, l.assoc c r r, l.assoc (c*(r*r)) z z]
  apply l.cancelL (c*(r*r))
  rw [← twice, l.right, central]

#print axioms Upper.witness
#print axioms move_pair
#print axioms commutes
#print axioms square

end Discs189
