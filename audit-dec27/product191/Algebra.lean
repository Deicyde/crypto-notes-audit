import Std

namespace Product191

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int

def mul (M N : Mat) : Mat :=
  ⟨M.a*N.a + M.b*N.c, M.a*N.b + M.b*N.d, M.c*N.a + M.d*N.c, M.c*N.b + M.d*N.d⟩

def scale (r : Int) (M : Mat) : Mat := ⟨r*M.a, r*M.b, r*M.c, r*M.d⟩
def det (M : Mat) := M.a*M.d - M.b*M.c

def U (s : Int) : Mat := ⟨1-16*s,16*s,-16*s,1+16*s⟩
def basis (K : Int) : Mat := ⟨-15,-16*K,-16,-1⟩
def b (K : Int) := 256*K-15
def c (K : Int) := 272*K-16
def target (K X : Int) : Mat := ⟨X,8*c K,128,8⟩

/-- For y=Y/r and t=p³Y, this is 8r times the old target. -/
def raw8 (K t r : Int) : Mat := mul (U 1) ⟨t,-16*K*t,0,8*r⟩

theorem det_basis (K : Int) : det (basis K) = -(b K) := by
  unfold det basis b
  dsimp
  grind

theorem det_target (K X : Int) : det (target K X) = 8*(X - 128*c K) := by
  unfold det target
  dsimp
  grind

theorem intertwinement (K X t r : Int) (h : r*X = 128*c K*r + b K^2*t) :
    scale (b K) (mul (raw8 K t r) (basis K)) = mul (basis K) (scale r (target K X)) := by
  simp only [raw8, basis, U, target, mul, scale, Mat.mk.injEq, b, c] at *
  grind

/-- Removing the end wrapper and adjoining the two steady edges gives
    a zero upper-right entry, even before identifying the overall scalar. -/
theorem frame_zero (K t r D L : Int) :
    (mul (mul ⟨L,0,0,1⟩ (U (-1))) (mul (raw8 K t r) ⟨D,16*K,0,1⟩)).b = 0 := by
  simp only [raw8, mul, U]
  grind

theorem det_mul (M N : Mat) : det (mul M N) = det M * det N := by
  simp only [det,mul]
  grind

theorem det_scale (d : Int) (M : Mat) : det (scale d M) = d^2 * det M := by
  simp only [det,scale]
  grind

def act (M : Mat) (x y : Int) := (M.a*x + M.b*y, M.c*x + M.d*y)

theorem source_vector (K : Int) :
    act (basis K) K (-(c K)-1) = (b K*(17*K), b K) := by
  simp only [act,basis,b,c,Prod.mk.injEq]
  grind

theorem image_vector (K X : Int) :
    act (target K X) K (-(c K)-1) = (K*X - 8*c K*(c K+1), -8*b K) := by
  simp only [act,target,b,c,Prod.mk.injEq]
  grind

end Product191

#print axioms Product191.det_basis
#print axioms Product191.det_target
#print axioms Product191.intertwinement
#print axioms Product191.frame_zero
#print axioms Product191.det_mul
#print axioms Product191.det_scale
#print axioms Product191.source_vector
#print axioms Product191.image_vector
