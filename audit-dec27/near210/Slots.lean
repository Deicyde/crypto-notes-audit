import Rounding
namespace Round210
variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H]
variable {π : ℝ →+ H} {B C : ℝ}

def Close (π : ℝ →+ H) (B : ℝ) (u v : H) :=
  ∃ t : ℝ, (-B ≤ t ∧ t ≤ B) ∧ π t = u - v

theorem Close.symm {u v : H} (a : Close π B u v) : Close π B v u := by
  obtain ⟨t,⟨h,g⟩,e⟩ := a
  exact ⟨-t,⟨by linarith,by linarith⟩,by rw [map_neg,e,neg_sub]⟩

theorem Close.trans {u v w : H} (a : Close π B u v) (b : Close π C v w) :
    Close π (B+C) u w := by
  obtain ⟨t,⟨h,g⟩,e⟩ := a
  obtain ⟨s,⟨i,j⟩,f⟩ := b
  exact ⟨t+s,⟨by linarith,by linarith⟩,by rw [map_add,e,f];abel⟩

theorem Close.add {u v w r : H} (a : Close π B u v) (b : Close π C w r) :
    Close π (B+C) (u+w) (v+r) := by
  obtain ⟨t,⟨h,g⟩,e⟩ := a
  obtain ⟨s,⟨i,j⟩,f⟩ := b
  exact ⟨t+s,⟨by linarith,by linarith⟩,by rw [map_add,e,f];abel⟩

def Linear (f : G → H) := ∀ x y, f (x+y) = f x + f y

theorem unique (ker : ShortKernel π) {f g : G → H}
    (a : Linear f) (b : Linear g) (tiny : 3*B < 1) (near : ∀ x, Close π B (f x) (g x)) :
    f = g := by
  have h (x) := Classical.choose_spec (near x)
  let v := fun x => Classical.choose (near x)
  have ok (x) : π (v x) = f x - g x := (h x).2
  have lin (x y) : f (x+y) - g (x+y) = f x - g x + (f y - g y) := by
    rw [a x y,b x y]
    abel
  exact funext fun x => sub_eq_zero.mp
    (rigid π ker (fun y => f y - g y) lin v ok tiny (fun z => (h z).1) x)

theorem repair (ker : ShortKernel π) {f : G → H} (tiny : 4*B < 1)
    (near : ∀ x y, Close π B (f x + f y) (f (x+y))) :
    ∃ g, Linear g ∧ ∀ x, Close π B (f x) (g x) := by
  let d := fun x y => Classical.choose (near x y)
  have h (x y) := Classical.choose_spec (near x y)
  obtain ⟨β,small,lin⟩ := correct π ker f d (fun x y => (h x y).2) tiny (fun x y => (h x y).1)
  exact ⟨fun x => f x - π (β x), lin, fun x =>
    ⟨β x,small x,by simp⟩⟩

theorem other (ker : ShortKernel π) (tiny : 12*B < 1)
    {X Y Z f g h : G → H} (l : Linear f) (m : Linear g) (n : Linear h)
    (a : ∀ x, Close π B (X x) (f x))
    (b : ∀ x, Close π B (Y x) (g x))
    (c : ∀ x, Close π B (Z x) (h x))
    (err : ∀ x, Close π B (X x + Y x) (Z x)) :
    ∀ x, h x = f x + g x := by
  have lin : Linear (fun x => f x + g x) := by
    intro x y
    change f (x+y) + g (x+y) = (f x + g x) + (f y + g y)
    rw [l x y,m x y]
    abel
  have e := unique ker lin n (B := B+B+(B+B)) (by linarith)
    (fun x => ((a x).add (b x)).symm.trans ((err x).trans (c x)))
  exact fun x => congrFun e.symm x

omit [Fintype G] in
def Tri (t : G → G → G → H) : Prop :=
  (∀ y z, Linear (fun x => t x y z)) ∧
  (∀ x z, Linear (fun y => t x y z)) ∧
  (∀ x y, Linear (fun z => t x y z)) ∧
  (∀ x y z, t x y z = t y x z) ∧ (∀ x y z, t x y z = t x z y)

theorem trilinear (ker : ShortKernel π) (tiny : 12*B < 1) (t : G → G → G → H)
    (first : ∀ x y z w, Close π B (t x z w + t y z w) (t (x+y) z w))
    (xy : ∀ x y z, t x y z = t y x z) (yz : ∀ x y z, t x y z = t x z y) :
    ∃ u, Tri u ∧ ∀ x y z, Close π B (t x y z) (u x y z) := by
  have existsAt (y z) := repair ker (f := fun x => t x y z) (B := B) (by linarith)
    (fun i j => first i j y z)
  let u := fun x y z => Classical.choose (existsAt y z) x
  have l₁ (y z) : Linear (fun x => u x y z) := (Classical.choose_spec (existsAt y z)).1
  have near (x y z) : Close π B (t x y z) (u x y z) :=
    (Classical.choose_spec (existsAt y z)).2 x
  have l₂ (x z) : Linear (fun y => u x y z) := by
    intro i j
    exact other ker tiny (l₁ i z) (l₁ j z) (l₁ (i+j) z)
      (fun a => near a i z) (fun a => near a j z) (fun a => near a (i+j) z)
      (fun a => by rw [xy a i,xy a j,xy a (i+j)];exact first i j a z) x
  have perm (x y z) : u x y z = u x z y := by
    have e := unique ker (l₁ y z) (l₁ z y) (B := B+B) (by linarith)
      (fun a => (near a y z).symm.trans (by rw [yz a y z];exact near a z y))
    exact congrFun e x
  have l₃ (x y) : Linear (fun z => u x y z) := by
    intro i j
    change u x y (i+j) = u x y i + u x y j
    rw [perm x y (i+j),perm x y i,perm x y j]
    exact l₂ x y i j
  refine ⟨u,⟨l₁,l₂,l₃,?_,perm⟩,near⟩
  intro x y z
  have e := unique ker (l₁ y z) (l₂ y z) (B := B+B) (by linarith)
    (fun a => (near a y z).symm.trans (by rw [xy a y z];exact near y a z))
  exact congrFun e x

#print axioms unique
#print axioms repair
#print axioms other
#print axioms trilinear
end Round210
