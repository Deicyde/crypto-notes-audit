import Std

namespace Product191

/-- Each negative mark lies on the vertical sweep or strictly to
    the right of its base on the horizontal sweep. -/
def covered (v h x y : Int) : Prop := x=v ∨ (y=h ∧ v<x)

theorem axes (v h k : Int) (pos : 0<k)
    (origin : covered v h 0 0) (turn : covered v h (7*k) (-k)) :
    v=0 ∧ h= -k := by
  unfold covered at *
  omega

theorem turn_distance (N k : Int) (pos : 0<k)
    (turn : covered 0 0 (7*k) (N-k)) : k=N := by
  unfold covered at turn
  omega

theorem exit_axis (x y : Int) (pos : 0<y) (exit : covered 0 0 x y) : x=0 := by
  unfold covered at exit
  omega

theorem any_endpoint (furthest requested : Int) :
    ∃ right left : Int, furthest ≤ right ∧ 0 ≤ left ∧ right-left=requested := by
  refine ⟨max furthest requested, max furthest requested - requested, ?_⟩
  omega

theorem height_unique (x y N M : Int) (a : 8*(x-N)=8*(y-M))
    (b : 8*(x-2*N)=8*(y-2*M)) : N=M ∧ x=y := by omega

theorem integral_range (x N : Int) (h : 0 ≤ 3+8*(x-4*N)) : 4*N ≤ x := by omega

/-- The table uses the same operations as Machines.lean and Graph.lean. -/
inductive Op | inc₁ | inc₂ | dec₁ | dec₂ | zero₁ | zero₂
open Op
abbrev Point := Int × Int
def Op.Condition : Op → Nat → Prop
  | inc₁, _ | inc₂, _ => True
  | dec₁, N => 2 ∣ N
  | dec₂, N => 3 ∣ N
  | zero₁, N => ¬2 ∣ N
  | zero₂, N => ¬3 ∣ N
/-- The step that is repeated on the way back to the vertical axis. -/
def Op.loopStep : Op → Point
  | inc₁ => (-1, 2) | inc₂ => (-1, 3) | dec₁ => (-2, 5) | dec₂ => (-3, 5) | zero₁ => (-2, 10) | zero₂ => (-3, 15)

/-- The steps with which that way may end. -/
def Op.exitSteps : Op → List Point
  | inc₁ => [(-1, 2)] | inc₂ => [(-1, 3)] | dec₁ => [(-2, 5)] | dec₂ => [(-3, 5)]
  | zero₁ => [(-1, 5)] | zero₂ => [(-1, 5), (-2, 10)]

/-- The height `N'` at which it ends. -/
def Op.next : Op → Nat → Nat
  | inc₁, N => 14 * N | inc₂, N => 21 * N | dec₁, N => 35 * N / 2 | dec₂, N => 35 * N / 3
  | zero₁, N | zero₂, N => 35 * N

theorem exit_positive (op : Op) (k : Nat) (z : Point) (hz : z ∈ op.exitSteps) :
    0 < (k:Int) * op.loopStep.2 + z.2 := by
  cases op <;> simp [Op.loopStep, Op.exitSteps] at * <;> grind

theorem lands_iff (op : Op) (N : Nat) (pos : 0<N) (y : Int) :
    (∃ k : Nat, ∃ z ∈ op.exitSteps,
      7*(N:Int) + (k:Int)*op.loopStep.1 + z.1 = 0 ∧ (k:Int)*op.loopStep.2+z.2=y) ↔
      op.Condition N ∧ y=op.next N := by
  constructor
  · rintro ⟨k,z,hz,x,hy⟩
    cases op <;> simp [Op.loopStep, Op.exitSteps, Op.Condition, Op.next] at * <;> grind
  · rintro ⟨ok,rfl⟩
    refine ⟨(7*N-1)/op.loopStep.1.natAbs, ?_⟩
    have eq3 : (7*N)%3 = N%3 := by rw [Nat.mul_mod]; simp
    have avoid : ¬ 3 ∣ N → 7*N ≠ ((7*N-1)/3+1)*3 := by
      intro notDvd eq
      apply notDvd
      rw [Nat.dvd_iff_mod_eq_zero, ← eq3, eq, Nat.mul_mod_left]
    cases op <;> simp [Op.loopStep, Op.exitSteps, Op.Condition, Op.next] at * <;> omega

end Product191

#print axioms Product191.axes
#print axioms Product191.turn_distance
#print axioms Product191.exit_axis
#print axioms Product191.any_endpoint
#print axioms Product191.height_unique
#print axioms Product191.integral_range
#print axioms Product191.exit_positive
#print axioms Product191.lands_iff
