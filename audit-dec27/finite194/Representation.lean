import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! An explicit three-dimensional detection of a in every odd prime characteristic. -/
noncomputable section

-- Begin CC0 excerpt, note 194, lean/RelationGap/Definitions/Groups.lean:11–50.
namespace RelationGap

/-! ## The group G = F/R -/

inductive Generator | a | b | u | v | t
  deriving DecidableEq

/-- The free group on a, b, u, v, t. -/
abbrev F : Type := FreeGroup Generator

namespace F

def a : F := .of .a
def b : F := .of .b
def u : F := .of .u
def v : F := .of .v
def t : F := .of .t

end F

open F in
/-- The relators r₁, …, r₅, numbered from 0. -/
def relator : Fin 5 → F
  | 0 => a * b * a * (b * a * b)⁻¹
  | 1 => u * v * u * (v * u * v)⁻¹
  | 2 => u * (a * b⁻¹)⁻¹
  | 3 => t * a * t⁻¹ * ((u * v) ^ 3)⁻¹
  | 4 => a ^ 2

/-- The relators r₁, …, r₄. -/
def firstFour (i : Fin 4) : F := relator i.castSucc

/-- The normal closure of the five relators. -/
abbrev R : Subgroup F := Subgroup.normalClosure (Set.range relator)

/-- The normal closure of the first four. -/
abbrev N : Subgroup F := Subgroup.normalClosure (Set.range firstFour)

/-- G = ⟨a, b, u, v, t | aba = bab, uvu = vuv, u = ab⁻¹, tat⁻¹ = (uv)³, a² = 1⟩. -/
abbrev G : Type := F ⧸ R
-- End excerpt.
end RelationGap

namespace Detect194
open Finset RelationGap
variable {K : Type} [Field K]

/-- A polynomial condition sufficient for the two braid generators. -/
def Conic (x y : K) : Prop := x^2 + x*y + y^2 + x + 1 = 0

omit [Field K] in
theorem large [Fintype K] [DecidableEq K] (f partner : K → K)
    (two : ∀ x y, f x = f y → x = y ∨ x = partner y) :
    Fintype.card K ≤ 2 * (univ.image f).card := by
  rw [← card_univ]
  apply card_le_mul_card_image
  intro z hz
  obtain ⟨y,_,rfl⟩ := mem_image.mp hz
  have sub : (univ : Finset K).filter (fun x => f x = f y) ⊆ ({y,partner y} : Finset K) := by
    intro x hx
    exact mem_insert.mpr ((two x y (mem_filter.mp hx).2).imp_right mem_singleton.mpr)
  exact (card_le_card sub).trans (by simpa using card_insert_le y ({partner y} : Finset K))

theorem solve_conic [Fintype K] [DecidableEq K] (odd : Fintype.card K % 2 = 1)
    (two : (2 : K) ≠ 0) : ∃ x y : K, Conic x y := by
  by_cases three : (3 : K) = 0
  · refine ⟨-1,-1,?_⟩
    unfold Conic
    linear_combination three
  let f (s : K) := s^2
  let g (y : K) := -3*y^2 + 2*y - 3
  have a := large f (fun z => -z) fun s z h => sq_eq_sq_iff_eq_or_eq_neg.mp h
  have b := large g (fun z => 2/3-z) fun s z h => by
    have factor : (s-z) * (2-3*(s+z)) = 0 := by
      dsimp only [g] at h
      linear_combination h
    rcases mul_eq_zero.mp factor with one | alt
    · exact .inl (sub_eq_zero.mp one)
    · right
      rw [eq_sub_iff_add_eq,eq_div_iff three]
      linear_combination -alt
  have hit := inter_nonempty_of_card_lt_card_add_card
    (subset_univ (univ.image f)) (subset_univ (univ.image g)) (by rw [card_univ]; omega)
  obtain ⟨w,hw⟩ := hit
  obtain ⟨s,_,hs⟩ := mem_image.mp (mem_inter.mp hw).1
  obtain ⟨y,_,hy⟩ := mem_image.mp (mem_inter.mp hw).2
  let x := (s-y-1)/2
  have root : 2*x + y + 1 = s := by
    have e : x * 2 = s-y-1 := (eq_div_iff two).mp rfl
    linear_combination e
  have e : (2*x + y + 1)^2 = -3*y^2 + 2*y - 3 := by
    rw [root]
    exact hs.trans hy.symm
  refine ⟨x,y,?_⟩
  unfold Conic
  apply mul_left_cancel₀ (mul_ne_zero two two)
  rw [mul_zero]
  linear_combination e

theorem odd_two {p : ℕ} [hp : Fact p.Prime] (odd : p % 2 = 1) : (2 : ZMod p) ≠ 0 := by
  have gt : 2 < p := by have := hp.out.two_le; omega
  have no : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) gt
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp no

abbrev Vec (K : Type) := K × K × K
abbrev Aut (K : Type) [Field K] := Vec K ≃ₗ[K] Vec K

omit [Field K] in
theorem eq3 {x y : Vec K} (one : x.1 = y.1) (two : x.2.1 = y.2.1)
    (three : x.2.2 = y.2.2) : x = y := Prod.ext one (Prod.ext two three)

def a₀ (q : Vec K) : Vec K := (q.2.1,q.1,-q.2.2)
def b₀ (q : Vec K) : Vec K := (q.1-q.2.1,-q.2.1,-q.2.2)
def u₀ (q : Vec K) : Vec K := (-q.2.1,q.1-q.2.1,q.2.2)
def v₀ (x y : K) (q : Vec K) : Vec K :=
  (x*q.1+y*q.2.1,(x+y)*q.1+(-1-x)*q.2.1,q.2.2)
def t₀ (q : Vec K) : Vec K := (q.1-q.2.1,q.2.2,q.1+q.2.1)

def A : Aut K where
  toFun := a₀
  invFun := a₀
  left_inv q := by simp [a₀]
  right_inv q := by simp [a₀]
  map_add' q r := by simp [a₀,add_comm]
  map_smul' c q := by simp [a₀]

def B : Aut K where
  toFun := b₀
  invFun := b₀
  left_inv q := by simp [b₀]
  right_inv q := by simp [b₀]
  map_add' q r := by simp [b₀,add_comm]; ring
  map_smul' c q := by simp [b₀,mul_sub]

def U : Aut K where
  toFun := u₀
  invFun q := (q.2.1-q.1,-q.1,q.2.2)
  left_inv q := by simp [u₀]
  right_inv q := by simp [u₀]
  map_add' q r := by simp [u₀,add_comm]; ring
  map_smul' c q := by simp [u₀,mul_sub]

variable {x y : K}

def V (h : Conic x y) : Aut K where
  toFun := v₀ x y
  invFun q := ((-1-x)*q.1-y*q.2.1, x*q.2.1-(x+y)*q.1,q.2.2)
  left_inv q := by
    unfold Conic at h
    apply eq3
    · dsimp only [v₀]; linear_combination -q.1 * h
    · dsimp only [v₀]; linear_combination -q.2.1 * h
    · rfl
  right_inv q := by
    unfold Conic at h
    apply eq3
    · dsimp only [v₀]; linear_combination -q.1 * h
    · dsimp only [v₀]; linear_combination -q.2.1 * h
    · rfl
  map_add' q r := by simp [v₀]; constructor <;> ring
  map_smul' c q := by simp [v₀]; constructor <;> ring

def T (two : (2 : K) ≠ 0) : Aut K where
  toFun := t₀
  invFun q := ((q.1+q.2.2)/2,(q.2.2-q.1)/2,q.2.1)
  left_inv q := by
    apply eq3
    · dsimp only [t₀]; rw [div_eq_iff two]; ring
    · dsimp only [t₀]; rw [div_eq_iff two]; ring
    · rfl
  right_inv q := by
    apply eq3
    · dsimp only [t₀]; rw [← sub_div,div_eq_iff two]; ring
    · rfl
    · dsimp only [t₀]; rw [← add_div,div_eq_iff two]; ring
  map_add' q r := by simp [t₀]; constructor <;> ring
  map_smul' c q := by simp [t₀,mul_sub,mul_add]

theorem braidAB : (A : Aut K) * B * A = B * A * B := by
  apply LinearEquiv.ext
  intro q
  change a₀ (b₀ (a₀ q)) = b₀ (a₀ (b₀ q))
  apply eq3 <;> dsimp only [a₀,b₀] <;> ring

theorem link : (A : Aut K) = U * B := by
  apply LinearEquiv.ext
  intro q
  change a₀ q = u₀ (b₀ q)
  apply eq3 <;> dsimp only [a₀,b₀,u₀] <;> ring

theorem squareA : (A : Aut K)^2 = 1 := by
  rw [pow_two]
  apply LinearEquiv.ext
  intro q
  change a₀ (a₀ q) = q
  simp [a₀]

theorem braidUV (h : Conic x y) : U * V h * U = V h * U * V h := by
  apply LinearEquiv.ext
  intro q
  change u₀ (v₀ x y (u₀ q)) = v₀ x y (u₀ (v₀ x y q))
  unfold Conic at h
  apply eq3
  · dsimp only [u₀,v₀]
    linear_combination (q.1-q.2.1) * h
  · dsimp only [u₀,v₀]
    linear_combination q.1 * h
  · rfl

theorem twice (h : Conic x y) (q : Vec K) :
    (U * V h : Aut K) ((U * V h : Aut K) q) =
    (((U * V h : Aut K) q).1 - q.1, ((U * V h : Aut K) q).2.1 - q.2.1, q.2.2) := by
  change u₀ (v₀ x y (u₀ (v₀ x y q))) =
    ((u₀ (v₀ x y q)).1 - q.1,(u₀ (v₀ x y q)).2.1 - q.2.1,q.2.2)
  unfold Conic at h
  apply eq3
  · dsimp only [u₀,v₀]
    linear_combination q.1 * h
  · dsimp only [u₀,v₀]
    linear_combination q.2.1 * h
  · rfl

theorem cube (h : Conic x y) (q : Vec K) :
    ((U * V h : Aut K)^3 : Aut K) q = (-q.1,-q.2.1,q.2.2) := by
  rw [pow_succ,pow_two]
  change (U * V h : Aut K) ((U * V h : Aut K) ((U * V h : Aut K) q)) = _
  rw [twice h ((U * V h : Aut K) q),twice h q]
  apply eq3
  · dsimp only; ring
  · dsimp only; ring
  · rfl

theorem intertwine (two : (2 : K) ≠ 0) (h : Conic x y) : T two * A = (U * V h : Aut K)^3*T two := by
  apply LinearEquiv.ext
  intro q
  change t₀ (a₀ q) = ((U * V h : Aut K)^3 : Aut K) (t₀ q)
  rw [cube]
  apply eq3 <;> dsimp only [t₀,a₀] <;> ring

def assign (two : (2 : K) ≠ 0) (h : Conic x y) : Generator → Aut K
  | .a => A
  | .b => B
  | .u => U
  | .v => V h
  | .t => T two

theorem respects (two : (2 : K) ≠ 0) (h : Conic x y) :
    ∀ r ∈ Set.range relator, FreeGroup.lift (assign two h) r = 1 := by
  rintro _ ⟨i,rfl⟩
  let l := FreeGroup.lift (assign two h)
  have ha : l F.a = A := FreeGroup.lift_apply_of (f := assign two h) (x := Generator.a)
  have hb : l F.b = B := FreeGroup.lift_apply_of (f := assign two h) (x := Generator.b)
  have hu : l F.u = U := FreeGroup.lift_apply_of (f := assign two h) (x := Generator.u)
  have hv : l F.v = V h := FreeGroup.lift_apply_of (f := assign two h) (x := Generator.v)
  have ht : l F.t = T two := FreeGroup.lift_apply_of (f := assign two h) (x := Generator.t)
  fin_cases i
  · change l (F.a * F.b * F.a * (F.b * F.a * F.b)⁻¹) = 1
    simp only [map_mul,map_inv,ha,hb]
    rw [braidAB, mul_inv_cancel]
  · change l (F.u * F.v * F.u * (F.v * F.u * F.v)⁻¹) = 1
    simp only [map_mul,map_inv,hu,hv]
    rw [braidUV h, mul_inv_cancel]
  · change l (F.u * (F.a * F.b⁻¹)⁻¹) = 1
    simp only [map_mul,map_inv,hu,ha,hb]
    rw [link, mul_inv_cancel_right, mul_inv_cancel]
  · change l (F.t * F.a * F.t⁻¹ * ((F.u * F.v) ^ 3)⁻¹) = 1
    simp only [map_mul,map_inv,map_pow,ht,ha,hu,hv]
    rw [intertwine two h, mul_inv_cancel_right, mul_inv_cancel]
  · change l (F.a ^ 2) = 1
    rw [map_pow,ha,squareA]

def rho (two : (2 : K) ≠ 0) (h : Conic x y) : G →* Aut K :=
  PresentedGroup.toGroup (respects two h)

theorem rho_a (two : (2 : K) ≠ 0) (h : Conic x y) : rho two h (F.a : G) = A :=
  PresentedGroup.toGroup.of (respects two h) (x := Generator.a)

def e₃ (K : Type) [Field K] : Vec K := (0,0,1)

/-- An actual representation of the presented group with a specified negative eigenvector. -/
theorem detect (p : ℕ) [Fact p.Prime] (odd : p % 2 = 1) :
    ∃ φ : G →* Aut (ZMod p), φ (F.a : G) ≠ 1 ∧ e₃ (ZMod p) ≠ 0 ∧
      φ (F.a : G) (e₃ (ZMod p)) = -e₃ (ZMod p) := by
  have two := odd_two odd
  obtain ⟨x,y,h⟩ := solve_conic (K := ZMod p) (by rw [ZMod.card]; exact odd) two
  refine ⟨rho two h, ?_, ?_, ?_⟩
  · rw [rho_a]
    intro e
    have he := congrArg (fun W : Aut (ZMod p) => (W (1,0,0)).1) e
    exact zero_ne_one (show (0 : ZMod p) = 1 from he)
  · intro e
    exact one_ne_zero (congrArg (fun q : Vec (ZMod p) => q.2.2) e)
  · rw [rho_a]
    change a₀ (e₃ (ZMod p)) = _
    simp [e₃,a₀]

theorem size (p : ℕ) [Fact p.Prime] : Fintype.card (Vec (ZMod p)) = p^3 := by
  simp [Vec,ZMod.card,pow_succ,mul_assoc]

/-- The coefficient operator for the modified sphere. -/
def C (m : ℕ) (φ : G →* Aut K) : Vec K →+ Vec K :=
  AddMonoidHom.id _ + m • (AddMonoidHom.id _ - (φ (F.a : G)).toLinearMap.toAddMonoidHom)

def rows (K : Type) [Field K] : Vec K →+ K × K where
  toFun q := (q.1 - q.2.1,q.2.2)
  map_zero' := by simp
  map_add' q r := by simp; ring

theorem rows_surj : Function.Surjective (rows K) := by
  rintro ⟨x,y⟩
  exact ⟨(x,0,y), by simp [rows]⟩

theorem range_eq {m : ℕ} {φ : G →* Aut K} (ha : φ (F.a : G) = A)
    (zero : 2*(m : K) + 1 = 0) : (C m φ).range = (rows K).ker := by
  have acts (q : Vec K) : C m φ q = q + m • (q - a₀ q) := by
    change q + m • (q - φ (F.a : G) q) = _
    rw [ha]
    rfl
  ext q
  constructor
  · rintro ⟨w,rfl⟩
    rw [AddMonoidHom.mem_ker,acts]
    change (w.1 + m • (w.1 - w.2.1) - (w.2.1 + m • (w.2.1 - w.1)),
      w.2.2 + m • (w.2.2 - -w.2.2)) = (0,0)
    apply Prod.ext
    · dsimp only
      rw [nsmul_eq_mul, nsmul_eq_mul]
      linear_combination (w.1 - w.2.1) * zero
    · dsimp only
      rw [nsmul_eq_mul]
      linear_combination w.2.2 * zero
  · intro hq
    rw [AddMonoidHom.mem_ker] at hq
    change (q.1 - q.2.1,q.2.2) = (0,0) at hq
    have eq := sub_eq_zero.mp (congrArg Prod.fst hq)
    have z : q.2.2 = 0 := congrArg Prod.snd hq
    have fixed : a₀ q = q := by
      apply eq3 <;> simp [a₀,eq,z]
    exact ⟨q,by rw [acts,fixed,sub_self,smul_zero,add_zero]⟩

theorem exact_cost {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) :
    ∃ φ : G →* Aut (ZMod p), φ (F.a : G) = A ∧
      ¬Function.Surjective (C m φ) ∧
      Nat.card (Vec (ZMod p) ⧸ (C m φ).range) = p^2 := by
  have odd : p % 2 = 1 := by omega
  have two := odd_two odd
  obtain ⟨x,y,h⟩ := solve_conic (K := ZMod p) (by rw [ZMod.card]; exact odd) two
  let φ := rho two h
  have ha : φ (F.a : G) = A := rho_a two h
  have zero : 2*(m : ZMod p) + 1 = 0 := by
    have eq : ((2*m+1 : ℕ) : ZMod p) = 0 := by rw [← hp,ZMod.natCast_self]
    simpa using eq
  have ran := range_eq ha zero
  refine ⟨φ, ha, ?_, ?_⟩
  · intro surj
    have mem : e₃ (ZMod p) ∈ (C m φ).range := surj _
    rw [ran,AddMonoidHom.mem_ker] at mem
    exact one_ne_zero (congrArg Prod.snd mem)
  · rw [ran, Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective (rows (ZMod p)) rows_surj).toEquiv,
      Nat.card_prod, Nat.card_zmod, pow_two]

#print axioms solve_conic
#print axioms respects
#print axioms detect
#print axioms size
#print axioms range_eq
#print axioms exact_cost

end Detect194
