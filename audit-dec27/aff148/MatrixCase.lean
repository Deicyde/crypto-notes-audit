import Pinned
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

noncomputable section
namespace Aff148
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
abbrev F := ZMod 5
abbrev M := Matrix (Fin 2) (Fin 2) F
abbrev Col := Matrix (Fin 2) (Fin 1) F
abbrev Row := Matrix (Fin 1) (Fin 2) F
abbrev Point := Fin 3 → Bool

def col (a b : F) : Col := Matrix.of fun i _ => if i = 0 then a else b
def row (a b : F) : Row := Matrix.of fun _ j => if j = 0 then a else b

theorem factor (u : Col) (v : Row) (h : v * u = 1) :
    (u * v) * (u * v) = u * v ∧ (u * v).rank = 1 := by
  have sq : (u * v) * u = u := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
  refine ⟨by rw [← Matrix.mul_assoc, sq], Nat.le_antisymm
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width u)) ?_⟩
  have hh := (Matrix.rank_mul_le_right v ((u*v)*u)).trans (Matrix.rank_mul_le_left _ _)
  rwa [sq, h, Matrix.rank_one, Fintype.card_fin] at hh

def A : M := col 1 0 * row 1 2
def B : M := col 0 1 * row 2 1
def D : M := col 1 1 * row 3 3

theorem first : A * A = A ∧ A.rank = 1 := by
  apply factor
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  decide

theorem second : B * B = B ∧ B.rank = 1 := by
  apply factor
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  decide

theorem third : D * D = D ∧ D.rank = 1 := by
  apply factor
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  decide

def table : Bool → Bool → Bool → M
  | false, false, false => 1
  | true,  true,  false => A
  | true,  false, true  => B
  | false, true,  true  => D
  | _, _, _ => 0

def P (x : Point) : M := table (x 0) (x 1) (x 2)

theorem projection (x : Point) : P x * P x = P x := by
  unfold P
  cases x 0 <;> cases x 1 <;> cases x 2 <;>
    simp only [table, first.1, second.1, third.1, Matrix.one_mul, Matrix.zero_mul]

def count : Bool → Bool → Bool → ℕ
  | false, false, false => 2
  | true,  true,  false | true,  false, true | false, true, true => 1
  | _, _, _ => 0

theorem profile (x : Point) : (P x).rank = count (x 0) (x 1) (x 2) := by
  unfold P
  cases x 0 <;> cases x 1 <;> cases x 2 <;>
    simp only [count, table, first.2, second.2, third.2, Matrix.rank_one, Matrix.rank_zero, Fintype.card_fin]

open MvPolynomial

def quad (a b c d : F) : MvPolynomial (Fin 3) F :=
  C a + C (-a) * X 0 + C (-a) * X 1 + C (-a) * X 2 +
    C (a+b) * X 0 * X 1 + C (a+c) * X 0 * X 2 + C (a+d) * X 1 * X 2

theorem quad_degree (a b c d : F) : (quad a b c d).totalDegree ≤ 2 := by
  have x (t : F) (i : Fin 3) : (C t * X i).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have xx (t : F) (i j : Fin 3) : (C t * X i * X j).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_X]; exact Nat.add_le_add_right (x t i) 1)
  have add2 {p q : MvPolynomial (Fin 3) F} (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 2) :
      (p + q).totalDegree ≤ 2 := (totalDegree_add _ _).trans (max_le hp hq)
  have low (i : Fin 3) := (x (-a) i).trans (show 1 ≤ 2 by decide)
  have const : (C a : MvPolynomial (Fin 3) F).totalDegree ≤ 2 := by rw [totalDegree_C]; decide
  exact add2 (add2 (add2 (add2 (add2 (add2 const (low 0)) (low 1)) (low 2))
    (xx (a+b) 0 1)) (xx (a+c) 0 2)) (xx (a+d) 1 2)

theorem entry (i j : Fin 2) : HasCubeDegreeLE (fun x => P x i j) 2 := by
  refine ⟨quad ((1 : M) i j) (A i j) (B i j) (D i j), quad_degree .., ?_⟩
  intro x
  simp only [P,quad,map_add,map_mul,eval_C,eval_X,cubePoint]
  cases x 0 <;> cases x 1 <;> cases x 2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, table, mul_zero, mul_one, add_zero, add_neg_cancel,
      zero_add, neg_add_cancel_left, Matrix.zero_apply]
  all_goals
    fin_cases i <;> fin_cases j <;>
      simp only [A, B, D, Matrix.mul_apply, Fin.sum_univ_one] <;> decide

#print axioms factor
#print axioms first
#print axioms second
#print axioms third
#print axioms projection
#print axioms profile
#print axioms quad_degree
#print axioms entry
end Aff148
