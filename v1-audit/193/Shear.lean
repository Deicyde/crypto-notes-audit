/-- At each corner distinguish the coordinate of degree one. -/
def first (i : Fin 3) : Extra i :=
  ⟨⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 4)⟩, by fin_cases i <;> rfl⟩

theorem first_ne : ∀ i : Fin 3, (first i).val ≠ 3 := by decide

/-- In the exceptional coordinate use z₄ + x₁ z₁, leaving the conjugates alone. -/
def slope : K := if l.val = 3 then g.z (first i) else bar (g.x (i + 1))

def small : K := g.z l + slope g l * g.x i

theorem small_row : small (page g i t) l = g.z l + slope g l * t ^ 1 := by
  simp [small, slope, z_row, Function.update_of_ne (by omega : i + 1 ≠ i)]

theorem small_column : small (page g (i + 1) t) l = small g l := by
  have hf : power (first i) = 1 := (show ∀ j, power (first j) = 1 by decide) i
  have h : power l = if l.val = 3 then 2 else 1 := by
    exact (show ∀ k, power k = if k = 3 then 2 else 1 by decide) l
  simp only [small, slope, z_column, w, h, hf, x_page, Function.update_self, Function.update_of_ne (by omega : i ≠ i + 1)]
  split
  · rw [pow_one]
    linear_combination (g.x i ^ 2 * (bar (g.x (i + 1)) + bar t)) * (CharTwo.add_self_eq_zero (1 : K))
  · rw [pow_one]
    linear_combination (g.x i * bar t) * (CharTwo.add_self_eq_zero (1 : K))
