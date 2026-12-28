import CubicBase

/-!
A size-two exact witness for the five-cubes test after Theorem 1.2.
All quartic monomial vectors are exhibited in the actual relation space.
-/
noncomputable section
namespace Froberg.Cubes
open MvPolynomial

abbrev R := Poly ℂ 3
abbrev Mat := Matrix (Fin 2) (Fin 2) R
def xx : R := X 0
def yy : R := X 1
def tt : R := X 2

def A : Mat := !![0, yy; -xx, -yy - tt]
def B : Mat := !![xx + yy + tt, yy; -xx, xx]
def Y : Fin 5 → Mat := ![xx • 1, yy • 1, tt • 1, A, B]

theorem linear (i : Fin 5) (j k : Fin 2) : Y i j k ∈ Poly.forms ℂ 3 1 := by
  let V := Poly.forms ℂ 3 1
  have hx : xx ∈ V := isHomogeneous_X ℂ (0 : Fin 3)
  have hy : yy ∈ V := isHomogeneous_X ℂ (1 : Fin 3)
  have ht : tt ∈ V := isHomogeneous_X ℂ (2 : Fin 3)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Y, A, B] <;>
    first | exact V.zero_mem | exact hx | exact hy | exact ht | exact V.neg_mem hx
          | exact V.sub_mem (V.neg_mem hy) ht | exact V.add_mem (V.add_mem hx hy) ht

theorem commutes (i j : Fin 5) : Commute (Y i) (Y j) := by
  have sc (s : R) (M : Mat) : Commute (s • (1 : Mat)) M := by
    exact (commute_scalar M s).symm
  have eq : B = A + (xx + yy + tt) • (1 : Mat) := by
    ext1 a b
    fin_cases a <;> fin_cases b <;> simp [A, B]
  have ab : Commute A B := by
    rw [eq]
    exact (Commute.refl A).add_right (sc _ A).symm
  have form (t : Fin 5) : (∃ s : R, Y t = s • (1 : Mat)) ∨ Y t = A ∨ Y t = B := by
    fin_cases t
    · exact .inl ⟨xx, rfl⟩
    · exact .inl ⟨yy, rfl⟩
    · exact .inl ⟨tt, rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  rcases form i with ⟨s, h⟩ | h | h
  · exact (congrArg (fun M => Commute M (Y j)) h).mpr (sc s (Y j))
  · apply (congrArg (fun M => Commute M (Y j)) h).mpr
    rcases form j with ⟨s, t⟩ | t | t
    · exact (congrArg (Commute A) t).mpr (commute_scalar A s)
    · exact (congrArg (Commute A) t).mpr (Commute.refl A)
    · exact (congrArg (Commute A) t).mpr ab
  · apply (congrArg (fun M => Commute M (Y j)) h).mpr
    rcases form j with ⟨s, t⟩ | t | t
    · exact (congrArg (Commute B) t).mpr (commute_scalar B s)
    · exact (congrArg (Commute B) t).mpr ab.symm
    · exact (congrArg (Commute B) t).mpr (Commute.refl B)

def N : Submodule ℂ (Fin 2 → R) :=
  Submodule.span ℂ {w | ∃ i v, (Y i ^ 3).mulVec v = w}

theorem col (i : Fin 5) (v : Fin 2 → R) : (Y i ^ 3).mulVec v ∈ N :=
  Submodule.subset_span ⟨i, v, rfl⟩

theorem pureCol (k : Fin 2) (u : R) (i : Fin 3) :
    Pi.single k ((X i : R) ^ 3 * u) ∈ N := by
  have h : Y i.castSucc.castSucc = (X i : R) • (1 : Mat) := by fin_cases i <;> rfl
  convert col i.castSucc.castSucc (Pi.single k u) using 1
  rw [h, smul_pow, one_pow, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext1 j
  by_cases e : j = k <;> simp [e]

def topRow (a _b c _d e _f g h j l : R) : R :=
  xx ^ 3 * a +
  yy ^ 3 * c +
  tt ^ 3 * e +
  (xx * yy ^ 2 + xx * yy * tt) * g +
  (-xx * yy ^ 2 + yy ^ 3 + 2 * yy ^ 2 * tt + yy * tt ^ 2) * h +
  (xx ^ 3 + 3 * xx ^ 2 * tt + xx * yy ^ 2 + 4 * xx * yy * tt + 3 * xx * tt ^ 2 + yy ^ 3 + 3 * yy ^ 2 * tt + 3 * yy * tt ^ 2 + tt ^ 3) * j +
  (3 * xx ^ 2 * yy + 2 * xx * yy ^ 2 + 3 * xx * yy * tt + yy ^ 3 + 2 * yy ^ 2 * tt + yy * tt ^ 2) * l

def bottomRow (_a b _c d _e f g h j l : R) : R :=
  xx ^ 3 * b +
  yy ^ 3 * d +
  tt ^ 3 * f +
  (xx ^ 2 * yy - xx * yy ^ 2 - 2 * xx * yy * tt - xx * tt ^ 2) * g +
  (2 * xx * yy ^ 2 + 2 * xx * yy * tt - yy ^ 3 - 3 * yy ^ 2 * tt - 3 * yy * tt ^ 2 - tt ^ 3) * h +
  (-3 * xx ^ 3 - 2 * xx ^ 2 * yy - 3 * xx ^ 2 * tt - xx * yy ^ 2 - 2 * xx * yy * tt - xx * tt ^ 2) * j +
  (-3 * xx ^ 2 * yy - xx * yy ^ 2 - xx * yy * tt + xx ^ 3) * l

theorem combine (a b c d e f g h j l : R) :
    ![topRow a b c d e f g h j l, bottomRow a b c d e f g h j l] ∈ N := by
  convert N.add_mem (N.add_mem (N.add_mem (N.add_mem
    (col 0 ![a,b]) (col 1 ![c,d])) (col 2 ![e,f])) (col 3 ![g,h])) (col 4 ![j,l]) using 1
  ext1 k
  fin_cases k <;>
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_succ,
      pow_zero, Matrix.mul_apply] <;>
    simp [topRow, bottomRow, Y, A, B, Matrix.one_apply] <;> ring

theorem showCol (k : Fin 2) (p : R) (a b c d e f g h j l : R)
    (ht : topRow a b c d e f g h j l = 6 * (Pi.single k p : Fin 2 → R) 0)
    (hb : bottomRow a b c d e f g h j l = 6 * (Pi.single k p : Fin 2 → R) 1) :
    Pi.single k p ∈ N := by
  apply (N.smul_mem_iff (by norm_num : (6 : ℂ) ≠ 0)).mp
  convert combine a b c d e f g h j l using 1
  ext1 i
  fin_cases i <;> simp [ht, hb, MvPolynomial.smul_eq_C_mul, map_ofNat]

theorem col022 (k : Fin 2) : Pi.single k (yy ^ 2 * tt ^ 2) ∈ N := by
  fin_cases k
  · exact showCol 0 _ (7 * xx - 72 * yy + 14 * tt)
      (-41 * xx + 108 * yy + 18 * tt)
      (-2 * xx - 3 * yy - 4 * tt)
      (-2 * xx + 3 * yy + 6 * tt)
      (-14 * xx - 12 * yy - 7 * tt)
      (-2 * xx - 6 * yy - 3 * tt)
      (-14 * xx + 21 * yy + 8 * tt)
      (-17 * xx + 3 * yy - 3 * tt)
      (-7 * xx + 12 * yy + 7 * tt)
      (20 * xx - 12 * yy - 18 * tt)
      (by simp [topRow]; ring) (by simp [bottomRow]; ring)
  · exact showCol 1 _ (3 * xx - 28 * yy + 6 * tt)
      (-17 * xx + 40 * yy + 6 * tt)
      (-yy)
      (-2 * xx + yy)
      (-6 * xx - 4 * yy - 3 * tt)
      (-2 * xx - 8 * yy - 3 * tt)
      (-6 * xx + 5 * yy)
      (-5 * xx + yy - 3 * tt)
      (-3 * xx + 4 * yy + 3 * tt)
      (8 * xx - 4 * yy - 6 * tt)
      (by simp [topRow]; ring) (by simp [bottomRow]; ring)

theorem col112 (k : Fin 2) : Pi.single k (xx * yy * tt ^ 2) ∈ N := by
  fin_cases k
  · exact showCol 0 _ (-7 * xx + 80 * yy - 14 * tt)
      (43 * xx - 122 * yy - 22 * tt)
      (2 * xx + 5 * yy + 4 * tt)
      (4 * xx - 5 * yy - 10 * tt)
      (14 * xx + 8 * yy + 7 * tt)
      (4 * xx + 10 * yy + 5 * tt)
      (14 * xx - 25 * yy - 8 * tt)
      (19 * xx - 5 * yy + 5 * tt)
      (7 * xx - 14 * yy - 7 * tt)
      (-22 * xx + 14 * yy + 22 * tt)
      (by simp [topRow]; ring) (by simp [bottomRow]; ring)
  · exact showCol 1 _ (-5 * xx + 54 * yy - 10 * tt)
      (30 * xx - 82 * yy - 14 * tt)
      (-2 * xx + 3 * yy + 2 * tt)
      (6 * xx - 4 * yy - 8 * tt)
      (10 * xx + 6 * yy + 5 * tt)
      (8 * yy + 4 * tt)
      (10 * xx - 18 * yy - 10 * tt)
      (15 * xx - 4 * yy + 4 * tt)
      (5 * xx - 9 * yy - 5 * tt)
      (-15 * xx + 10 * yy + 14 * tt)
      (by simp [topRow]; ring) (by simp [bottomRow]; ring)

theorem col121 (k : Fin 2) : Pi.single k (xx * yy ^ 2 * tt) ∈ N := by
  fin_cases k
  · exact showCol 0 _ (-3 * xx + 36 * yy - 6 * tt)
      (19 * xx - 56 * yy - 10 * tt)
      (-3 * yy - 6 * tt)
      (-2 * xx + yy + 2 * tt)
      (6 * xx + 6 * yy + 3 * tt)
      (-2 * xx - 2 * yy - tt)
      (6 * xx - 15 * yy - 12 * tt)
      (13 * xx + yy - tt)
      (3 * xx - 6 * yy - 3 * tt)
      (-10 * xx + 8 * yy + 10 * tt)
      (by simp [topRow]; ring) (by simp [bottomRow]; ring)
  · exact showCol 1 _ (xx - 6 * yy + 2 * tt)
      (-5 * xx + 6 * yy)
      (4 * xx - 3 * yy - 4 * tt)
      (-8 * xx + 3 * yy + 6 * tt)
      (-2 * xx - tt)
      (-2 * xx - 6 * yy - 3 * tt)
      (-2 * xx - 3 * yy - 4 * tt)
      (xx + 3 * yy - 3 * tt)
      (-xx + tt)
      (2 * xx)
      (by simp [topRow]; ring) (by simp [bottomRow]; ring)

theorem col202 (k : Fin 2) : Pi.single k (xx ^ 2 * tt ^ 2) ∈ N := by
  fin_cases k
  · exact showCol 0 _ (4 * xx - 62 * yy + 6 * tt)
      (-29 * xx + 102 * yy + 24 * tt)
      (-2 * xx - 2 * yy)
      (-2 * xx + 3 * yy + 6 * tt)
      (-14 * xx - 8 * yy - 6 * tt)
      (-2 * xx - 6 * yy - 3 * tt)
      (-14 * xx + 25 * yy + 12 * tt)
      (-20 * xx + 3 * yy - 3 * tt)
      (-4 * xx + 11 * yy + 6 * tt)
      (17 * xx - 12 * yy - 18 * tt)
      (by simp [topRow]; ring) (by simp [bottomRow]; ring)
  · exact showCol 1 _ (3 * xx - 40 * yy + 6 * tt)
      (-20 * xx + 68 * yy + 10 * tt)
      (-yy)
      (-2 * xx + 2 * yy + 4 * tt)
      (-6 * xx - 4 * yy - 3 * tt)
      (-2 * xx - 4 * yy - 2 * tt)
      (-12 * xx + 20 * yy + 12 * tt)
      (-17 * xx + 2 * yy - 2 * tt)
      (-3 * xx + 7 * yy + 3 * tt)
      (11 * xx - 8 * yy - 10 * tt)
      (by simp [topRow]; ring) (by simp [bottomRow]; ring)

theorem col211 (k : Fin 2) : Pi.single k (xx ^ 2 * yy * tt) ∈ N := by
  fin_cases k
  · exact showCol 0 _ (4 * xx - 54 * yy + 8 * tt)
      (-27 * xx + 82 * yy + 14 * tt)
      (-2 * xx + 2 * tt)
      (yy + 2 * tt)
      (-8 * xx - 6 * yy - 4 * tt)
      (-2 * yy - tt)
      (-8 * xx + 15 * yy + 8 * tt)
      (-12 * xx + yy - tt)
      (-4 * xx + 9 * yy + 4 * tt)
      (15 * xx - 10 * yy - 14 * tt)
      (by simp [topRow]; ring) (by simp [bottomRow]; ring)
  · exact showCol 1 _ (xx - 14 * yy + 2 * tt)
      (-7 * xx + 20 * yy + 4 * tt)
      (-2 * xx + yy + 2 * tt)
      (2 * xx - yy - 2 * tt)
      (-2 * xx - 2 * yy - tt)
      (2 * xx + 2 * yy + tt)
      (-2 * xx + yy + 2 * tt)
      (-xx - yy + tt)
      (-xx + 2 * yy + tt)
      (4 * xx - 2 * yy - 4 * tt)
      (by simp [topRow]; ring) (by simp [bottomRow]; ring)

theorem col220 (k : Fin 2) : Pi.single k (xx ^ 2 * yy ^ 2) ∈ N := by
  fin_cases k
  · exact showCol 0 _ (xx - 8 * yy + 2 * tt)
      (-6 * xx + 6 * yy)
      (-2 * xx + yy + 2 * tt)
      (0)
      (-2 * xx - 2 * yy - tt)
      (0)
      (-2 * xx + 4 * yy + 2 * tt)
      (-3 * xx)
      (-xx - yy + tt)
      (3 * xx)
      (by simp [topRow]; ring) (by simp [bottomRow]; ring)
  · exact showCol 1 _ (6 * yy)
      (xx - 14 * yy - 4 * tt)
      (0)
      (-2 * xx + yy + 2 * tt)
      (0)
      (-2 * xx - 2 * yy - tt)
      (-3 * yy - 6 * tt)
      (4 * xx + yy - tt)
      (-3 * yy)
      (-xx + 2 * yy + 4 * tt)
      (by simp [topRow]; ring) (by simp [bottomRow]; ring)

theorem by_exponents (k : Fin 2) (a b c : ℕ) (h : a + b + c = 4) :
    Pi.single k (xx ^ a * yy ^ b * tt ^ c) ∈ N := by
  have pureMem (i : Fin 3) (u p : R) (he : (X i : R) ^ 3 * u = p) : Pi.single k p ∈ N := by
    rw [← he]
    exact pureCol k u i
  have cases :
    (a = 0 ∧ b = 0 ∧ c = 4) ∨
    (a = 0 ∧ b = 1 ∧ c = 3) ∨
    (a = 0 ∧ b = 2 ∧ c = 2) ∨
    (a = 0 ∧ b = 3 ∧ c = 1) ∨
    (a = 0 ∧ b = 4 ∧ c = 0) ∨
    (a = 1 ∧ b = 0 ∧ c = 3) ∨
    (a = 1 ∧ b = 1 ∧ c = 2) ∨
    (a = 1 ∧ b = 2 ∧ c = 1) ∨
    (a = 1 ∧ b = 3 ∧ c = 0) ∨
    (a = 2 ∧ b = 0 ∧ c = 2) ∨
    (a = 2 ∧ b = 1 ∧ c = 1) ∨
    (a = 2 ∧ b = 2 ∧ c = 0) ∨
    (a = 3 ∧ b = 0 ∧ c = 1) ∨
    (a = 3 ∧ b = 1 ∧ c = 0) ∨
    (a = 4 ∧ b = 0 ∧ c = 0) := by
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  rcases cases with
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · exact pureMem 2 tt _ (by unfold xx yy tt; ring)
  · exact pureMem 2 yy _ (by unfold xx yy tt; ring)
  · simpa using col022 k
  · exact pureMem 1 tt _ (by unfold xx yy tt; ring)
  · exact pureMem 1 yy _ (by unfold xx yy tt; ring)
  · exact pureMem 2 xx _ (by unfold xx yy tt; ring)
  · simpa using col112 k
  · simpa using col121 k
  · exact pureMem 1 xx _ (by unfold xx yy tt; ring)
  · simpa using col202 k
  · simpa using col211 k
  · simpa using col220 k
  · exact pureMem 0 tt _ (by unfold xx yy tt; ring)
  · exact pureMem 0 yy _ (by unfold xx yy tt; ring)
  · exact pureMem 0 xx _ (by unfold xx yy tt; ring)

theorem all_quartics (k : Fin 2) (p : R) (hp : p ∈ Poly.forms ℂ 3 4) :
    Pi.single k p ∈ N := by
  have bound : Poly.forms ℂ 3 4 ≤ N.comap (LinearMap.single ℂ (fun _ : Fin 2 => R) k) := by
    refine Poly.forms_le fun μ hm => ?_
    change Pi.single k (monomial μ (1 : ℂ)) ∈ N
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hm
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    exact by_exponents k _ _ _ hm
  exact bound hp

theorem quartic_zero :
    PowerSeries.coeff 4 (normalizedSeries (Poly.forms ℂ 3) fun i => Y i ^ 3) = 0 := by
  rw [normalizedSeries, PowerSeries.coeff_mk, div_eq_zero_iff, Nat.cast_eq_zero]
  exact .inl ((dimModulo_eq_zero_iff (V := vectors (Fin 2) (Poly.forms ℂ 3 4))).mpr (vectors_le all_quartics))

theorem prediction :
    PowerSeries.coeff 4 (truncation (regularSeries 3 fun _ : Fin 5 => 3)) = 0 := by
  apply coeff_truncation_of_nonpos le_rfl
  apply le_of_eq
  rw [Examples.coeff_regularSeries, Examples.count_five_cubics, Int.cast_zero]

theorem scalar (M : Fin 5 → Matrix (Fin 1) (Fin 1) R)
    (hl : ∀ i a b, M i a b ∈ Poly.forms ℂ 3 1) :
    1 ≤ PowerSeries.coeff 4 (normalizedSeries (Poly.forms ℂ 3) fun i => M i ^ 3) := by
  let f : Fin 5 → R := fun i => M i 0 0
  have he : (fun i => M i ^ 3) = (fun i => (f i) ^ 3 • (1 : Matrix (Fin 1) (Fin 1) R)) := by
    funext i
    ext1 a b
    fin_cases a
    fin_cases b
    simp [Matrix.mul_apply, pow_succ, f]
  rw [he, normalizedSeries_size_one]
  exact Examples.five_cubes_leave_something f fun i => hl i 0 0

/-- The least positive matrix size attaining the prediction in the paper's example. -/
theorem least :
    IsLeast {r : ℕ | ∃ Z : CommutingTuple (Poly.forms ℂ 3) (fun _ : Fin 5 => 1),
      Z.size = r ∧
      PowerSeries.coeff 4 (normalizedSeries (Poly.forms ℂ 3) fun i => Z.matrix i ^ 3) =
      PowerSeries.coeff 4 (truncation (regularSeries 3 fun _ : Fin 5 => 3))} 2 := by
  constructor
  · exact ⟨⟨2, by decide, Y, linear, commutes⟩, rfl, quartic_zero.trans prediction.symm⟩
  · rintro r ⟨Z, hr, hz⟩
    rw [← hr]
    obtain ⟨n, hn, M, hd, _⟩ := Z
    change 2 ≤ n
    change PowerSeries.coeff 4 (normalizedSeries (Poly.forms ℂ 3) fun i => M i ^ 3) = _ at hz
    by_contra! h
    have : n = 1 := by omega
    subst n
    have h1 := scalar M hd
    rw [hz, prediction] at h1
    norm_num at h1

#print axioms linear
#print axioms commutes
#print axioms all_quartics
#print axioms quartic_zero
#print axioms prediction
#print axioms scalar
#print axioms least
end Froberg.Cubes
end
