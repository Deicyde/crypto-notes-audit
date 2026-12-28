import GroupDiameter.Sign

/-! # Conditional uniformity from two additive sign bounds -/

noncomputable section
namespace GroupDiameter.Rare196
open Equiv Finset Real
variable {I : Type} [Fintype I] {ε : ℝ}

theorem oriented (a b s : I → ℝ) (M A B : ℝ)
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i)
    (atot : ∑ i, a i = 1) (btot : ∑ i, b i = 1)
    (amean : ∑ i, a i * s i = A) (bmean : ∑ i, b i * s i = B)
    (signs : ∀ i, s i = 1 ∨ s i = -1)
    (ha : ∀ i, |M*a i - 1 - A*s i| ≤ ε)
    (hb : ∀ i, |M*b i - 1 - B*s i| ≤ ε) :
    |M*(∑ i, a i*b i) - 1 - A*B| ≤ ε*((1-A)/2 + (1+B)/2) := by
  let x := fun i => (a i - a i*s i)/2
  let y := fun i => (b i + b i*s i)/2
  have sx : ∑ i, x i = (1-A)/2 := by
    simp only [x, ← sum_div, sum_sub_distrib, atot, amean]
  have sy : ∑ i, y i = (1+B)/2 := by
    simp only [y, ← sum_div, sum_add_distrib, btot, bmean]
  let r := fun i => M*(a i*b i) - ((1-B)*x i + (1+A)*y i)
  have pt (i : I) : |r i| ≤ ε*(x i + y i) := by
    rcases signs i with h | h
    · have e : r i = (M*a i - 1 - A*s i)*b i := by dsimp [r, x, y]; rw [h]; ring
      have t : x i + y i = b i := by dsimp [x, y]; rw [h]; ring
      rw [e, t, abs_mul, abs_of_nonneg (bn i)]
      exact mul_le_mul_of_nonneg_right (ha i) (bn i)
    · have e : r i = (M*b i - 1 - B*s i)*a i := by dsimp [r, x, y]; rw [h]; ring
      have t : x i + y i = a i := by dsimp [x, y]; rw [h]; ring
      rw [e, t, abs_mul, abs_of_nonneg (an i)]
      exact mul_le_mul_of_nonneg_right (hb i) (an i)
  have eq : ∑ i, r i = M*(∑ i, a i*b i) - 1 - A*B := by
    simp only [r, sum_sub_distrib, sum_add_distrib, ← mul_sum, sx, sy]
    ring
  rw [← eq, ← sx, ← sy, ← sum_add_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => pt i)

/-- Choose the orientation for which the weighted mass fits the target mass. -/
theorem budget {A B : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (order : B ≤ A) :
    (1-A)/2 + (1+B)/2 ≤ 1+A*B := by
  rw [abs_le] at hA hB
  rcases le_total A 0 with h | h
  · linarith only [order, mul_nonneg_of_nonpos_of_nonpos h (order.trans h)]
  rcases le_total 0 B with k | k
  · linarith only [order, mul_nonneg h k]
  have first := mul_nonneg h (show 0 ≤ 1+B by linarith [hB.1])
  have second := mul_nonneg (neg_nonneg.mpr k) (show 0 ≤ 1-A by linarith [hA.2])
  linarith only [first, second]

theorem relative_arrays (a b s : I → ℝ) (M A B : ℝ)
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i)
    (atot : ∑ i, a i = 1) (btot : ∑ i, b i = 1)
    (amean : ∑ i, a i*s i = A) (bmean : ∑ i, b i*s i = B)
    (signs : ∀ i, s i = 1 ∨ s i = -1)
    (ha : ∀ i, |M*a i - 1 - A*s i| ≤ ε) (hb : ∀ i, |M*b i - 1 - B*s i| ≤ ε)
    (hA : |A| ≤ 1) (hB : |B| ≤ 1) (he : 0 ≤ ε) :
    |M*(∑ i, a i*b i) - 1 - A*B| ≤ ε*(1+A*B) := by
  rcases le_total B A with h | h
  · exact (oriented a b s M A B an bn atot btot amean bmean signs ha hb).trans
      (mul_le_mul_of_nonneg_left (budget hA hB h) he)
  · rw [show (∑ i, a i*b i) = ∑ i, b i*a i from sum_congr rfl fun i _ => mul_comm _ _, mul_comm A B]
    exact (oriented b a s M B A bn an btot atot bmean amean signs hb ha).trans
      (mul_le_mul_of_nonneg_left (budget hB hA h) he)

variable {n : ℕ}
abbrev G (n : ℕ) := Perm (Fin n)

def parity (g h : G n) := sgn h = sgn g

def Relative (ε : ℝ) (μ : Law (G n)) : Prop :=
  ∀ g, |n.factorial*μ.mass g - 2*μ.pr (parity g)| ≤ ε*(2*μ.pr (parity g))

theorem signs (g : G n) : sgn g = 1 ∨ sgn g = -1 := by
  by_cases h : g ∈ alternatingGroup (Fin n)
  · exact Or.inl (sgn_of_even h)
  · exact Or.inr (sgn_of_odd h)

theorem class_bias (μ : Law (G n)) (g : G n) :
    2*μ.pr (parity g) = 1 + μ.ex sgn * sgn g := by
  classical
  rw [Law.pr_eq, ← Law.ex_const_mul]
  calc
    _ = μ.ex (fun h => 1 + sgn h * sgn g) := by
      apply Law.ex_congr
      intro h
      rcases signs h with hh | hh <;> rcases signs g with hg | hg <;> norm_num [parity, hh, hg]
    _ = _ := by rw [Law.ex_add, Law.ex_const, Law.ex_mul_const]

theorem bias_mul (μ ν : Law (G n)) : (μ*ν).ex sgn = μ.ex sgn * ν.ex sgn := by
  change (μ.ex fun h => ν.ex fun k => sgn (h*k)) = _
  simp only [sgn_mul, Law.ex_const_mul, Law.ex_mul_const]

def mate (g : G n) : G n ≃ G n :=
  ⟨fun h => h⁻¹*g, fun k => g*k⁻¹, by intro h; group, by intro k; group⟩

theorem product_mass (μ ν : Law (G n)) (g : G n) :
    (μ*ν).mass g = ∑ h, μ.mass h * ν.mass (mate g h) := by
  change (μ.ex fun h => (ν.map (fun k => h*k)).mass g) = _
  rw [Law.ex_eq_sum_mass]
  refine sum_congr rfl fun h _ => congrArg (μ.mass h * ·) ?_
  rw [Law.mass_map, Law.mass]
  apply Law.pr_congr
  intro k
  exact eq_inv_mul_iff_mul_eq.symm

theorem mate_bias (ν : Law (G n)) (g : G n) :
    (∑ h, ν.mass (mate g h) * sgn h) = ν.ex sgn * sgn g := by
  rw [Law.ex_eq_sum_mass, ← Equiv.sum_comp (mate g) (fun h => ν.mass h * sgn h), sum_mul]
  refine sum_congr rfl fun h _ => ?_
  change ν.mass (h⁻¹*g) * sgn h = ν.mass (h⁻¹*g) * sgn (h⁻¹*g) * sgn g
  rw [sgn_mul, sgn_inv]
  rcases signs g with hg | hg <;> rw [hg] <;> ring

/-- The error factor is unchanged. The two laws need not coincide or commute. -/
theorem relative_product {μ ν : Law (G n)} (ha : UniformUpToSign ε μ)
    (hb : UniformUpToSign ε ν) : Relative ε (μ*ν) := by
  intro g
  have e : 0 ≤ ε := (abs_nonneg _).trans (ha g)
  have m : |μ.ex sgn| ≤ 1 := μ.abs_ex_le_const fun h => (abs_sgn h).le
  have r : |ν.ex sgn * sgn g| ≤ 1 := by
    rw [abs_mul, abs_sgn, mul_one]
    exact ν.abs_ex_le_const fun h => (abs_sgn h).le
  rw [class_bias, bias_mul, product_mass, mul_assoc (μ.ex sgn) (ν.ex sgn), sub_add_eq_sub_sub]
  refine relative_arrays μ.mass (fun h => ν.mass (mate g h)) sgn n.factorial
    (μ.ex sgn) (ν.ex sgn * sgn g) μ.mass_nonneg (fun h => ν.mass_nonneg _)
    μ.sum_mass ((Equiv.sum_comp (mate g) ν.mass).trans ν.sum_mass)
    (μ.ex_eq_sum_mass sgn).symm (mate_bias ν g) signs ha ?_ m r e
  intro h
  have val : sgn (mate g h) = sgn g * sgn h := by
    change sgn (h⁻¹*g) = _
    rw [sgn_mul, sgn_inv, mul_comm]
  simpa only [val, mul_assoc] using hb (mate g h)

theorem conditional {μ : Law (G n)} (h : Relative ε μ) (g : G n)
    (positive : 0 < μ.pr (parity g)) :
    |(n.factorial : ℝ)/2 * (μ.cond (parity g)).mass g - 1| ≤ ε := by
  classical
  rw [Law.mass_cond positive, ite_eq_left (show parity g g from rfl)]
  have den : 0 < 2*μ.pr (parity g) := mul_pos two_pos positive
  rw [show (n.factorial : ℝ)/2 * (μ.mass g / μ.pr (parity g)) - 1 =
      (n.factorial*μ.mass g - 2*μ.pr (parity g)) / (2*μ.pr (parity g)) by field_simp,
    abs_div, abs_of_pos den]
  exact (div_le_iff₀ den).mpr (h g)

theorem occupied {μ : Law (G n)} (h : Relative ε μ) (small : ε < 1)
    (g : G n) (positive : 0 < μ.pr (parity g)) : 0 < μ.mass g := by
  by_contra! bad
  have b := (abs_le.mp (h g)).1
  have u := mul_nonpos_of_nonneg_of_nonpos n.factorial.cast_nonneg bad
  have v := mul_lt_mul_of_pos_right small (mul_pos two_pos positive)
  linarith only [b, u, v]

#print axioms oriented
#print axioms budget
#print axioms relative_arrays
#print axioms signs
#print axioms class_bias
#print axioms bias_mul
#print axioms product_mass
#print axioms mate_bias
#print axioms relative_product
#print axioms conditional
#print axioms occupied
end GroupDiameter.Rare196
end

/-! ## The sharper small-error estimate for two factors -/

noncomputable section
namespace GroupDiameter.Rare196
open Equiv Finset
variable {I : Type} [Fintype I] {ε : ℝ} {n : ℕ}

theorem centered {η : ℝ} (a b s : I → ℝ) (M A B : ℝ) (card : (Fintype.card I : ℝ) = M)
    (pos : 0 < M) (balanced : ∑ i, s i = 0) (sign : ∀ i, s i = 1 ∨ s i = -1)
    (atot : ∑ i, a i = 1) (btot : ∑ i, b i = 1)
    (amean : ∑ i, a i*s i = A) (bmean : ∑ i, b i*s i = B)
    (ha : ∀ i, |M*a i - 1 - A*s i| ≤ ε)
    (hb : ∀ i, |M*b i - 1 - B*s i| ≤ η) (he : 0 ≤ ε) :
    |M*(∑ i, a i*b i) - 1 - A*B| ≤ ε*η := by
  let R := fun i => (M*a i - 1 - A*s i)*(M*b i - 1 - B*s i)
  have eq : ∑ i, R i = M*(M*(∑ i, a i*b i) - 1 - A*B) := by
    calc
      _ = ∑ i, (M^2*(a i*b i) - M*a i - (M*B)*(a i*s i) - M*b i -
            (M*A)*(b i*s i) + (1+A*B) + (A+B)*s i) := by
          refine sum_congr rfl fun i _ => ?_
          rcases sign i with h | h <;> dsimp [R] <;> rw [h] <;> ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, atot, btot, amean, bmean,
          balanced, sum_const, card_univ, nsmul_eq_mul, card]
        ring
  apply (mul_le_mul_iff_right₀ pos).mp
  have rabs : |∑ i, R i| = M*|M*(∑ i, a i*b i) - 1 - A*B| := by
    rw [eq, abs_mul, abs_of_pos pos]
  rw [← rabs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => ε*η) ?_).trans_eq ?_)
  · intro i _
    simp only [R, abs_mul]
    exact mul_le_mul (ha i) (hb i) (abs_nonneg _) he
  · rw [sum_const, card_univ, nsmul_eq_mul, card]

theorem sharpen {A B z : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (he : 0 ≤ ε) (small : ε ≤ 1)
    (quad : z ≤ ε^2) (left : z ≤ ε*((1-A)/2+(1+B)/2))
    (right : z ≤ ε*((1-B)/2+(1+A)/2)) : z ≤ ε/(2-ε)*(1+A*B) := by
  have den : 0 < 2-ε := by linarith
  have key (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (eq : 2*u-u^2 ≤ 1+A*B)
      (hz : z ≤ ε*u) : z ≤ ε/(2-ε)*(1+A*B) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ den]
    rcases le_total u ε with h | h
    · have d : u*(2-ε) ≤ 1+A*B := by nlinarith only [eq, mul_nonneg hu (sub_nonneg.mpr h)]
      nlinarith only [mul_le_mul_of_nonneg_right hz den.le, mul_le_mul_of_nonneg_left d he]
    · have d : ε*(2-ε) ≤ 1+A*B := by
        nlinarith only [eq, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-u-ε by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right quad den.le, mul_le_mul_of_nonneg_left d he]
  rw [abs_le] at hA hB
  rcases le_total B A with h | h
  · exact key ((1-A)/2+(1+B)/2) (by linarith [hA.2,hB.1]) (by linarith) (by nlinarith [sq_nonneg (A+B)]) left
  · exact key ((1-B)/2+(1+A)/2) (by linarith [hB.2,hA.1]) (by linarith) (by nlinarith [sq_nonneg (A+B)]) right

theorem zero_sign (hn : 2 ≤ n) : ∑ h : G n, sgn h = 0 := by
  let τ := Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, hn⟩
  have odd : sgn τ = -1 := by rw [sgn, Perm.sign_swap (by simp)]; simp
  have flip := Equiv.sum_comp (Equiv.mulLeft τ) sgn
  change (∑ h, sgn (τ*h)) = ∑ h : G n, sgn h at flip
  simp only [sgn_mul, odd, ← mul_sum] at flip
  linarith

theorem sharp_product {μ ν : Law (G n)} (hn : 2 ≤ n) (small : ε ≤ 1)
    (ha : UniformUpToSign ε μ) (hb : UniformUpToSign ε ν) :
    Relative (ε/(2-ε)) (μ*ν) := by
  intro g
  let a := μ.mass
  let b := fun h => ν.mass (mate g h)
  let M : ℝ := n.factorial
  let A := μ.ex sgn
  let B := ν.ex sgn * sgn g
  have one : ∑ h, b h = 1 := (Equiv.sum_comp (mate g) ν.mass).trans ν.sum_mass
  have ma : ∑ h, a h*sgn h = A := (μ.ex_eq_sum_mass sgn).symm
  have mb : ∑ h, b h*sgn h = B := mate_bias ν g
  have e : 0 ≤ ε := (abs_nonneg _).trans (ha g)
  have m : |A| ≤ 1 := μ.abs_ex_le_const fun h => (abs_sgn h).le
  have r : |B| ≤ 1 := by
    dsimp [B]
    rw [abs_mul, abs_sgn, mul_one]
    exact ν.abs_ex_le_const fun h => (abs_sgn h).le
  have h' (h : G n) : |M*b h - 1 - B*sgn h| ≤ ε := by
    have val : sgn (mate g h) = sgn g * sgn h := by
      change sgn (h⁻¹*g) = _
      rw [sgn_mul, sgn_inv, mul_comm]
    simpa only [val, mul_assoc, M, b, B] using hb (mate g h)
  have card : (Fintype.card (G n) : ℝ) = M := by simp [G, Fintype.card_perm, M]
  have pos : 0 < M := Nat.cast_pos.mpr n.factorial_pos
  have nn : ∀ i, 0 ≤ b i := fun _ => ν.mass_nonneg _
  rw [class_bias, bias_mul, product_mass, mul_assoc (μ.ex sgn) (ν.ex sgn), sub_add_eq_sub_sub]
  apply sharpen m r e small
  · rw [sq]
    exact centered a b sgn M A B card pos (zero_sign hn) signs μ.sum_mass one ma mb ha h' e
  · exact oriented a b sgn M A B μ.mass_nonneg nn μ.sum_mass one ma mb signs ha h'
  · change |M*(∑ i, a i*b i) - 1 - A*B| ≤ _
    rw [show (∑ i, a i*b i) = ∑ i, b i*a i from sum_congr rfl fun i _ => mul_comm _ _, mul_comm A B]
    exact oriented b a sgn M B A nn μ.mass_nonneg one μ.sum_mass mb ma signs h' ha

#print axioms centered
#print axioms sharpen
#print axioms zero_sign
#print axioms sharp_product
end GroupDiameter.Rare196
end


/-! ## Preserving the exact coefficient in the proof of Theorem 1.4 -/

noncomputable section
namespace GroupDiameter.Rare196
open Equiv Real

-- Replayed verbatim from Third.lean in this local namespace.
/-- Suppose that a product of at least `a` factors with property `P` always has property `Q`. Then a product of at least
`b a` such factors can be cut into `b` consecutive blocks with property `Q`. -/
theorem exists_blocks {M : Type*} [Monoid M] {P Q : M → Prop} {a b : ℕ}
    (block : ∀ l : List M, (∀ x ∈ l, P x) → a ≤ l.length → Q l.prod) (hb : 1 ≤ b) {L : List M} (hL : ∀ x ∈ L, P x)
    (long : b * a ≤ L.length) : ∃ B : List M, B.length = b ∧ (∀ y ∈ B, Q y) ∧ B.prod = L.prod := by
  induction b, hb using Nat.le_induction generalizing L with
  | base => exact ⟨[L.prod], rfl, by simpa using block L hL (by omega), by simp⟩
  | succ b _ ih =>
    rw [Nat.succ_mul] at long
    obtain ⟨B, rfl, hB, prod⟩ := ih (L := L.drop a) (fun x hx => hL x (List.mem_of_mem_drop hx)) (by simp; omega)
    have first := block (L.take a) (fun x hx => hL x (List.mem_of_mem_take hx)) (by simp; omega)
    exact ⟨(L.take a).prod :: B, rfl, List.forall_mem_cons.2 ⟨first, hB⟩, by simp [prod]⟩

-- Frozen propositions from Statements.lean.
/-- A convolution of at least `r` measures, each of which mixes a third of the points, is close to uniform on the whole
group, except for a possible bias in its sign. The number `r` does not depend on `n`. -/
def ThirdToWholeGroup : Prop :=
  ∃ r ≥ 1, ∃ C : ℝ, ∀ n ≥ 1, ∀ μs : List (Law (Perm (Fin n))),
    (∀ μ ∈ μs, Mixes μ (n / 3)) → r ≤ μs.length → UniformUpToSign (C / n) μs.prod

/-- **Theorem 1.4.** A convolution of `C (log n / log t)^(30 log n)` measures, each of which mixes a number `t` of
points that is past the threshold, is uniform up to sign, with relative error `C / n`. -/
def WholeGroup : Prop :=
  ∃ C : ℝ, ∀ (n t : ℕ) (μs : List (Law (Perm (Fin n)))), PastThreshold n t → (∀ μ ∈ μs, Mixes μ t) →
    C * (log n / log t) ^ (30 * log n) ≤ μs.length → UniformUpToSign (C / n) μs.prod

/-- The conclusion of the upstream integer doubling lemma before the final
relaxation of the integer threshold. -/
def Doublings : Prop :=
  ∀ {n t : ℕ}, PastThreshold n t → ∃ q : ℕ, q / (43 * log n) ≤ log (log n) - log (log t) ∧
    ∀ μs : List (Law (Perm (Fin n))), (∀ μ ∈ μs, Mixes μ t) → 2 ^ q ≤ μs.length → Mixes μs.prod (n / 3)

def FinalAt (r : ℕ) (C : ℝ) : Prop :=
  ∀ n ≥ 1, ∀ μs : List (Law (Perm (Fin n))),
    (∀ μ ∈ μs, Mixes μ (n / 3)) → r ≤ μs.length → UniformUpToSign (C / n) μs.prod

def Joint (C : ℝ) : Prop :=
  ∀ (n t : ℕ) (μs : List (Law (Perm (Fin n)))), PastThreshold n t → (∀ μ ∈ μs, Mixes μ t) →
    C * (log n / log t) ^ (30 * log n) ≤ μs.length →
      UniformUpToSign (C / n) μs.prod ∧ Relative (C / n) μs.prod ∧
      (C / n ≤ 1 → Relative ((C / n)/(2-C/n)) μs.prod) ∧
      ∀ g, 0 < μs.prod.pr (parity g) →
        |(n.factorial : ℝ)/2 * (μs.prod.cond (parity g)).mass g - 1| ≤ C / n

/-- This is the numerical step of Third.lean:51–56, retaining its power of two. -/
theorem integer_cap {n t q : ℕ} (h : PastThreshold n t)
    (few : q / (43 * log n) ≤ log (log n) - log (log t)) :
    (2 : ℝ) ^ q ≤ (log n / log t) ^ (30 * log n) := by
  have two := h.two_le
  have le := h.le
  have nt : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have nn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have tpos := log_pos nt
  have npos := log_pos nn
  rw [div_le_iff₀ (by positivity)] at few
  rw [← rpow_natCast, rpow_def_of_pos two_pos, rpow_def_of_pos (div_pos npos tpos), exp_le_exp,
    log_div npos.ne' tpos.ne']
  linarith [mul_le_mul_of_nonneg_right (by linarith [log_two_lt_d9] : log 2 ≤ 30 / 43) q.cast_nonneg]

/-- For every pair of witnesses of the last stage, use the very same maximum
as the formal outer proof, even if the last stage has a small error constant. -/
theorem same_witness (ladder : Doublings) {r : ℕ} (hr : 1 ≤ r) {C : ℝ}
    (last : FinalAt r C) : Joint (max (2 * r : ℝ) C) := by
  intro n t μs h mixes long
  have hn : 1 ≤ n := by have := h.two_le; have := h.le; omega
  obtain ⟨q, few, enough⟩ := ladder h
  have bound := integer_cap h few
  have nonneg : (0 : ℝ) ≤ max (2*r : ℝ) C :=
    le_trans (by positivity : (0 : ℝ) ≤ 2*r) (le_max_left _ _)
  have budget : 2*r*(2^q) ≤ μs.length := by
    have b := (mul_le_mul (le_max_left (2*r : ℝ) C) bound (by positivity) nonneg).trans long
    exact_mod_cast b
  obtain ⟨parts, size, each, same⟩ := exists_blocks (a := 2^q) (b := 2*r)
    (P := (Mixes · t)) (Q := (Mixes · (n / 3))) enough (by omega) mixes budget
  rw [← same]
  have good (l : List (Law (G n))) (incl : ∀ x ∈ l, x ∈ parts) (big : r ≤ l.length) :
      UniformUpToSign (max (2*r : ℝ) C / n) l.prod :=
    (last n hn l (fun x hx => each x (incl x hx)) big).mono
      (div_le_div_of_nonneg_right (le_max_right _ _) n.cast_nonneg)
  have a := good (parts.take r) (fun _ hx => List.mem_of_mem_take hx) (by simp; omega)
  have b := good (parts.drop r) (fun _ hx => List.mem_of_mem_drop hx) (by simp; omega)
  have rel := relative_product a b
  rw [← List.prod_append, List.take_append_drop] at rel
  refine ⟨good parts (fun _ hx => hx) (by omega), rel, fun small => ?_, conditional rel⟩
  have sharper := sharp_product (h.two_le.trans h.le) small a b
  rw [← List.prod_append, List.take_append_drop] at sharper
  exact sharper

theorem joint_of_stages (ladder : Doublings) (stage : ThirdToWholeGroup) : ∃ C, Joint C := by
  obtain ⟨r, hr, C, last⟩ := stage
  exact ⟨_, same_witness ladder hr (C := C) last⟩

theorem includes_original (h : ∃ C, Joint C) : WholeGroup := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, fun n t l past mixes long => (h n t l past mixes long).1⟩

#print axioms exists_blocks
#print axioms integer_cap
#print axioms same_witness
#print axioms joint_of_stages
#print axioms includes_original
end GroupDiameter.Rare196
end

/-! ## Retaining the small class in a longer product -/

noncomputable section
namespace GroupDiameter.Rare196
open Equiv Finset
variable {I : Type} [Fintype I] {ε δ : ℝ} {n : ℕ}

theorem weighted_step (a b s : I → ℝ) (M A B : ℝ) (card : (Fintype.card I : ℝ) = M)
    (pos : 0 < M) (balanced : ∑ i, s i = 0) (sign : ∀ i, s i = 1 ∨ s i = -1)
    (atot : ∑ i, a i = 1) (btot : ∑ i, b i = 1)
    (amean : ∑ i, a i*s i = A) (bmean : ∑ i, b i*s i = B)
    (bn : ∀ i, 0 ≤ b i)
    (ha : ∀ i, |M*a i - 1 - A*s i| ≤ δ*ε)
    (hrel : ∀ i, |M*a i - 1 - A*s i| ≤ δ*(1+A*s i))
    (hb : ∀ i, |M*b i - 1 - B*s i| ≤ ε) :
    |M*(∑ i, a i*b i) - 1 - A*B| ≤ δ*ε*((1-A)/2+(1+B)/2) := by
  let R := fun i => M*a i - 1 - A*s i
  have zero : ∑ i, R i = 0 := by
    simp only [R, sum_sub_distrib, ← mul_sum, atot, balanced, sum_const, card_univ, nsmul_eq_mul, card]
    ring
  have cancel : ∑ i, R i*s i = 0 := by
    calc
      _ = ∑ i, (M*(a i*s i) - s i - A) := by
        refine sum_congr rfl fun i _ => ?_
        rcases sign i with h | h <;> dsimp [R] <;> rw [h] <;> ring
      _ = _ := by
        simp only [sum_sub_distrib, ← mul_sum, amean, balanced, sum_const, card_univ, nsmul_eq_mul, card]
        ring
  let r := fun i => R i * (M*b i - (1-B)/2*(1-s i))
  let w := fun i => (1-A)/2*(1-s i) + M/2*(b i+b i*s i)
  have eq : ∑ i, r i = M*(M*(∑ i, a i*b i) - 1 - A*B) := by
    calc
      _ = ∑ i, (M^2*(a i*b i) - M*b i - M*A*(b i*s i) - (1-B)/2*(R i-R i*s i)) := by
        refine sum_congr rfl fun i _ => ?_
        dsimp [r, R]
        ring
      _ = _ := by
        simp only [sum_sub_distrib, ← mul_sum, btot, bmean, zero, cancel]
        ring
  have wt : ∑ i, w i = M*((1-A)/2+(1+B)/2) := by
    simp only [w, sum_add_distrib, sum_sub_distrib, ← mul_sum, btot, bmean, balanced,
      sum_const, card_univ, nsmul_eq_mul, card]
    ring
  have point (i : I) : |r i| ≤ δ*ε*w i := by
    rcases sign i with h | h
    · have e : r i = R i*(M*b i) := by dsimp [r]; rw [h]; ring
      have t : w i = M*b i := by dsimp [w]; rw [h]; ring
      have nn := mul_nonneg pos.le (bn i)
      rw [e, t, abs_mul, abs_of_nonneg nn]
      exact mul_le_mul_of_nonneg_right (ha i) nn
    · have e : r i = R i*(M*b i - 1 - B*s i) := by dsimp [r]; rw [h]; ring
      have t : w i = 1+A*s i := by dsimp [w]; rw [h]; ring
      rw [e, t, abs_mul]
      exact (mul_le_mul (hrel i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (hrel i))).trans_eq (by ring)
  apply (mul_le_mul_iff_right₀ pos).mp
  have v := (abs_sum_le_sum_abs r univ).trans (sum_le_sum fun i _ => point i)
  rw [eq, abs_mul, abs_of_pos pos, ← mul_sum, wt] at v
  exact v.trans_eq (by ring)

theorem weighted_arrays (a b s : I → ℝ) (M A B : ℝ) (card : (Fintype.card I : ℝ) = M)
    (pos : 0 < M) (balanced : ∑ i, s i = 0) (sign : ∀ i, s i = 1 ∨ s i = -1)
    (atot : ∑ i, a i = 1) (btot : ∑ i, b i = 1)
    (amean : ∑ i, a i*s i = A) (bmean : ∑ i, b i*s i = B)
    (bn : ∀ i, 0 ≤ b i)
    (ha : ∀ i, |M*a i - 1 - A*s i| ≤ δ*ε)
    (hrel : ∀ i, |M*a i - 1 - A*s i| ≤ δ*(1+A*s i))
    (hb : ∀ i, |M*b i - 1 - B*s i| ≤ ε)
    (hA : |A| ≤ 1) (hB : |B| ≤ 1) (he : 0 ≤ δ*ε) :
    |M*(∑ i, a i*b i) - 1 - A*B| ≤ δ*ε*(1+A*B) := by
  rcases le_total B A with h | h
  · exact (weighted_step a b s M A B card pos balanced sign atot btot amean bmean bn ha hrel hb).trans
      (mul_le_mul_of_nonneg_left (budget hA hB h) he)
  · have rev (i : I) : -s i = 1 ∨ -s i = -1 := by
      rcases sign i with p | p <;> simp [p]
    have m := weighted_step (δ := δ) (ε := ε) a b (fun i => -s i) M (-A) (-B)
      card pos (by rw [sum_neg_distrib, balanced, neg_zero]) rev atot btot
      (by simp only [mul_neg, sum_neg_distrib, amean]) (by simp only [mul_neg, sum_neg_distrib, bmean])
      bn (by simpa only [neg_mul_neg] using ha) (by simpa only [neg_mul_neg] using hrel)
      (by simpa only [neg_mul_neg] using hb)
    have r := budget (A := -A) (B := -B) (by rwa [abs_neg]) (by rwa [abs_neg]) (neg_le_neg h)
    simpa only [neg_mul_neg] using m.trans (mul_le_mul_of_nonneg_left r he)

theorem product_step {μ ν : Law (G n)} (hn : 2 ≤ n) {α : ℝ}
    (ha : UniformUpToSign α μ) (hb : UniformUpToSign ε ν) :
    UniformUpToSign (α*ε) (μ*ν) ∧
    (α = δ*ε → Relative δ μ → Relative α (μ*ν)) := by
  have at_target (g : G n) :
      |n.factorial*(μ*ν).mass g - 1 - (μ*ν).ex sgn*sgn g| ≤ α*ε ∧
      (α = δ*ε → Relative δ μ →
        |n.factorial*(μ*ν).mass g - 2*(μ*ν).pr (parity g)| ≤ α*(2*(μ*ν).pr (parity g))) := by
    let a := μ.mass
    let b := fun h => ν.mass (mate g h)
    let M : ℝ := n.factorial
    let A := μ.ex sgn
    let B := ν.ex sgn * sgn g
    have one : ∑ h, b h = 1 := (Equiv.sum_comp (mate g) ν.mass).trans ν.sum_mass
    have ma : ∑ h, a h*sgn h = A := (μ.ex_eq_sum_mass sgn).symm
    have mb : ∑ h, b h*sgn h = B := mate_bias ν g
    have e : 0 ≤ α := (abs_nonneg _).trans (ha g)
    have m : |A| ≤ 1 := μ.abs_ex_le_const fun h => (abs_sgn h).le
    have r : |B| ≤ 1 := by
      dsimp [B]
      rw [abs_mul, abs_sgn, mul_one]
      exact ν.abs_ex_le_const fun h => (abs_sgn h).le
    have h' (h : G n) : |M*b h - 1 - B*sgn h| ≤ ε := by
      have val : sgn (mate g h) = sgn g * sgn h := by
        change sgn (h⁻¹*g) = _
        rw [sgn_mul, sgn_inv, mul_comm]
      simpa only [val, mul_assoc, M, b, B] using hb (mate g h)
    have card : (Fintype.card (G n) : ℝ) = M := by simp [G, Fintype.card_perm, M]
    have pos : 0 < M := Nat.cast_pos.mpr n.factorial_pos
    have nn : ∀ i, 0 ≤ b i := fun _ => ν.mass_nonneg _
    constructor
    · rw [bias_mul, product_mass, mul_assoc (μ.ex sgn) (ν.ex sgn)]
      exact centered a b sgn M A B card pos (zero_sign hn) signs μ.sum_mass one ma mb ha h' e
    · intro eq rel
      subst α
      have rel' (i : G n) : |M*a i - 1 - A*sgn i| ≤ δ*(1+A*sgn i) := by
        have p := rel i
        rw [class_bias, sub_add_eq_sub_sub] at p
        exact p
      rw [class_bias, bias_mul, product_mass, mul_assoc (μ.ex sgn) (ν.ex sgn), sub_add_eq_sub_sub]
      exact weighted_arrays a b sgn M A B card pos (zero_sign hn) signs μ.sum_mass one ma mb nn ha rel' h' m r e
  exact ⟨fun g => (at_target g).1, fun h h' g => (at_target g).2 h h'⟩

theorem many {l : List (Law (G n))} (hn : 2 ≤ n)
    (each : ∀ μ ∈ l, UniformUpToSign ε μ) (size : 2 ≤ l.length) :
    UniformUpToSign (ε^l.length) l.prod ∧ Relative (ε^(l.length-1)) l.prod := by
  induction l using List.reverseRecOn with
  | nil => simp at size
  | append_singleton l a ih =>
    simp only [List.forall_mem_append, List.forall_mem_singleton] at each
    rw [List.length_append, List.length_singleton] at size ⊢
    rw [List.prod_append, List.prod_singleton, Nat.add_sub_cancel, pow_succ]
    by_cases one : l.length = 1
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp one
      have u := each.1 b (by simp)
      simp only [List.length_singleton, List.prod_singleton, pow_one]
      exact ⟨(product_step (δ := 1) hn u each.2).1, relative_product u each.2⟩
    · obtain ⟨u, v⟩ := ih each.1 (by omega)
      have eq : ε^l.length = ε^(l.length-1)*ε := by rw [← pow_succ, show l.length-1+1 = l.length by omega]
      have both := product_step (δ := ε^(l.length-1)) hn u each.2
      exact ⟨both.1, both.2 eq v⟩

#print axioms weighted_step
#print axioms weighted_arrays
#print axioms product_step
#print axioms many
end GroupDiameter.Rare196
end

noncomputable section
namespace GroupDiameter.Rare196
open Equiv Real

theorem many_at (ladder : Doublings) {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    {C : ℝ} (last : FinalAt r C) (room : (k*r : ℝ) ≤ C) {n t : ℕ}
    {l : List (Law (G n))} (h : PastThreshold n t) (mixes : ∀ μ ∈ l, Mixes μ t)
    (long : C * (log n / log t) ^ (30 * log n) ≤ l.length) :
    UniformUpToSign ((C/n)^k) l.prod ∧ Relative ((C/n)^(k-1)) l.prod := by
  have hn := h.two_le.trans h.le
  obtain ⟨q, few, enough⟩ := ladder h
  have bound := integer_cap h few
  have nonneg : 0 ≤ C := le_trans (by positivity : (0 : ℝ) ≤ k*r) room
  have budget : (k*r)*(2^q) ≤ l.length := by
    have b := (mul_le_mul room bound (by positivity) nonneg).trans long
    exact_mod_cast b
  obtain ⟨pieces, count, good, first⟩ := exists_blocks (a := 2^q) (b := k*r)
    (P := (Mixes · t)) (Q := (Mixes · (n / 3))) enough
    (Nat.mul_pos (by omega) hr) mixes budget
  obtain ⟨blocks, size, each, second⟩ := exists_blocks (a := r) (b := k)
    (P := (Mixes · (n / 3))) (Q := UniformUpToSign (C/n)) (last n (by omega))
    (by omega) good count.ge
  rw [← first, ← second]
  simpa only [size] using many hn each (by omega)

theorem fifty (ladder : Doublings) {r : ℕ} (hr : 1 ≤ r) {C : ℝ}
    (last : FinalAt r C) (room : (50*r : ℝ) ≤ C) {n t : ℕ}
    {l : List (Law (G n))} (h : PastThreshold n t) (mixes : ∀ μ ∈ l, Mixes μ t)
    (long : C * (log n / log t) ^ (30 * log n) ≤ l.length)
    (g : G n) (positive : 0 < l.prod.pr (parity g)) :
    |(n.factorial : ℝ)/2 * (l.prod.cond (parity g)).mass g - 1| ≤ (C/n)^49 := by
  exact conditional (many_at (k := 50) ladder hr (by decide) last (by simpa using room)
    h mixes long).2 g positive

#print axioms many_at
#print axioms fifty

end GroupDiameter.Rare196
end
