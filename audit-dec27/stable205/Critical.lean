import ThreeQueryLCC.Correctors.Majorant

noncomputable section
namespace ThreeQueryLCC.Correctors.Audit

open Finset

def step (r : ℝ) := 1 / 3 + (4 / 3) * r ^ 3

def radius : ℕ → ℝ
  | 0 => 0
  | n+1 => step (radius n)

theorem radius_range (n : ℕ) : 0 ≤ radius n ∧ radius n ≤ 1/2 := by
  induction n with
  | zero => norm_num [radius]
  | succ n ih =>
    rw [radius, step]
    have h := pow_le_pow_left₀ ih.1 ih.2 3
    constructor
    · have := ih.1
      positivity
    · linarith

theorem gap_bound (n : ℕ) : (1 - 2 * radius n) * (n + 1 : ℝ) ≤ 1 := by
  induction n with
  | zero => norm_num [radius]
  | succ n ih =>
    let d := 1 - 2 * radius n
    let e := 1 - 2 * radius (n+1)
    obtain ⟨a,b⟩ := radius_range n
    have hd : 0 ≤ d := by dsimp [d]; linarith
    have h1 : d ≤ 1 := by dsimp [d]; linarith
    have rate : e * (1+d) ≤ d := by
      have ident : d - e * (1+d) = d^3 * (2-d) / 3 := by
        dsimp [d,e]
        rw [radius,step]
        ring
      have : 0 ≤ 2-d := by linarith
      apply sub_nonneg.mp
      rw [ident]
      positivity
    change e * (↑(n+1) + 1 : ℝ) ≤ 1
    push_cast
    have old : d * (n + 1 : ℝ) ≤ 1 := ih
    apply le_of_mul_le_mul_right _ (show 0 < 1 + d by positivity)
    nlinarith [mul_le_mul_of_nonneg_right rate (show (0 : ℝ) ≤ n + 1 + 1 by positivity)]

variable {ι A : Type} [Fintype A] {Φ : (ι × A → ℝ) → ι × A → ℝ}

def approx (f : (ι × A → ℝ) → ι × A → ℝ) : ℕ → ι × A → ℝ
  | 0 => 0
  | n+1 => f (approx f n)

theorem enclose (h : Majorizes step Φ) {Z : ι × A → ℝ} (hz : SizeLE Z (1/2))
    (fix : Φ Z = Z) (n : ℕ) :
    SizeLE (approx Φ n) (radius n) ∧ SizeLE (Z - approx Φ n) (1/2 - radius n) := by
  induction n with
  | zero => simpa [approx, radius] using And.intro (SizeLE.zero (ι := ι) (A := A) (le_refl 0)) hz
  | succ n ih =>
    have inc := h.increment ih.1 ih.2
    rw [fix, show step (1/2) = 1/2 by norm_num [step]] at inc
    exact ⟨h.value ih.1, inc⟩

theorem unique (h : Majorizes step Φ) {Z W : ι × A → ℝ}
    (hz : SizeLE Z (1/2)) (fz : Φ Z = Z) (hw : SizeLE W (1/2)) (fw : Φ W = W) : Z = W := by
  funext v
  by_contra ne
  let d := |Z v - W v|
  have pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  have h₁ := (enclose h hz fz n).2.abs_le v
  have h₂ := (enclose h hw fw n).2.abs_le v
  simp only [Pi.sub_apply] at h₁ h₂
  have hd : d ≤ 1 - 2 * radius n := by
    dsimp [d]
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  have hmul := mul_le_mul_of_nonneg_right hd (show (0:ℝ) ≤ n + 1 by positivity)
  linarith [gap_bound n, (div_lt_iff₀ pos).mp hn]

variable [Fintype ι] [DecidableEq ι] [DecidableEq A] {δ : ℝ}

def updateMap (T : SmoothMap 3 δ ι A) (x : ι → A) (Z : ι × A → ℝ) :=
  (indicator x - (1 - (1:ℝ)/4)⁻¹ • (T.eval fun _ => indicator x)) +
    (1 - (1:ℝ)/4)⁻¹ • (T.eval fun _ => Z)

theorem actual_map (T : SmoothMap 3 δ ι A) {x : ι → A} (hx : T.Corrects (1/4) x) :
    Majorizes step (updateMap T x) := by
  have h := (Majorizes.const (T.sizeLE_defect hx (by norm_num))).add
    ((Majorizes.eval T fun _ => .id).smul (show 0 ≤ (1 - (1:ℝ)/4)⁻¹ by norm_num))
  have eq : (fun a : ℝ => (1 - (1:ℝ)/4)⁻¹ * (1/4) +
      (1 - (1:ℝ)/4)⁻¹ * ∏ _k : Fin 3, a) = step := by
    funext a
    simp only [prod_const, card_univ, Fintype.card_fin, step]
    ring
  rw [eq] at h
  exact h

theorem critical [Nonempty ι] (T : SmoothMap 3 δ ι A) {x : ι → A} (hx : T.Corrects (1/4) x) :
    ∃! Z, SizeLE Z (1/2) ∧ updateMap T x Z = Z := by
  have h := actual_map T hx
  obtain ⟨Z,hz,fz⟩ := h.exists_fixed_point (ζ := 1/2) (by norm_num) (by norm_num [step])
  exact ⟨Z, ⟨hz,fz⟩, fun _ w => unique h w.1 w.2 hz fz⟩

#print axioms radius_range
#print axioms gap_bound
#print axioms enclose
#print axioms unique
#print axioms actual_map
#print axioms critical
end ThreeQueryLCC.Correctors.Audit
