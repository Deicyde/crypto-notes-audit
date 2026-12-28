import Purity

namespace Audit220

/-- The order of labels is a,b,c,d. -/
def r4 : Bool → Bool → Bool → Bool → Int
  | false, false, false, false => 0
  | true, false, false, false | false, true, false, false
  | false, false, true, false | false, false, false, true => 2
  | true, true, _, _ | true, false, true, true | false, true, true, true => 4
  | _, _, _, _ => 3

def rank (x : Mask (Fin 4)) : Int := r4 (x 0) (x 1) (x 2) (x 3)

theorem mono (x y : Mask (Fin 4)) (l : ∀ i, x i = true → y i = true) :
    rank x ≤ rank y := by
  have t : ∀ a b c d e f g h : Bool,
      (a = true → e = true) → (b = true → f = true) →
      (c = true → g = true) → (d = true → h = true) → r4 a b c d ≤ r4 e f g h := by
    decide +kernel
  exact t _ _ _ _ _ _ _ _ (l 0) (l 1) (l 2) (l 3)

theorem sub4 : Submod rank := by
  have t : ∀ a b c d e f g h : Bool,
      r4 (a||e) (b||f) (c||g) (d||h) + r4 (a&&e) (b&&f) (c&&g) (d&&h)
      ≤ r4 a b c d + r4 e f g h := by
    decide +kernel
  intro x y
  exact t (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)

variable {A : Type} (label : A → Fin 4)

noncomputable def seen (x : Mask A) : Mask (Fin 4) := by
  classical
  exact fun v => decide (∃ i, label i = v ∧ x i = true)

theorem seen_spec (x : Mask A) (v : Fin 4) :
    seen label x v = true ↔ ∃ i, label i = v ∧ x i = true := by
  classical
  simp [seen]

theorem seen_bot : seen label bot = bot := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp [seen_spec,bot]

theorem seen_join (x y : Mask A) :
    seen label (join x y) = join (seen label x) (seen label y) := by
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [seen_spec]
  simp only [join,Bool.or_eq_true,seen_spec]
  constructor
  · rintro ⟨i,hi,hx|hy⟩
    · exact .inl ⟨i,hi,hx⟩
    · exact .inr ⟨i,hi,hy⟩
  · rintro (⟨i,hi,hx⟩|⟨i,hi,hy⟩)
    · exact ⟨i,hi,.inl hx⟩
    · exact ⟨i,hi,.inr hy⟩

theorem seen_meet (x y : Mask A) (v : Fin 4) (h : seen label (meet x y) v = true) :
    meet (seen label x) (seen label y) v = true := by
  obtain ⟨i,hi,hxy⟩ := (seen_spec _ _ _).mp h
  simp only [meet,Bool.and_eq_true,seen_spec] at hxy ⊢
  exact ⟨⟨i,hi,hxy.1⟩,⟨i,hi,hxy.2⟩⟩

noncomputable def base (x : Mask A) : Int := rank (seen label x)

theorem base_sub : Submod (base label) := by
  intro x y
  have u := mono _ _ (seen_meet label x y)
  have v := sub4 (seen label x) (seen label y)
  unfold base
  rw [seen_join]
  omega

theorem witness : Basic (symm (base label)) ∧ Pure (symm (base label)) := by
  apply symmetric_table _ _ (base_sub label)
  unfold base
  rw [seen_bot]
  rfl

theorem preserved (x : Mask A) (h : seen label (bar x) = top) :
    symm (base label) x = base label x := by
  have t : seen label top = top := by
    funext v
    have j : seen label (bar x) v = true := by rw [h]; rfl
    obtain ⟨i,hi,_⟩ := (seen_spec label _ _).mp j
    exact (seen_spec label _ _).mpr ⟨i,hi,rfl⟩
  unfold symm base
  rw [h,t]
  omega

#print axioms mono
#print axioms sub4
#print axioms seen_spec
#print axioms seen_bot
#print axioms seen_join
#print axioms seen_meet
#print axioms base_sub
#print axioms witness
#print axioms preserved

end Audit220
