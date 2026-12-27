import Twist

/-! Encode the retained coordinates by consecutive integers 0 through 576. -/
namespace Audit195.Twist

def pack (s : Slot) : Fin 577 :=
  ⟨34 * s.val.2.1.val + 2 * s.val.2.2.val + (if s.val.1 then 0 else 1) - 1, by
    have h₁ := s.val.2.1.isLt
    have h₂ := s.val.2.2.isLt
    split <;> omega⟩

def unpack (t : Fin 577) : Slot :=
  ⟨(decide ((t.val + 1) % 2 = 0),
      ⟨(t.val + 1) / 34, by omega⟩,
      ⟨(t.val + 1) / 2 % 17, by omega⟩), by
    intro e
    have ha := (Prod.mk.inj e).1
    have hb := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj e).2).1
    have hc := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj e).2).2
    simp only [decide_eq_true_eq, Fin.val_zero] at ha hb hc
    omega⟩

theorem pack_unpack (t : Fin 577) : pack (unpack t) = t := by
  apply Fin.ext
  simp only [pack,unpack,decide_eq_true_eq]
  split <;> omega

theorem unpack_pack (s : Slot) : unpack (pack s) = s := by
  rcases s with ⟨⟨b,i,l⟩,ne⟩
  have hi := i.isLt
  have hl := l.isLt
  have ok : b = true → i.val ≠ 0 ∨ l.val ≠ 0 := by
    intro hb
    by_cases h : i.val = 0
    · right
      intro e
      exact ne (by rw [hb,show i = 0 from Fin.ext h,show l = 0 from Fin.ext e])
    · exact Or.inl h
  apply Subtype.ext
  cases b
  · apply Prod.ext
    · simp [unpack,pack] <;> omega
    · apply Prod.ext <;> apply Fin.ext <;> simp [unpack,pack] <;> omega
  · have room := ok rfl
    apply Prod.ext
    · simp [unpack,pack] <;> omega
    · apply Prod.ext <;> apply Fin.ext <;> simp [unpack,pack] <;> omega

variable {X Y F : Type} {n : Nat} [NeZero n]
  {R : (Y → F) → Prop} {C : (X → F) → Prop}

open Audit195.Ring

/-- A parametrization of every restored assignment by 577 independent values.
The two maps are actual inverses, under the explicit chart and sample hypotheses. -/
theorem exact_577 (D : Chart R C) (ax : X → Prop) (ay : Y → Prop)
    (T : Samples (Base D ax ay n) R C I I) (switch : Fin n) :
    let Z := {u : Loose D ax ay n // Restored D ax ay switch u}
    ∃ (f : (Fin 577 → F) → Z) (g : Z → Fin 577 → F),
      (∀ v, g (f v) = v) ∧ (∀ u, f (g u) = u) := by
  intro Z
  refine ⟨fun v => encode D ax ay switch (fun s => v (pack s)),
    fun u i => decode D ax ay switch u (unpack i), ?_, ?_⟩
  · intro v
    funext i
    simp only [decode_encode, pack_unpack]
  · intro u
    simp only [unpack_pack]
    exact encode_decode D ax ay T switch u

#print axioms pack_unpack
#print axioms unpack_pack
#print axioms exact_577
end Audit195.Twist
