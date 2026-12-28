noncomputable section
namespace SizeDepth.LegalCalls
open Complexity Shared

/-- Only the five observable requirements on a single machine. This
    definition does not mention a total record or any layout schedule. -/
structure Generator (M : TuringMachine) (c : ℕ) : Prop where
  start : ∀ w n k, Legal w n k → ∃ y, Call M c w 0 (Binary.mk n,Binary.mk k) y
  read : ∀ w, 0 < w → ∀ s : Word w, ∃ y, Call M c w 1 s y
  next : ∀ w, 0 < w → ∀ s d : Word w, ∃ y, Call M c w 2 (s,d) y
  write : ∀ w, 0 < w → ∀ s : Word w, ∃ y, Call M c w 3 s y
  data : ∀ w, 0 < w → ∀ s : Word w, ∃ y, Call M c w 4 s y

variable {M : TuringMachine} {c : ℕ}

theorem generator_iff : Generator M c ↔ ∃ R, Implements M c R := by
  constructor
  · intro g
    let z (w : ℕ) : Word w := ⟨⟨0,Nat.two_pow_pos w⟩⟩
    let P : RAM :=
      { start := fun w n k => if h : Legal w n k then (g.start w n k h).choose else z w
        readAddress := fun {w} s => if h : 0 < w then (g.read w h s).choose else z w
        next := fun {w} s d => if h : 0 < w then (g.next w h s d).choose else z w
        writeAddress := fun {w} s => if h : 0 < w then (g.write w h s).choose else z w
        writeData := fun {w} s => if h : 0 < w then (g.data w h s).choose else z w }
    refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
    · intro w n k h
      simp only [P, dif_pos h]
      exact (g.start w n k h).choose_spec
    · intro w h s
      simp only [P, dif_pos h]
      exact (g.read w h s).choose_spec
    · intro w h s d
      simp only [P, dif_pos h]
      exact (g.next w h s d).choose_spec
    · intro w h s
      simp only [P, dif_pos h]
      exact (g.write w h s).choose_spec
    · intro w h s
      simp only [P, dif_pos h]
      exact (g.data w h s).choose_spec
  · rintro ⟨R,h⟩
    exact ⟨fun w n k ok => ⟨_, h.start w n k ok⟩,fun w hw s => ⟨_,h.read w hw s⟩,
      fun w hw s d => ⟨_,h.next w hw s d⟩,fun w hw s => ⟨_,h.write w hw s⟩,
      fun w hw s => ⟨_,h.data w hw s⟩⟩

/-- A fixed total uniform representative exists before the choice of
    clock, layout, language, completion, or a later space certificate. -/
theorem Generator.representative (g : Generator M c) :
    ∃ U : RAM, U.IsUniform ∧ ∀ (S : RAM) (e : ℕ), Implements M e S →
      ∀ (w k : ℕ) (x : List Bool), Legal w x.length k →
      ∀ t, U.run w k x t = S.run w k x t := by
  obtain ⟨_,h⟩ := generator_iff.mp g
  exact one_processor h

end SizeDepth.LegalCalls
end
