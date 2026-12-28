import Std

/- Finite counts. A row summarizes one witness, in deterministic scan order.
   'exactHits' is a specification of the count, not a precomputed input. -/
namespace Fallback156

structure Row where
  hits : Nat
  exactHits : Nat

def maj (t : Nat) (w : Row) : Bool := decide (3 * t < w.hits)

def shortAccept (t c : Nat) (ws : List Row) (reply : Bool) : Bool :=
  if reply then
    match ws.find? (maj t) with
    | none => false
    | some w => decide (c < 3 * w.exactHits)
  else false

def answer (t c : Nat) (ws : List Row) (bad reply : Bool) : Bool :=
  if bad then
    if shortAccept t c ws reply then true else ws.any (fun w => decide (2 * c ≤ 3 * w.exactHits))
  else reply

/-- Consequence of the upstream shift average on an unflagged sample.
    Expressed after multiplying by the number c of possible coins. -/
def Close (t c : Nat) (w : Row) : Prop :=
  w.hits * c < 6 * t * w.exactHits + t * c ∧
  6 * t * w.exactHits < w.hits * c + t * c

theorem goodThreshold {t c : Nat} {w : Row} (close : Close t c w) :
    (2 * c ≤ 3 * w.exactHits → maj t w = true) ∧
    (3 * w.exactHits ≤ c → maj t w = false) := by
  have A : 6 * t * w.exactHits = 2 * t * (3 * w.exactHits) := by
    rw [show 6 = 2 * 3 from rfl]; ac_rfl
  have B : 3 * t * c = 3 * (t * c) := Nat.mul_assoc ..
  unfold Close at close
  rw [A] at close
  constructor
  · intro h
    have q := Nat.mul_le_mul_left (2 * t) h
    rw [show 2 * t * (2 * c) = 4 * (t * c) by rw [show 4 = 2 * 2 from rfl]; ac_rfl] at q
    have g : 3 * t * c < w.hits * c := by omega
    exact decide_eq_true (Nat.lt_of_mul_lt_mul_right g)
  · intro h
    have q := Nat.mul_le_mul_left (2 * t) h
    rw [Nat.mul_assoc 2 t c] at q
    have g : w.hits * c < 3 * t * c := by omega
    have r := Nat.lt_of_mul_lt_mul_right g
    simp [maj, Nat.le_of_lt r]

theorem shortCertificate {t c : Nat} {ws : List Row} {reply : Bool}
    (h : shortAccept t c ws reply = true) :
    ∃ w ∈ ws, maj t w = true ∧ c < 3 * w.exactHits := by
  unfold shortAccept at h
  split at h
  · split at h
    next => contradiction
    next w e => exact ⟨w, List.mem_of_find?_eq_some e, List.find?_some e, of_decide_eq_true h⟩
  · contradiction

/-- Correctness with truthful oracle replies. The unflagged branch uses the
    consequence of the shift-average lemma, not a probabilistic promise. -/
theorem alwaysCorrect {t c : Nat} {ws : List Row} {bad reply : Bool} {yes : Prop}
    (cp : 0 < c) (complete : yes → ∃ w ∈ ws, 2 * c ≤ 3 * w.exactHits)
    (sound : ¬yes → ∀ w ∈ ws, 3 * w.exactHits ≤ c)
    (certified : bad = false → ∀ w ∈ ws, Close t c w)
    (verdict : reply = true ↔ ∃ w ∈ ws, maj t w = true) :
    answer t c ws bad reply = true ↔ yes := by
  cases bad with
  | false =>
    simp only [answer, Bool.false_eq_true, ↓reduceIte]
    rw [verdict]
    constructor
    · rintro ⟨w, hw, h⟩
      apply Classical.byContradiction
      intro no
      have z := (goodThreshold (certified rfl w hw)).2 (sound no w hw)
      simp [z] at h
    · intro hy
      obtain ⟨w, hw, h⟩ := complete hy
      exact ⟨w, hw, (goodThreshold (certified rfl w hw)).1 h⟩
  | true =>
    simp only [answer, ↓reduceIte]
    split
    next h =>
      obtain ⟨w, hw, _, h⟩ := shortCertificate h
      exact iff_of_true rfl (Classical.byContradiction fun no => Nat.not_lt_of_ge (sound no w hw) h)
    next =>
      simp only [List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨w, hw, h⟩
        apply Classical.byContradiction
        intro no
        have := sound no w hw
        omega
      · exact complete

/-- The *fixed* honest witness can miss. Otherwise failure of the cheap
    certificate exposes a weak witness reaching majority, even after selection. -/
theorem fullOnYes {t c : Nat} {ws : List Row} {reply : Bool} {honest : Row}
    (mem : honest ∈ ws)
    (verdict : reply = true ↔ ∃ w ∈ ws, maj t w = true)
    (full : shortAccept t c ws reply = false) :
    honest.hits ≤ 3 * t ∨ ∃ w ∈ ws, 3 * w.exactHits ≤ c ∧ 3 * t < w.hits := by
  by_cases h : honest.hits ≤ 3 * t
  · exact .inl h
  have chosen : maj t honest = true := decide_eq_true (Nat.lt_of_not_ge h)
  have pos := verdict.mpr ⟨honest, mem, chosen⟩
  unfold shortAccept at full
  simp only [pos, ↓reduceIte] at full
  split at full
  next e => exact False.elim (List.find?_eq_none.mp e honest mem chosen)
  next w e =>
    have bound : ¬c < 3 * w.exactHits := of_decide_eq_false full
    exact .inr ⟨w, List.mem_of_find?_eq_some e, Nat.le_of_not_lt bound,
      of_decide_eq_true (show maj t w = true from List.find?_some e)⟩

/-- s and u are the original and shifted counts times c, a is the
    exact acceptance count times m, d = (ell+2)c. The two deviations
    (54/5 and 66/5) sum to 24, in units of d. -/
theorem splitFlag {s u a d : Nat} (gap : s + 24 * d ≤ u ∨ u + 24 * d ≤ s) :
    (5 * s + 54 * d ≤ 5 * a ∨ 5 * a + 54 * d ≤ 5 * s) ∨
    (5 * u + 66 * d ≤ 5 * a ∨ 5 * a + 66 * d ≤ 5 * u) := by omega

#print axioms goodThreshold
#print axioms shortCertificate
#print axioms alwaysCorrect
#print axioms fullOnYes
#print axioms splitFlag

end Fallback156
