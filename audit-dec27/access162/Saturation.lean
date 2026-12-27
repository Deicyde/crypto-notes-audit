import Reader

/-!
Can a textbook program implement the introductory one-step length test?
These programs use the deterministic decision interface with empty stream.
-/

namespace Audit162
open Complexity WordRAM RamSpace

def Full (W : Nat → Nat) : Lang := fun x => x.length = 2 ^ W x.length

def LengthOK (W : Nat → Nat) : InputFormat → Prop
  | .bitwise => Good W .bitwise
  | .packed => W 0 ≠ 1 ∨ W 2 ≠ 1

def simple {W : Nat → Nat} (ok : Legal W) (packed : Bool) : AnyOperations.Computer where
  program := [.print 1]
  w := W
  one_le n := (ok n).1
  le_two_pow n := (ok n).2
  packed := packed

private theorem high_eq {W : Nat → Nat} (ok : Legal W) (x : List Bool) :
    x.length / 2 ^ W x.length = if x.length = 2 ^ W x.length then 1 else 0 := by
  have fits := (ok x.length).2
  split
  · rename_i h
    exact Nat.div_eq_of_lt_le (by rw [Nat.one_mul]; omega)
      (by rw [Nat.succ_mul, Nat.one_mul]; have := Nat.two_pow_pos (W x.length); omega)
  · exact Nat.div_eq_of_lt (by omega)

theorem one_step {W : Nat → Nat} (ok : Legal W) (packed : Bool) :
    (simple ok packed).Decides (Full W) (fun _ => 1) := by
  classical
  intro x
  refine ⟨Nat.le_refl _, ?_⟩
  change [BitVec.ofNat (W x.length) (x.length / 2 ^ W x.length)] =
    [if x ∈ Full W then 1 else 0]
  rw [high_eq ok x]
  by_cases h : x.length = 2 ^ W x.length
  · rw [ite_eq_left h, ite_eq_left (show x ∈ Full W from h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (show x ∉ Full W from h)]; rfl

private theorem verdict {W : Nat → Nat} (ok : Legal W) (x : List Bool) [Decidable (x ∈ Full W)] :
    (BitVec.ofNat (W x.length) (x.length / 2 ^ W x.length)).toNat =
      (decide (x ∈ Full W)).toNat := by
  rw [high_eq ok x]
  by_cases h : x.length = 2 ^ W x.length
  · rw [ite_eq_left h, decide_eq_true (show x ∈ Full W from h)]
    exact BitVec.toNat_one (ok _).1
  · rw [ite_eq_right h, decide_eq_false (show x ∉ Full W from h)]
    rfl

def bitsTest (m : Nat) : Program :=
  [.length 0, .const 1 (2 ^ m), .const 2 (2 ^ (m-1)), .op .less 3 1 2,
   .const 4 1, .op .less 5 0 4, .op .less 6 3 5, .print 6]

def packsTest (d : Nat) : Program :=
  [.input 0 8, .length 1, .const 4 1, .op .xor 2 1 4, .const 9 d,
   .op .less 10 8 9, .op .less 3 2 10, .op .less 5 0 4, .op .less 6 3 5, .print 6]

def marker (W : Nat → Nat) : Nat := if W 0 = 1 then 1 else 2

theorem decide_bits {W : Nat → Nat} (ok : Legal W) (safe : LengthOK W .bitwise) :
    ProgramDecides (bitsTest (W 0)) .bitwise W (Full W) (fun _ => 8) := by
  classical
  refine ⟨ok, fun x => ?_⟩
  have run (m w : Nat) (z : List Nat) :
      (bitsTest m).Outputs w z []
        [(ltBit (ltBit (BitVec.ofNat w (2^m)) (.ofNat w (2^(m-1))))
          (ltBit (.ofNat w z.length) 1)).toNat] 8 := by
    simp [Program.Outputs, bitsTest, Program.run, Instr.exec, Config.assign, Op.eval, ltBit]
  have r := run (W 0) (W x.length) (x.map Bool.toNat)
  rw [List.length_map, bits_high ok safe, verdict ok] at r
  exact r

private theorem marker_high {W : Nat → Nat} (ok : Legal W) (safe : LengthOK W .packed)
    (x : List Bool) :
    let w := W x.length
    ltBit (ltBit ((BitVec.ofNat w (InputFormat.words w x .packed).length) ^^^ 1)
      (ltBit 0 (.ofNat w (marker W)))) (ltBit (.ofNat w x.length) 1) =
      BitVec.ofNat w (x.length / 2^w) := by
  dsimp only
  have pos := (ok x.length).1
  have fits := (ok x.length).2
  by_cases first : W 0 = 1
  · have safe2 : W 2 ≠ 1 := Or.resolve_left safe (fun ne => ne first)
    have e : ltBit (0 : BitVec (W x.length)) (.ofNat _ (marker W)) = 1 := by
      rw [marker, ite_eq_left first]
      exact ite_eq_left ((BitVec.lt_one_iff pos).mpr rfl)
    rw [e]
    exact packs_high ok safe2 x
  · rw [marker, ite_eq_right first]
    by_cases narrow : W x.length = 1
    · have h : x.length ≠ 0 := fun e => first ((congrArg W e).symm.trans narrow)
      rw [narrow] at fits ⊢
      have tiny : x.length = 1 ∨ x.length = 2 := by omega
      have e : ltBit (0 : BitVec 1) (.ofNat 1 2) = 0 := rfl
      rw [e]
      have drop (v : BitVec 1) : ltBit v 0 = 0 :=
        ite_eq_right (fun bad => Nat.not_lt_zero _ (BitVec.lt_def.mp bad))
      rw [drop]
      rcases tiny with t|t <;> rw [t] <;> rfl
    · have wide : 2 ≤ W x.length := by omega
      have two : 2 < 2 ^ W x.length :=
        Nat.pow_lt_pow_right (a := 2) (m := 1) (by decide) wide
      have e : ltBit (0 : BitVec (W x.length)) (.ofNat _ 2) = 1 := by
        apply ite_eq_left
        rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt two]
        exact (by decide : 0 < 2)
      rw [e]
      exact packs_high_at x pos fits (fun _ => wide)

theorem decide_packs {W : Nat → Nat} (ok : Legal W) (safe : LengthOK W .packed) :
    ProgramDecides (packsTest (marker W)) .packed W (Full W) (fun _ => 10) := by
  classical
  refine ⟨ok, fun x => ?_⟩
  have run (d w n : Nat) (z : List Nat) :
      (packsTest d).Outputs w (n :: z) []
        [(ltBit (ltBit ((BitVec.ofNat w (n :: z).length) ^^^ 1) (ltBit 0 (.ofNat w d)))
          (ltBit (.ofNat w n) 1)).toNat] 10 := by
    simp [Program.Outputs, packsTest, Program.run, Instr.exec, Config.assign, Op.eval, ltBit]
  have r := run (marker W) (W x.length) x.length (payload (W x.length) x)
  have e : x.length :: payload (W x.length) x =
    InputFormat.words (W x.length) x .packed := rfl
  rw [e, marker_high ok safe x, verdict ok] at r
  exact r

#print axioms one_step
#print axioms decide_bits
#print axioms decide_packs

private theorem empty_output {W : Nat → Nat} {f : InputFormat} {p : Program} {t : Nat → Nat}
    (h : ProgramDecides p f W (Full W) t) :
    p.Outputs (W 0) (f.words (W 0) []) [] [0] (t 0) := by
  classical
  have at0 := h.2 []
  have out : ([] : List Bool) ∉ Full W := Nat.ne_of_lt (Nat.two_pow_pos _)
  simpa only [decide_eq_false out, Bool.toNat_false, List.length_nil] using at0

private theorem full_output {W : Nat → Nat} {f : InputFormat} {p : Program} {t : Nat → Nat}
    (h : ProgramDecides p f W (Full W) t) {m : Nat} (eq : W (2^m) = m) :
    p.Outputs m (f.words m (List.replicate (2^m) false)) [] [1] (t (2^m)) := by
  classical
  have atM := h.2 (List.replicate (2^m) false)
  have out : List.replicate (2^m) false ∈ Full W := by
    change (List.replicate (2^m) false).length = 2 ^ W (List.replicate (2^m) false).length
    rw [List.length_replicate, eq]
  simpa only [decide_eq_true out, Bool.toNat_true, List.length_replicate, eq] using atM

theorem necessary {W : Nat → Nat} {f : InputFormat} {p : Program} {t : Nat → Nat}
    (h : ProgramDecides p f W (Full W) t) : LengthOK W f := by
  have x := empty_output h
  cases f with
  | bitwise =>
    intro bad
    have y := full_output h (m := W 0) bad
    apply WidthSeparation.cannot_split _ x y
    simpa only [InputFormat.words, List.map_replicate, Bool.toNat_false, List.map_nil] using
      RamReview.bitwise_collision (W 0) p []
  | packed =>
    by_cases he : W 0 = 1
    · right
      intro hf
      rw [he] at x
      have y := full_output h (m := 1) hf
      apply WidthSeparation.cannot_split _ x y
      exact RamReview.same_run (w := 1) (x := [0]) (y := [2,0,0]) ⟨rfl, by decide⟩ p []
    · exact Or.inl he

theorem decide_iff {W : Nat → Nat} (ok : Legal W) (f : InputFormat) :
    (∃ p t, ProgramDecides p f W (Full W) t) ↔ LengthOK W f := by
  refine ⟨fun ⟨_, _, h⟩ => necessary h, fun good => ?_⟩
  cases f with
  | bitwise => exact ⟨_, _, decide_bits ok good⟩
  | packed => exact ⟨_, _, decide_packs ok good⟩

/-- The exceptional difference requires a drop in width between lengths 0 and 2. -/
theorem nondecreasing_at_two {W : Nat → Nat} (ok : Legal W) (h : W 0 ≤ W 2)
    (f : InputFormat) :
    (∃ p t, ProgramDecides p f W (Full W) t) ↔ (∃ p t, Reads p W f t) := by
  rw [decide_iff ok, exact_criterion ok]
  cases f with
  | bitwise => rfl
  | packed =>
    change (W 0 ≠ 1 ∨ W 2 ≠ 1) ↔ W 2 ≠ 1
    have := (ok 0).1
    omega

/-- At this schedule the packed format can implement the one-step language
test, but no program can read the full initial state one cell at a time. -/
def exampleWidth (n : Nat) := if n = 2 then 1 else n.log2+2

theorem strict_difference :
    ProgramDecides (packsTest 2) .packed exampleWidth (Full exampleWidth) (fun _ => 10) ∧
    ¬ ∃ p t, Reads p exampleWidth .packed t := by
  have ok : Legal exampleWidth := by
    intro n
    unfold exampleWidth
    split
    · constructor <;> omega
    · exact ⟨by omega, Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n := n))) (Nat.pow_le_pow_right (by decide) (by omega))⟩
  refine ⟨decide_packs ok (Or.inl (by decide : exampleWidth 0 ≠ 1)), ?_⟩
  intro h
  exact (exact_criterion ok .packed).mp h rfl

#print axioms necessary
#print axioms decide_iff
#print axioms nondecreasing_at_two
#print axioms strict_difference
end Audit162
