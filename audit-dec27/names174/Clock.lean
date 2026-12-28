import Sparse
import Timing

namespace Names174
open ProofSystems Complexity

theorem writing (M : TuringMachine) (input : List Bool) (t : Nat) :
    (M.run input t).output.length ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [TuringMachine.run,TuringMachine.step]
    split
    · exact Nat.le.step ih
    · exact List.length_append ▸ Nat.add_le_add ih Option.length_toList_le

theorem beats (c : Nat) :
    ∃ d : Nat, (8*d^100 + 15 + 1)^c < 2^d := by
  let u := c+c+12
  let d := 2^u
  have less : c < 2^c := Nat.lt_two_pow_self
  have large : 1 ≤ d^100 := Nat.one_le_pow _ _ (Nat.pow_pos (by decide))
  have small : 8*d^100+15+1 ≤ 2^(5+u*100) := by
    rw [Nat.pow_add 2 5,Nat.pow_mul]
    change 8*d^100+15+1 ≤ 32*d^100
    omega
  have e : (5+u*100)*c < d := by
    have pos : 0 < 2^c := Nat.pow_pos (by decide)
    calc
      (5+u*100)*c ≤ (1405*2^c)*2^c := Nat.mul_le_mul (by unfold u; omega) (Nat.le_of_lt less)
      _ < (4096*2^c)*2^c :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by decide) pos) pos
      _ = d := by
        change (2^12*2^c)*2^c = 2^(c+c+12)
        rw [← Nat.pow_add,← Nat.pow_add,show 12+c+c = c+c+12 by omega]
  refine ⟨d,Nat.lt_of_le_of_lt (Nat.pow_le_pow_left small c) ?_⟩
  rw [← Nat.pow_mul]
  exact Nat.pow_lt_pow_right (by decide) e

theorem no_sparse_map {easy hard : Nat → Nat → Prop} (gap : Consequence hard) :
    ¬∃ reduce : CNF Nat → CNF Nat, PolyTime reduce ∧
      ∀ F, F.WidthAtMost 3 → Contract F (reduce F) easy hard ∧ Sparse (reduce F) := by
  rintro ⟨reduce,⟨M,c,fast⟩,spec⟩
  obtain ⟨d,strict⟩ := beats c
  let F := probe 0 (d^100)
  obtain ⟨input,output⟩ := cost_forced (reduce := reduce) (easy := easy) gap
    (fun F hF => (spec F hF).1) (fun F hF => (spec F hF).2) d
  have le : codeLength (reduce F) ≤ (codeLength F + 1)^c := by
    have run := writing M (encode F) ((codeLength F+1)^c)
    rw [(fast F).2] at run
    exact run
  change codeLength F = _ at input
  rw [input] at le
  exact (Nat.not_le_of_gt strict) (Nat.le_trans output le)

/-- Even dropping the short-proof size bound and rounding the exponent
down to an integer gives an impossible output restriction. -/
theorem no_sparse_even_rounded :
    ¬∃ reduce : CNF Nat → CNF Nat, PolyTime reduce ∧
      ∀ F, F.WidthAtMost 3 →
        Contract F (reduce F) (fun _ _ => True)
          (fun n s => ∀ d : Nat, d^100 ≤ n → 2^d ≤ s) ∧ Sparse (reduce F) :=
  no_sparse_map (fun d _ _ le h => h d le)

end Names174
#print axioms Names174.writing
#print axioms Names174.beats
#print axioms Names174.no_sparse_map
#print axioms Names174.no_sparse_even_rounded
