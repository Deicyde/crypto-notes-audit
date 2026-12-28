import Weights
import Forrelation.Oracle.Tables

noncomputable section
namespace Witness148
open Complexity Forrelation Weights148

def safe (O : Lang) := ∀ k, Promised (table O k)
def label (O : Lang) (k : ℕ) := table O k ∈ (forrelation k).yes

/-- The language used in the proof in §6.5. -/
def unary (O : Lang) : Lang :=
  {x | ∃ k, x = List.replicate k true ∧ label O k}

theorem unary_iff (O : Lang) (x : List Bool) : x ∈ unary O ↔
    x = List.replicate x.length true ∧ x ∈ forrelatedLengths O := by
  constructor
  · rintro ⟨k,rfl,h⟩
    change _ ∧ label O _
    simpa using h
  · rintro ⟨e,h⟩
    exact ⟨x.length,e,h⟩

theorem lengths_iff (O : Lang) (x : List Bool) :
    x ∈ forrelatedLengths O ↔ List.replicate x.length true ∈ unary O := by
  rw [unary_iff]
  change label O x.length ↔ _ ∧ label O _
  simp

theorem forced {O : Lang} (h : safe O) {k : ℕ} (small : k < 2) : label O k := by
  apply (h k).resolve_right
  intro no
  exact Nat.not_le.mpr small ((attainableNo k).mp ⟨_, no⟩)

theorem strict {O : Lang} (h : safe O) :
    unary O ⊂ forrelatedLengths O := by
  constructor
  · exact fun x hx => ((unary_iff _ _).mp hx).2
  · intro back
    have yesZero : [false] ∈ forrelatedLengths O := forced h (k := 1) (by decide)
    have := ((unary_iff _ _).mp (back yesZero)).1
    simp at this

/-- Every choice of bits from length two onward is realized by a single
    oracle with no promise failures. -/
theorem exactly (b : ℕ → Prop) :
    (∃ O, safe O ∧ ∀ k, label O k ↔ b k) ↔ (b 0 ∧ b 1) := by
  constructor
  · rintro ⟨O,h,e⟩
    exact ⟨(e 0).mp (forced h (by decide)),(e 1).mp (forced h (by decide))⟩
  · rintro ⟨b0,b1⟩
    classical
    have choose (k : ℕ) : ∃ z, Promised z ∧ (z ∈ (forrelation k).yes ↔ b k) := by
      by_cases hb : b k
      · obtain ⟨z,hz⟩ := yes k
        exact ⟨z,.inl hz,iff_of_true hz hb⟩
      · have large : 2 ≤ k := by
          by_contra! small
          interval_cases k <;> contradiction
        obtain ⟨z,hz⟩ := (attainableNo k).mpr large
        exact ⟨z,.inr hz,iff_of_false (fun hy => (forrelation k).disjoint z hy hz) hb⟩
    choose T hT using choose
    refine ⟨oracleOf T, fun k => ?_, fun k => ?_⟩
    · rw [table_oracleOf]
      exact (hT k).1
    · rw [label,table_oracleOf]
      exact (hT k).2

/-- No advice about the oracle or the input beyond the one selected
    bit of b per length is needed to decide either language. -/
theorem advice (O : Lang) :
    ∃ b : ℕ → Bool, ∀ x : List Bool,
      (x ∈ forrelatedLengths O ↔ b x.length = true) ∧
      (x ∈ unary O ↔ x = List.replicate x.length true ∧ b x.length = true) := by
  classical
  refine ⟨fun k => decide (label O k),fun x => ?_⟩
  rw [unary_iff,decide_eq_true_iff]
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms unary_iff
#print axioms lengths_iff
#print axioms forced
#print axioms strict
#print axioms exactly
#print axioms advice
end Witness148
