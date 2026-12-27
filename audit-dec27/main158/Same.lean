import Size
import Predict

namespace RangeAvoidance.Stack
open Complexity

theorem member_le {v : Nat} {xs : List Nat} (h : v ∈ xs) : v ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem transfer {m s : Nat} {A B : Oracle} {g : Table m}
    (same : ∀ w, w.length ≤ s → A w = B w) (ha : InOracleSize A g s) : InOracleSize B g s := by
  obtain ⟨C,eval,over,price⟩ := ha
  refine ⟨C,eval,?_,price⟩
  intro j
  by_cases h : (C.gate j).arity ≤ 2
  · exact .inl h
  right
  have bounded : (if (C.gate j).arity ≤ 2 then 1 else (C.gate j).arity) ≤ s :=
    Nat.le_trans (member_le (List.mem_ofFn.mpr ⟨j,rfl⟩)) price
  simp [h] at bounded
  intro x
  exact ((over j).resolve_left h x).trans (same _ (by simpa using bounded))

theorem invariant {m s : Nat} {A B : Oracle}
    (same : ∀ w, w.length ≤ s → A w = B w) (g : Table m) :
    InOracleSize A g s ↔ InOracleSize B g s :=
  ⟨transfer same,transfer fun w hw => (same w hw).symm⟩

theorem same_class {m s : Nat} {H : Oracle → Table m} (h : Outside H s) (A : Oracle)
    (hm : m ≤ s) (hs : 0 < s) (menu : Bits (s-m) → Table m) :
    ∃ B : Oracle, (∀ g : Table m, InOracleSize A g s ↔ InOracleSize B g s) ∧
      ∀ i, H B ≠ menu i := by
  obtain ⟨B,same,diff⟩ := above_budget h A hm hs menu
  exact ⟨B,invariant (fun w hw => (same w hw).symm),diff⟩

/-- A predictor may inspect the complete collection of small functions, even noncomputably. -/
theorem class_prediction {N : Nat} (large : 4 ≤ N) (H : (m : Nat) → Oracle → Table m)
    (miss : ∀ m, N ≤ m → Outside (H m) (budget m))
    (P : (m : Nat) → (Table m → Prop) → Bits (budget m-m) → Table m) :
    ∃ B : Oracle, ∀ m, N ≤ m → ∀ i, H m B ≠ P m (fun g => InOracleSize B g (budget m)) i := by
  apply all_lengths large H miss (fun m A => P m (fun g => InOracleSize A g (budget m)))
  intro m hm A B same
  have := enough (m := m) (by omega)
  have eq : (fun g : Table m => InOracleSize A g (budget m)) =
      (fun g => InOracleSize B g (budget m)) :=
    funext fun g => propext (invariant (fun w hw => same w (by omega)) g)
  exact congrArg (P m) eq

#print axioms transfer
#print axioms invariant
#print axioms same_class
#print axioms class_prediction
end RangeAvoidance.Stack
