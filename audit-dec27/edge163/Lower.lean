import Pinned

namespace SatTimeSpace.Edge
open RAM WidthAudit

def bitOr (x : List Bool) := decide (true ∈ x)

def problem : Problem := fun x b => bitOr x = b

theorem later {P : List Instruction} {x : List Bool} {t T : ℕ} {b : Bool}
    (halt : P[(run P x 0 t).pc]? = some (.halt b)) (ht : t ≤ T) :
    run P x 0 T = run P x 0 t := by
  induction T, ht using Nat.le_induction with
  | base => rfl
  | succ i _ ih => simp only [run, ih, halt, Instruction.exec]

/-- One last instruction cannot use a newly read bit to select the halt address. -/
theorem last_pc {P : List Instruction} {x y : List Bool} {n : ℕ}
    (h : run P x 0 n = run P y 0 n) :
    (run P x 0 (n+1)).pc = (run P y 0 (n+1)).pc := by
  simp only [run, ← h]
  cases P[(run P x 0 n).pc]? with
  | none => rfl
  | some i => cases i <;> rfl

theorem indistinguishable (P : List Instruction) (n : ℕ) :
    ∃ x y : List Bool, x.length = n+1 ∧ y.length = n+1 ∧
      problem x false ∧ problem y true ∧
      (run P x 0 (n+1)).pc = (run P y 0 (n+1)).pc := by
  let x := List.ofFn (fun _ : Fin (n+1) => false)
  obtain ⟨j, hj, miss⟩ := unvisited P id x (Nat.lt_succ_self n)
  let y := List.ofFn (fun i : Fin (n+1) => decide (i.val = j))
  have hx : x.length = n+1 := List.length_ofFn
  have hy : y.length = n+1 := List.length_ofFn
  refine ⟨x, y, hx, hy, ?_, ?_, last_pc ?_⟩
  · simp [problem, bitOr, x]
  · have inside : true ∈ y := List.mem_ofFn.mpr ⟨⟨j,hj⟩, by simp⟩
    simp [problem, bitOr, inside]
  · refine same_run miss (hx.trans hy.symm) ?_ n le_rfl
    intro p hp
    change p ≠ j at hp
    unfold x y
    rw [List.getElem?_ofFn, List.getElem?_ofFn]
    by_cases h : p < n+1
    · simp only [dite_eq_left h, decide_eq_false hp]
    · rw [dite_eq_right h, dite_eq_right h]

theorem no_linear_exact (E : ℝ) : ¬ RAM.SolvesIn problem 1 E := by
  rintro ⟨P, n, sol⟩
  change List Instruction at P
  obtain ⟨x, y, hx, hy, ax, ay, same⟩ := indistinguishable P n
  have final : ∀ (z : List Bool) (b : Bool), z.length = n+1 → problem z b →
      P[(run P z 0 (n+1)).pc]? = some (.halt b) := by
    intro z b len asked
    obtain ⟨t, s, ht, _, halt, _⟩ := sol z b asked (by omega)
    change (t : ℝ) ≤ (z.length : ℝ) ^ (1 : ℝ) at ht
    rw [len, Real.rpow_one] at ht
    have h : t ≤ n+1 := by exact_mod_cast ht
    rwa [later halt h]
  have one := final x false hx ax
  rw [same, final y true hy ay] at one
  cases one

#print axioms later
#print axioms last_pc
#print axioms indistinguishable
#print axioms no_linear_exact
end SatTimeSpace.Edge
