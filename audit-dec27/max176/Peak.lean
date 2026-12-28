import LovaszSchrijver.Circuits.Wires

/- Variant of the induction in LovaszSchrijver.Circuits.ToNodes.
   Instead of summing the sizes of the gates, bound each transition separately. -/
noncomputable section
namespace LSLowerBound.Audit176
open Filter ProofSystems
variable {V X Y ι : Type} {s m : ℕ}

def peak : ∀ {s}, Circuit ι s → ℕ
  | _, .nil => 0
  | _, .snoc C g => max (peak C) (g.bulk - 1)

theorem gate_pos (g : Gate ι s) : 1 ≤ g.bulk := by
  cases g <;> simp only [Gate.bulk] <;> omega

theorem charge_le (C : Circuit ι s) : s + peak C ≤ C.bulk := by
  induction C with
  | nil => exact Nat.le_refl _
  | snoc C g ih =>
    have := gate_pos g
    simp only [peak, Circuit.bulk]
    omega

variable [Finite X] [Finite Y] {violates : V → X → Y → Prop} {row : X → ι → Bool} {column : Y → ι → Bool}

theorem nodes_of_peak (leaves : ∀ i, ∃ w, ∀ x y, row x i = true → column y i = false → violates w x y)
    (C : Circuit ι s) (budget : 3 * (s + peak C) ≤ m) :
    ∀ᶠ Λ in atTop, ∃ nodes, Derivation (Node.Infers violates m) nodes ∧ nodes.length ≤ 2 * s ∧
      ∀ i, (comparison Λ (fun x => C.eval (row x) i) fun y => C.eval (column y) i) ∈ nodes := by
  induction C with
  | nil => exact .of_forall fun _ => ⟨[], .nil, Nat.zero_le _, fun i => i.elim0⟩
  | snoc C g ih =>
    simp only [peak] at budget
    obtain ⟨g', same, small⟩ := g.exists_few_wires
    obtain ⟨k, wires, covered⟩ :=
      g'.covered (m := m) leaves (by omega) (fun x => C.eval (row x)) (fun y => C.eval (column y))
    simp only [same] at covered
    filter_upwards [ih (by omega), covered] with Λ ⟨nodes, derivation, short, mem⟩ ⟨a, infers, covers⟩
    have earlier := derivation.cons infers fun _ h => by obtain ⟨l, rfl⟩ := List.mem_ofFn.1 h; exact mem _
    refine ⟨_, earlier.cons (.union List.mem_cons_self List.mem_cons_self fun x y h => .inl (covers x y h))
      (List.Subset.refl _), by simp only [List.length_cons]; omega, Fin.lastCases ?_ fun i => ?_⟩
    · simp [Circuit.eval]
    · simp [Circuit.eval, mem i]

theorem separation_cost (leaves : ∀ i, ∃ w, ∀ x y, row x i = true → column y i = false → violates w x y)
    (lower : ∀ {nodes : List (Node X Y)}, Derivation (Node.Infers violates m) nodes →
      nodes.length ≤ m → ∀ g ∈ nodes, ∃ x y, ¬g.Fails x y)
    (C : Circuit ι (s+1)) (i : Fin (s+1))
    (wins : ∀ x y, C.eval (column y) i < C.eval (row x) i) :
    m < 3 * (s + 1 + peak C) ∧ m < 3 * C.bulk := by
  suffices h : m < 3 * (s + 1 + peak C) from ⟨h, h.trans_le (Nat.mul_le_mul_left _ (charge_le C))⟩
  by_contra! small
  obtain ⟨Λ, ⟨nodes, derivation, short, mem⟩, fails⟩ :=
    ((nodes_of_peak leaves C small).and
      (eventually_fails_iff (fun x => C.eval (row x) i) fun y => C.eval (column y) i)).exists
  obtain ⟨x, y, hn⟩ := lower derivation (by omega) _ (mem i)
  exact hn ((fails x y).2 (wins x y))

#print axioms gate_pos
#print axioms charge_le
#print axioms nodes_of_peak
#print axioms separation_cost
end LSLowerBound.Audit176
