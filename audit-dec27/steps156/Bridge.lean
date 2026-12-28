noncomputable section
namespace MALowerBound.Dynamic
open Complexity

variable {F : Type} [Field F] {M I D : ℕ}

def fixed (s : Step M) : Rule F M :=
  ⟨s.left.apply, s.right.apply, fun _ => s.multiply⟩

theorem sameStep (s : Step M) (f : (Fin M → F) → F) :
    (fixed s).apply f = s.apply f := rfl

theorem sameTrace (s : ℕ → Step M) (p : Fin M → F) (t : Fin I → F) (j : ℕ) :
    testPoint (fun i => fixed (s i)) p t j = MALowerBound.testPoint s p t j := rfl

theorem sameVerdict (s : ℕ → Step M) (p : Fin M → F) (first : (Fin M → F) → F)
    (C : ℕ → (Fin M → F) → F) (t : Fin I → F) :
    PassesTests (fun i => fixed (s i)) p D first C t ↔ MALowerBound.PassesTests s p D first C t := Iff.rfl

theorem oneThird [Fintype F] (s : ℕ → Rule F M) (f C : ℕ → (Fin M → F) → F)
    (p : Fin M → F) (succ : ∀ i < I, f (i + 1) = (s i).apply (f i))
    (degree : ∀ i ≤ I, HasDegreeLE (f i) D) (large : 3 * I * D ≤ Fintype.card F)
    (wrong : C I p ≠ f I p) :
    (unif (Fin I → F)).pr (PassesTests s p D (f 0) C) ≤ 1 / 3 := by
  refine (pr_passesTests_le succ degree wrong).trans ?_
  have bound : (3 * I * D : ℝ) ≤ Fintype.card F := by exact_mod_cast large
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-- Specialize the field encoding at a single length. The circuit need not assume
that one has Hamming weight one. Only zero must be encoded by all false bits. -/
theorem outputGateCount {m r t : ℕ} (e : F ≃ (Fin r → Bool)) (zero : e 0 = fun _ => false)
    (B : GateSet) (f : (Fin M → F) → F) (π : Projection M m) (H : (Fin m → Bool) → Bool)
    (cube : ∀ x, f (π.apply fun i => if x i then 1 else 0) = if H x then 1 else 0)
    (small : MapInSize B (fun x : Fin M × Fin r → Bool => e (f fun i => e.symm fun j => x (i, j))) t) :
    InSize B H t := by
  obtain ⟨j, one⟩ : ∃ j, e 1 j = true := by
    by_contra! none
    exact one_ne_zero (e.injective (funext fun j => by simp [zero, none]))
  let w (b : Fin M × Fin r) := if e 1 b.2 then π b.1 else Sum.inr false
  refine ((small.apply j).subst w).congr fun x => ?_
  have input : (fun i => e.symm fun j => (w (i, j)).elim x id) =
      π.apply (fun i => if x i then 1 else 0) := by
    refine funext fun i => e.symm_apply_eq.2 (funext fun j => ?_)
    simp only [w, Projection.apply]
    cases π i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp [*]
  rw [input, cube]
  cases H x <;> simp [zero, one]

/-- Force arity exactly two, even for a nullary or unary gate. -/
def exactlyTwo : GateSet := fun g => g.arity = 2

theorem padGate (g : Gate) (h : GateSet.binary g) : InSize exactlyTwo g.fn 1 := by
  let promote : Fin g.arity → Fin 2 := fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  let G : Gate := ⟨2, fun x => g.fn (fun i => x (promote i))⟩
  let w : Fin 2 → Fin g.arity ⊕ Bool :=
    fun j => if ok : j.val < g.arity then .inl ⟨j.val, ok⟩ else .inr false
  refine ((InSizeDepth.gate (B := exactlyTwo) (g := G) rfl).size.subst w).congr fun x => ?_
  change g.fn x = g.fn (fun i => (w (promote i)).elim x id)
  exact congrArg g.fn (funext fun i => by simp [w, promote, i.isLt])

theorem exactBudget {ι κ : Type} (f : (ι → Bool) → κ → Bool) (s : ℕ) :
    MapInSize GateSet.binary f s ↔ MapInSize exactlyTwo f s := by
  constructor
  · intro h
    simpa using h.change_gates padGate
  · intro h
    exact h.mono_gates fun _ hg => le_of_eq hg

#print axioms MALowerBound.pr_passesTests_le
#print axioms MALowerBound.passesTests_of_honest
#print axioms Rule.pr_escape_le
#print axioms testPoint_update
#print axioms passesTests_of_honest
#print axioms pr_passesTests_le
#print axioms sameStep
#print axioms sameTrace
#print axioms sameVerdict
#print axioms oneThird
#print axioms outputGateCount
#print axioms padGate
#print axioms exactBudget
end MALowerBound.Dynamic
end
