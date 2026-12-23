/-!
The original paper counts all nonempty labelled subsets of d points and
all idempotent Taylor tables on each such subset, in increasing label order.
-/
noncomputable section
namespace TractableCSP.Audit
variable {ℓ d r : ℕ}

def allTaylor (ℓ d : ℕ) : Set (OperationTable ℓ d) :=
  {E | (∀ a, E.2 (fun _ => a) = a) ∧ IsTaylor E.2}

def paperM (d ℓ : ℕ) : ℕ :=
  {z : OperationTable ℓ d × Finset (Fin d) |
    z.1 ∈ allTaylor ℓ d ∧ z.2.card = z.1.1.val + 1}.ncard

theorem listLength_le_paperM (hd : 2 ≤ d) (hl : 2 ≤ ℓ) : listLength d ℓ ≤ paperM d ℓ := by
  let E : OperationTable ℓ d := ⟨⟨0, by omega⟩, fun _ => 0⟩
  have eligible : E ∈ allTaylor ℓ d := by
    refine ⟨?_, hl, fun _ => ⟨fun _ => true, fun _ => false, rfl, rfl, fun _ _ => rfl⟩⟩
    intro x
    exact Subsingleton.elim (α := Fin 1) _ x
  let G := {F : OperationTable ℓ d | good F}
  have missing : E ∉ G := fun h => (Nat.lt_irrefl 1) h.1
  have sub : insert E G ⊆ allTaylor ℓ d := Set.insert_subset eligible fun _ h => h.2
  let label (F : OperationTable ℓ d) : OperationTable ℓ d × Finset (Fin d) :=
    (F, Finset.univ.map (Fin.castLEEmb (n := F.1.val + 1) F.1.isLt))
  have inj : Function.Injective label := fun _ _ h => congrArg Prod.fst h
  calc
    listLength d ℓ ≤ G.ncard + 1 := Nat.add_le_add_right (Set.ncard_image_le (s := G) (f := profile)) _
    _ = (insert E G).ncard := (Set.ncard_insert_of_notMem missing).symm
    _ ≤ (allTaylor ℓ d).ncard := Set.ncard_le_ncard sub
    _ = (label '' allTaylor ℓ d).ncard := (Set.ncard_image_of_injective _ inj).symm
    _ ≤ paperM d ℓ := by
      unfold paperM
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨F, mem, rfl⟩
      exact ⟨mem, by simp [label]⟩

theorem paper_multisorted {V : Type} [Fintype V] {A : V → Type} [∀ v, Alg ℓ (A v)]
    [∀ v, Finite (A v)] {I : Multisorted r A}
    (hd : 2 ≤ d) (hl : 2 ≤ ℓ) (arity : 2 ≤ r)
    (taylor : ∀ v, TaylorAlg (A v)) (small : ∀ v, Nat.card (A v) ≤ d)
    {Z : Family A} (family : StableFor d (groupLevel d r + paperM d ℓ * voteArity d ℓ) I Z) :
    I.Solvable :=
  multisorted_theorem arity taylor small (family.lower
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (listLength_le_paperM hd hl)) _))

end TractableCSP.Audit
end
#check TractableCSP.Audit.paper_multisorted
#print axioms TractableCSP.Audit.paper_multisorted
