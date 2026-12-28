import Slice

noncomputable section
namespace Compare148
open Complexity Forrelation Shared
open Classical
variable {p h s : ℕ} {I J V : Type} [Fintype I] [Fintype J]

/-- A single AND of signed output literals. -/
theorem row (F : (V → Bool) → J → Bool)
    (small : ∀ j, InSizeDepth (.andOrMod p) (fun z => F z j) s h)
    (b : J → Bool) :
    InSizeDepth (.andOrMod p) (fun z => decide (∀ j, F z j = b j))
      (Fintype.card J * s + 1) (h + 1) :=
  (((inSizeDepth_forall b false).mono_gates (fun _ => GateSet.andOr.andOrMod (m := p))).comp
    (.pi small)).congr (by simp)

/-- There is one row index for the entire vector. The target may depend
on this index, for example when the row includes a permitted error mask. -/
theorem membership (F : I → (V → Bool) → J → Bool)
    (small : ∀ i j, InSizeDepth (.andOrMod p) (fun z => F i z j) s h)
    (t : I → J → Bool) :
    InSizeDepth (.andOrMod p) (fun z => decide (∃ i, ∀ j, F i z j = t i j))
      (Fintype.card I * (Fintype.card J * s + 1) + 1) (h + 2) := by
  have hd := InSizeDepth.any
    (F := fun z i => decide (∀ j, F i z j = t i j))
    (fun i => row (F i) (small i) (t i))
    (fun _ => GateSet.andOr.andOrMod)
  exact hd.congr (by simp)

/-- Keep a whole table unfixed. Earlier and later predictions can all
depend on this same table. -/
theorem free_table (E : I → J → Lang → Prop)
    (small : ∀ i j, HasOracleCircuit p (E i j) s h)
    (T : ∀ k, Input k) (k : ℕ) (t : I → J → Bool) :
    InSizeDepth (.andOrMod p)
      (fun z : Input k => decide (∃ i, ∀ j,
        decide (E i j (oracleOf (Function.update T k z))) = t i j))
      (Fintype.card I * (Fintype.card J * 2^s + 1) + 1) (h + 2) :=
  membership (fun i z j => decide (E i j (oracleOf (Function.update T k z))))
    (fun i j => (small i j).inSizeDepth T k) t

#print axioms Forrelation.HasOracleCircuit.inSizeDepth
#print axioms row
#print axioms membership
#print axioms free_table
end Compare148
end
