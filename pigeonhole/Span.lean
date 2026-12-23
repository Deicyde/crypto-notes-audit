import FregeModP.Background.Formulas

/-! Compression of approximate falsity indicators. We use the upstream formula
    type and depth. The approximation may assign arbitrary functions to every
    binary gate, provided identical formulas always get identical functions. -/
noncomputable section
namespace FregeModP.Audit.Span
open Finset Submodule Module
open scoped Pointwise

variable {p d : ℕ} {V Ω : Type}

/-- Constants, negation and MOD are evaluated exactly on the approximations. -/
structure Exact (F : Formula p V → Ω → ZMod p) : Prop where
  const : ∀ b, F (.const b) = if b then 1 else 0
  neg : ∀ A, F (.not A) = 1 - F A
  mod : ∀ r args, F (.mod r args) = 1 - ((args.map F).sum - r • (1 : Ω → ZMod p)) ^ (p-1)

/-- Stop reading once a binary gate is reached. We need only its output. -/
def atoms (F : Formula p V → Ω → ZMod p) : Formula p V → List (Ω → ZMod p)
  | .var v => [F (.var v)]
  | .const _ => []
  | .not A => atoms F A
  | .or A B => [F (.or A B)]
  | .and A B => [F (.and A B)]
  | .mod _ args => (args.map (atoms F)).flatten

def layer (S : Finset (Ω → ZMod p)) (d : ℕ) : Submodule (ZMod p) (Ω → ZMod p) :=
  span (ZMod p) (S : Set (Ω → ZMod p)) ^ ((p-1)^d)

variable [Fact p.Prime] {F : Formula p V → Ω → ZMod p} {S : Finset (Ω → ZMod p)}

theorem dimension (S : Finset (Ω → ZMod p)) (d : ℕ) :
    finrank (ZMod p) (layer S d) ≤ #S ^ ((p-1)^d) := by
  classical
  rw [layer, Submodule.span_pow, ← Finset.coe_pow]
  exact (finrank_span_finset_le_card _).trans Finset.card_pow_le

theorem atom_mem (one : 1 ∈ S) (d : ℕ) {f : Ω → ZMod p} (h : f ∈ S) : f ∈ layer S d := by
  have hp : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  rw [layer, Submodule.span_pow]
  apply subset_span
  exact Set.pow_subset_pow_right (s := (S : Set (Ω → ZMod p))) one
    (show 1 ≤ (p-1)^d from Nat.pow_pos hp) (by simpa using h)

private theorem sum_in (M : Submodule (ZMod p) (Ω → ZMod p)) (L : List (Ω → ZMod p))
    (h : ∀ f ∈ L, f ∈ M) : L.sum ∈ M := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    exact M.add_mem (h x (List.mem_cons_self ..)) (ih fun g gxs => h g (List.mem_cons_of_mem _ gxs))

/-- Dimension growth is governed by MOD, after declaring binary outputs to be atoms. -/
theorem value_mem (exactF : Exact F) (one : 1 ∈ S) (A : Formula p V) (depth : A.depth ≤ d)
    (covered : ∀ g ∈ atoms F A, g ∈ S ∨ g = 0) : F A ∈ layer S d := by
  induction A generalizing d with
  | var v =>
    rcases covered (F (.var v)) (by simp [atoms]) with h|h
    · exact atom_mem one d h
    · rw [h]; exact zero_mem _
  | const b =>
    rw [exactF.const]
    split
    · exact atom_mem one d one
    · exact zero_mem _
  | not A ih =>
    rw [exactF.neg]
    exact sub_mem (atom_mem one d one) (ih (by rwa [Formula.depth] at depth) (by simpa [atoms] using covered))
  | or A B =>
    rcases covered (F (.or A B)) (by simp [atoms]) with h|h
    · exact atom_mem one d h
    · rw [h]; exact zero_mem _
  | and A B =>
    rcases covered (F (.and A B)) (by simp [atoms]) with h|h
    · exact atom_mem one d h
    · rw [h]; exact zero_mem _
  | mod r args ih =>
    obtain ⟨i, rfl⟩ : ∃ i, d = i + 1 := ⟨d-1, by rw [Formula.depth] at depth; omega⟩
    have hsum : (args.map F).sum ∈ layer S i := by
      refine sum_in _ _ (List.forall_mem_map.2 fun B hB => ?_)
      refine ih B hB (Formula.depth_mod_le.1 depth B hB) fun g hg => covered g ?_
      rw [atoms]
      exact List.mem_flatten.2 ⟨atoms F B, List.mem_map_of_mem hB, hg⟩
    have diff := sub_mem hsum ((layer S i).smul_mem r (atom_mem one i one))
    have pow := Submodule.pow_mem_pow _ diff (p-1)
    have next : layer S i ^ (p-1) = layer S (i+1) := by
      unfold layer
      rw [pow_succ (p-1) i, pow_mul]
    rw [next] at pow
    rw [exactF.mod]
    exact sub_mem (atom_mem one _ one) pow

/-- Number of retained lines, conditional on linear independence of their
    approximate falsity indicators. Extra variables may be set to zero. -/
theorem retained [Fintype Ω] {I : Type} [Fintype I] (exactF : Exact F) (one : 1 ∈ S)
    (A : I → Formula p V) (depth : ∀ i, (A i).depth ≤ d)
    (covered : ∀ i, ∀ g ∈ atoms F (A i), g ∈ S ∨ g = 0)
    (ind : LinearIndependent (ZMod p) (fun i => 1 - F (A i))) :
    Fintype.card I ≤ #S ^ ((p-1)^d) := by
  let U := layer S d
  let w : I → U := fun i => ⟨1 - F (A i), sub_mem (atom_mem one d one)
    (value_mem exactF one (A i) (depth i) (covered i))⟩
  have iw : LinearIndependent (ZMod p) w := LinearIndependent.of_comp U.subtype ind
  exact iw.fintype_card_le_finrank.trans (dimension S d)

#print axioms value_mem
#print axioms retained
end FregeModP.Audit.Span
