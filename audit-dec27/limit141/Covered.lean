import TractableCSP.AffineCase

/-!
CC0 1.0 adaptation of Note 141, AffineCase.lean lines 195–239.
The size parameter d controls the level and the test bound b covers p.
The proof body is verbatim. See assemble.py.
-/

noncomputable section
namespace TractableCSP.BinaryLimit
open Finset Function Classical AffineCase
variable {ℓ d b r p : ℕ} {S : Type} [Alg ℓ S]

theorem covered {V : Type} {A : V → Type} [∀ v, Alg ℓ (A v)] [AddCommGroup S] [Finite V] [∀ v, Finite (A v)]
    (arity : 2 ≤ r) (small : ∀ v, Nat.card (A v) ≤ d) (affine : IsAffine p S) (small_prime : p ≤ b)
    (invertible : ∀ v, Invertibility S (A v)) {I : Multisorted r A} {Z : Family A}
    (family : StableFor b (groupLevel d r) I Z) : I.Solvable := by
  have := Fintype.ofFinite I.Con
  have := Fact.mk affine.prime
  obtain ⟨m, maltsev⟩ := exists_maltsev affine d
  replace maltsev v := maltsev (A v) (small v) (invertible v)
  let P v := translations S (A v)
  have pGroup v : IsPGroup p (P v) := isPGroup_translations affine (invertible v) (maltsev v)
  have order v : Nat.card (P v) ≤ 2 ^ d :=
    (card_le_two_pow affine.prime (pGroup v)).trans (Nat.pow_le_pow_right two_pos (small v))
  -- Satisfy the constraints one at a time.
  suffices ∀ earlier : Finset I.Con, ∃ a, ∀ c ∈ earlier, a ∈ I.rel c from
    (this univ).imp fun _ solves c => solves c (mem_univ c)
  intro earlier
  induction earlier using Finset.cons_induction with
  | empty => exact ⟨family.stable.nonempty.some, by simp⟩
  | cons new earlier _ ih =>
    obtain ⟨a, solves⟩ := ih
    -- The permutation γ(y) takes a to y, and preserves every constraint that both of them satisfy.
    choose γ value using fun v => exists_translation (invertible v) (maltsev v) (a v)
    have depends (U : Finset V) (x y : ∀ v, A v) (agree : Agree U x y) :
        Agree (A := fun v => P v) U (fun v => γ v (x v)) fun v => γ v (y v) := fun v hv => congrArg (γ v) (agree v hv)
    -- Fix a tuple z of the new constraint by a table ν modulo p. Then γ(ν) fixes γ(z), and its mistakes cancel.
    obtain ⟨z, hz⟩ := family.stable.exists_tuple ((I.scope_le new).trans
      (Nat.le_mul_of_pos_right r (pow_pos (Nat.mul_pos (Nat.two_pow_pos d) (by omega)) _)))
    obtain ⟨ν, fixes, supported⟩ := family.stable.extendable _ z hz p affine.prime small_prime
    replace fixes := Set.image_singleton ▸ fixes.map (depends _)
    have cancel : (stabilizers I P earlier).CancelIn (ν.map fun y v => γ v (y v)) (groupLevel d r) := by
      refine fun c U scope size => ((supported U size).map (depends U)).mono ?_
      rintro _ ⟨y, hy, rfl⟩
      refine mem_stabilizers.2 fun x hx => ?_
      have mem : m.realize ![x, a, y] ∈ I.rel c.1 := (I.closed c.1).realize m fun i => by
        fin_cases i
        exacts [hx, solves c.1 c.2, family.satisfies c.1 (family.stable.restrict scope hy)]
      refine I.depends c.1 (fun v _ => ?_) mem
      rw [Term.realize_apply, value]
      exact congrArg m.realize (funext fun i => by fin_cases i <;> rfl)
    -- So γ(z) extends to an element g that preserves the earlier constraints, and g(a) agrees with z on the new one.
    obtain ⟨g, preserves, agree⟩ := PGroups.extends_to_solution pGroup order arity cancel (I.scope_le new)
      (fixes.count_eq_one.trans_ne one_ne_zero)
    refine ⟨fun v => (g v).1 (a v), (forall_mem_cons ..).2
      ⟨?_, fun c hc => mem_stabilizers.1 (preserves ⟨c, hc⟩) a (solves c hc)⟩⟩
    exact I.depends new (fun v hv => by simp only [agree v hv, value, (maltsev v).cancels]) (family.satisfies new hz)

#print axioms covered
end TractableCSP.BinaryLimit
