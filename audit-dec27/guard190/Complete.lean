import Mathlib.Computability.RE

/-! A uniform index transformation even if infinitely many extra
backward hits are possible. No computability of the set of misses. -/
namespace Guard190
open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable

/-- Semidecision with natural-number output. -/
theorem wait_for {p : ℕ → Prop} (hp : REPred p) :
    ∃ u : ℕ →. ℕ, Partrec u ∧ ∀ n, (u n).Dom ↔ p n := by
  unfold REPred at hp
  refine ⟨_, hp.map (Computable.const (0 : ℕ)).to₂, ?_⟩
  intro n
  simp [Part.dom_iff_mem, Part.mem_map_iff, Part.mem_assert_iff]

/-- The fixed point supplies a whole family of specialized programs.
On input n its own index is tested for membership in B. -/
theorem guarded_indices {P B : ℕ → Prop} (hp : REPred P) (hb : REPred B) :
    ∃ c : Code, ∀ n, (eval (curry c n) 0).Dom ↔ P n ∨ B (encode (curry c n)) := by
  obtain ⟨a, ha, da⟩ := wait_for hp
  obtain ⟨b, hB, db⟩ := wait_for hb
  let key : Code × ℕ → ℕ := fun p => p.2.unpair.1
  have ck : Computable key := Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have code : Computable (fun p : Code × ℕ => encode (curry p.1 (key p))) :=
    Computable.encode.comp (primrec₂_curry.to_comp.comp Computable.fst ck)
  obtain ⟨u, hu, both⟩ := Partrec.merge' (ha.comp ck) (hB.comp code)
  obtain ⟨c, fixed⟩ := fixed_point₂ (f := fun c n => u (c,n)) hu
  refine ⟨c, fun n => ?_⟩
  rw [eval_curry, fixed]
  simpa only [key, Nat.unpair_pair, da, db] using (both (c, Nat.pair n 0)).2

/-- Let F contain exactly the indices halting on zero. If C adds to F
a disjoint c.e. set B, every c.e. predicate still many-one reduces to C.
The reduction even avoids B on both positive and negative inputs. -/
theorem complete {P F B C : ℕ → Prop} (hp : REPred P) (hb : REPred B)
    (halt : ∀ c, F (encode c) ↔ (eval c 0).Dom)
    (combine : ∀ n, C n ↔ F n ∨ B n) (apart : ∀ n, F n → ¬ B n) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, ¬ B (f n) ∧ (P n ↔ C (f n)) := by
  obtain ⟨c, fixed⟩ := guarded_indices hp hb
  refine ⟨fun n => encode (curry c n), Computable.encode.comp
    ((primrec₂_curry.comp (_root_.Primrec.const c) _root_.Primrec.id).to_comp), fun n => ?_⟩
  have safe : ¬ B (encode (curry c n)) := fun b =>
    apart _ ((halt _).mpr ((fixed n).mpr (.inr b))) b
  exact ⟨safe, by rw [combine, halt, fixed]; simp [safe]⟩

#print axioms wait_for
#print axioms guarded_indices
#print axioms complete
end Guard190
