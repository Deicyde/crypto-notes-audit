import Family
import Padding
import Growth

/-! Count the distinct accepted output numbers for one and the same oracle.
The subset implication applies to every model supported by the source. -/
namespace Active173
open DepthHierarchy.Arithmetic DepthHierarchy.Arithmetic.Provable ArithCheck173

abbrev Accepted (η : Family) (α : ℕ → Prop) (a : ℕ) :=
  {x : ℕ // FalseClause η α a x}

theorem accept_subset (d : ℕ) {M : Type} [Numbers M] {α : M → Prop} {a x : M}
    (h : FalseClause (family d) α a x) : FalseClause (etaFamily d) α a x := by
  rcases h with zero | other
  · exact .inl zero
  obtain ⟨c,hc,proof⟩ := other.exists
  exact .inr ((etaFamily d).some (subset d hc) proof)

theorem finite_answers (η : Family) (α : ℕ → Prop) (a : ℕ) : Finite (Accepted η α a) := by
  let pack : Accepted η α a → Fin (clauseBound η a + 1) :=
    fun x => ⟨x.val, Nat.lt_succ_of_le x.property.le_bound⟩
  apply Finite.of_injective pack
  exact fun _ _ e => Subtype.ext (congrArg Fin.val e)

theorem few (η : Family) (α : ℕ → Prop) {a : ℕ} (ha : 0 < a) :
    Nat.card (Accepted η α a) ≤ Nat.card (Triples η a) := by
  have from_clause (x : Accepted η α a) :
      ∃ c : Triples η a, x.val = tuple [c.val 0,c.val 1,c.val 2] := by
    obtain ⟨c,hc,eq,_⟩ := (x.property.resolve_left (fun z => ha.ne' z.1)).exists
    exact ⟨⟨c,hc⟩,eq⟩
  choose f hf using from_clause
  let _ := triples_finite η a
  apply Nat.card_le_card_of_injective f
  intro x y h
  apply Subtype.ext
  rw [hf x,hf y,h]

/-- Every clause selected by endpoint_mem is a unit negative literal,
written three times. They are simultaneously false when every bit is set. -/
theorem endpoint_false (y : ℕ) : ¬ ClauseTrue (fun _ => True) (endpoint y) := by
  let v := pair 0 (tuple [(varChain y).name,0,0,0])
  have bad : ¬ IsTrue (fun _ : ℕ => True) (literal v false) := by
    rw [isTrue_literal]
    simp
  exact fun h => h.elim bad (fun e => e.elim bad bad)

theorem endpoint_answers (η : Family) {a : ℕ} (ha : 0 < a) :
    η.bound a + 1 ≤ Nat.card (Accepted η.lift (fun _ => True) a) := by
  let pack : Fin (η.bound a + 1) → Accepted η.lift (fun _ => True) a := fun y =>
    ⟨tuple [endpoint y.val 0,endpoint y.val 1,endpoint y.val 2],
      .inr (η.lift.some (endpoint_mem η ha (Nat.le_of_lt_succ y.isLt))
        ⟨rfl,endpoint_false y.val⟩)⟩
  have inj : Function.Injective pack := by
    intro y z h
    apply Fin.ext
    apply endpoint_injective
    have e : [endpoint y.val 0,endpoint y.val 1,endpoint y.val 2] =
        [endpoint z.val 0,endpoint z.val 1,endpoint z.val 2] :=
      tuple_injective (congrArg Subtype.val h)
    have first := (List.cons.inj e).1
    have second := (List.cons.inj (List.cons.inj e).2).1
    have third := (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1
    funext j
    fin_cases j
    · exact first
    · exact second
    · exact third
  let _ := finite_answers η.lift (fun _ => True) a
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective pack inj

theorem many (d : ℕ) {a : ℕ} (ha : 0 < a) :
    cap a ^ (1024^(d+1)) < Nat.card (Accepted (etaFamily (d+1)) (fun _ => True) a) := by
  have big : 2 ≤ 1024^(d+1) := le_trans (by omega : 2 ≤ 6*(d+2)+1012) (depth_margin d)
  have h : 8 ≤ 4^(1024^(d+1)) :=
    (by decide : 8 ≤ 4^2).trans (Nat.pow_le_pow_right (by decide) big)
  suffices cap a ^ (1024^(d+1)) ≤ (etaFamily d).bound a from
    (Nat.lt_succ_of_le this).trans_le (endpoint_answers (etaFamily d) ha)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← Nat.mul_pow,show 4 * cap a = 64 * a^2 by unfold cap; ring]
  exact eta_growth d a

#print axioms accept_subset
#print axioms finite_answers
#print axioms few
#print axioms endpoint_false
#print axioms endpoint_answers
#print axioms many
end Active173
