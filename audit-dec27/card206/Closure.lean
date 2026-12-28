import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Countable

/- One countable enlargement works for every finite support. At most n
   elements of the support suffice to force its inclusion, even if the
   observed set contains elements larger than the support maximum. -/
namespace Audit206
open Cardinal Set

theorem small_support_closure {B : Type} (n : ℕ) (hB : #B ≤ ℵ_ (n : Ordinal)) :
    ∃ F : Finset B → Set B, (∀ T, (F T).Countable) ∧
      ∀ S : Finset B, ∃ U : Finset B, U ⊆ S ∧ U.card ≤ n ∧
        ∀ T : Finset B, U ⊆ T → (↑S : Set B) ⊆ F T := by
  induction n generalizing B with
  | zero =>
    have : Countable B := mk_le_aleph0_iff.mp (by simpa using hB)
    exact ⟨fun _ => univ, fun _ => countable_univ, fun _ =>
      ⟨∅, Finset.empty_subset _, le_rfl, fun _ _ => subset_univ _⟩⟩
  | succ n ih =>
    obtain ⟨ordB, well, hord⟩ := exists_ord_eq_type_lt B
    have small (b : B) : #(Iio b) ≤ ℵ_ (n : Ordinal) := by
      have lt := (mk_Iio_lt b hord).trans_le hB
      rwa [Nat.cast_succ, ← succ_aleph, Order.lt_succ_iff] at lt
    let G (b : B) := Classical.choose (ih (small b))
    have spec (b : B) := Classical.choose_spec (ih (small b))
    let below (b : B) (T : Finset B) : Finset (Iio b) := T.subtype (· < b)
    let F (T : Finset B) : Set B :=
      ⋃ b ∈ (↑T : Set B), insert b (Subtype.val '' G b (below b T))
    refine ⟨F, fun T => ?_, fun S => ?_⟩
    · exact T.countable_toSet.biUnion fun b _ =>
        (((spec b).1 (below b T)).image Subtype.val).insert b
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, fun _ _ => by simp⟩
    let b := S.max' ne
    obtain ⟨W, hW, size, cover⟩ := (spec b).2 (below b S)
    refine ⟨insert b (W.image Subtype.val), ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact S.max'_mem ne
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_subtype.mp (hW hy)
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans size))
    · intro T incl x hx
      have hb : b ∈ T := incl (Finset.mem_insert_self _ _)
      refine mem_iUnion₂.mpr ⟨b, hb, ?_⟩
      by_cases eq : x = b
      · exact Or.inl eq
      have lt : x < b := lt_of_le_of_ne (S.le_max' x hx) eq
      have sub : W ⊆ below b T := by
        intro y hy
        refine Finset.mem_subtype.mpr (incl (Finset.mem_insert.mpr (.inr ?_)))
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
      exact Or.inr ⟨⟨x, lt⟩, cover (below b T) sub (Finset.mem_subtype.mpr hx), rfl⟩

#print axioms small_support_closure
end Audit206
