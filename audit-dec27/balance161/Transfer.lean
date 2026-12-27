import Concepts
import Rows
import Mathlib.Data.Fintype.Sets

/-! Work with exactly the sums, ignored blocks and depths of note 161. -/
namespace SumsOfProducts.BalancedAudit
open _root_.BalancedAudit
noncomputable section
variable {n k T N : ℕ} {Λ D : ℝ}

def EqualTests (k : ℕ) (Λ : ℝ) (f : BoolFun (Fin n)) : Prop :=
  ∀ C : Family n k, Apart C → (∀ i, (C i).card = n / k) →
    IsSumOnBlocks (fun i => ↑(C i)) Λ f

/-- Keep the same products. Give every unused block a constant factor. -/
theorem weaken {f : BoolFun (Fin n)} {C : Fin k → Set (Fin n)} {B : Fin T → Set (Fin n)}
    (sum : IsSumOnBlocks C Λ f) (e : Fin k ↪ Fin T)
    (sub : ∀ i, B (e i) ⊆ C i) : IsSumOnBlocks B Λ f := by
  obtain ⟨a, h, budget, ignores, eq⟩ := sum
  let g := fun j => Function.extend e (h j) (fun _ => (fun _ => 1 : BoolFun (Fin n)))
  have inside (j i) : g j (e i) = h j i := e.injective.extend_apply _ _ _
  have outside (j i) (hi : i ∉ Set.range e) : g j i = fun _ => 1 := Function.extend_apply' _ _ _ hi
  refine ⟨a, g, budget, fun j i => ?_, fun x => ?_⟩
  · by_cases hi : i ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hi
      rw [inside]
      exact fun _ _ agree => ignores j l fun v hv => agree v (fun h' => hv (sub l h'))
    · rw [outside j i hi]
      exact fun _ _ _ => rfl
  · rw [eq]
    exact Finset.sum_congr rfl fun j _ => Fintype.prod_of_injective e e.injective
      (fun i => h j i x) (fun i => g j i x) (fun i hi => congrFun (outside j i hi) x)
        (fun i => congrFun (inside j i).symm x)

theorem arbitrary {f : BoolFun (Fin n)} (hk : 0 < k) (many : 2*k-1 ≤ T)
    (test : EqualTests k Λ f) : IsSumOfProducts T Λ f := by
  classical
  intro B disj
  let S : Family n T := fun i => (B i).toFinset
  have apart : Apart S := fun _ _ ne => Set.disjoint_toFinset.mpr (disj ne)
  obtain ⟨e, C, pair, sub, size⟩ := selection S apart hk many
  exact weaken (test C pair size) e fun i _ hx => sub i (Set.mem_toFinset.mpr hx)

def rename (u : Fin n ↪ Fin N) : Formula (Fin n) → Formula (Fin N)
  | .var i => .var (u i)
  | .const b => .const b
  | .gate op a b => .gate op (rename u a) (rename u b)

theorem depth_copy (u : Fin n ↪ Fin N) (φ : Formula (Fin n)) :
    (rename u φ).depth = φ.depth ∧ ∀ x, (rename u φ).eval x = φ.eval (x ∘ u) := by
  induction φ with
  | var | const => exact ⟨rfl, fun _ => rfl⟩
  | gate op a b l r =>
    simp only [rename, Formula.depth, Formula.eval, l.1, r.1, l.2, r.2, and_self, forall_const]

theorem shallow_copy (u : Fin n ↪ Fin N) {f : BoolFun (Fin n)} (h : HasDepth f D) :
    HasDepth (fun x => f (x ∘ u)) D := by
  obtain ⟨φ, le, rfl⟩ := h
  exact ⟨rename u φ, by rw [(depth_copy u φ).1]; exact le, funext (depth_copy u φ).2⟩

/-- Substitute zero for the extra inputs after transferring the ignored blocks. -/
theorem restrict (u : Fin n ↪ Fin N) {f : BoolFun (Fin n)}
    (big : IsSumOfProducts T Λ (fun x => f (x ∘ u))) : IsSumOfProducts T Λ f := by
  intro B disj
  let C := fun i => u '' B i
  have pair : DisjointBlocks C := by
    intro i j ne
    exact Set.disjoint_image_of_injective u.injective (disj ne)
  obtain ⟨a, h, budget, ignores, eq⟩ := big C pair
  let pad := fun x : Fin n → 𝔽₂ => Function.extend u x (fun _ => (0 : 𝔽₂))
  have onInput (x i) : pad x (u i) = x i := u.injective.extend_apply _ _ _
  refine ⟨a, fun j i x => h j i (pad x), budget, fun j i x y agree => ?_, fun x => ?_⟩
  · refine ignores j i (fun v hv => ?_)
    by_cases hmem : v ∈ Set.range u
    · obtain ⟨w, rfl⟩ := hmem
      rw [onInput, onInput]
      exact agree w (fun hw => hv ⟨w, hw, rfl⟩)
    · exact (Function.extend_apply' x _ v hmem).trans (Function.extend_apply' y (fun _ => (0 : 𝔽₂)) v hmem).symm
  · have same : pad x ∘ u = x := funext (onInput x)
    exact (congrArg f same.symm).trans (eq (pad x))

/-- For k dividing N every large test is a partition of all N coordinates. -/
theorem full_to_arbitrary (hk : 0 < k) (many : 2*k-1 ≤ T) (fits : n ≤ N)
    (test : ∀ g : BoolFun (Fin N), HasDepth g D → EqualTests k Λ g)
    (f : BoolFun (Fin n)) (hf : HasDepth f D) : IsSumOfProducts T Λ f :=
  let u := Fin.castLEEmb fits
  restrict u (arbitrary hk many (test _ (shallow_copy u hf)))

#print axioms weaken
#print axioms arbitrary
#print axioms depth_copy
#print axioms shallow_copy
#print axioms restrict
#print axioms full_to_arbitrary
end
end SumsOfProducts.BalancedAudit
