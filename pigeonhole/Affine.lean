import FregeModP.Background.Degrees

/-! Algebraic part of the parity extension. The inputs are the affine residuals of
    premises and conclusion, and the left, right and output values of binary gates.
    A point of V is a putative valuation of variables and gate outputs. -/
noncomputable section
namespace FregeModP.Audit
open Finset Submodule

local notation "K" => ZMod 2

variable {V Ω I J : Type} [AddCommGroup V] [Module K V]

/-- An affine function written as a linear part plus a constant. -/
def Aff (f : V → K) := ∃ (L : V →ₗ[K] K) (b : K), ∀ x, f x = L x + b

/-- If a system of affine tests has no common zero, weighted membership of all its
    residuals in a subspace implies membership of the weight itself. -/
theorem affine_elim [Fintype I] (u : I → V → K) (aff : ∀ i, Aff (u i))
    (bad : ¬ ∃ x, ∀ i, u i x = 0)
    (S : Submodule K (Ω → K)) (m : Ω → K) (v : Ω → V)
    (hm : ∀ i, m * (u i ∘ v) ∈ S) : m ∈ S := by
  classical
  choose A b eq using aff
  let L := LinearMap.pi A
  have outside : b ∉ LinearMap.range L := by
    rintro ⟨x, hx⟩
    apply bad
    refine ⟨-x, fun i => ?_⟩
    have hi : A i x = b i := congrFun hx i
    rw [eq, map_neg, hi, neg_add_cancel]
  obtain ⟨f, fn, fk⟩ := Submodule.exists_le_ker_of_notMem outside
  have cert (x : V) : ∑ i, u i x * f (Pi.single i 1) = f b := by
    have hu : (fun i => u i x) = L x + b := funext fun i => eq i x
    have hx : f (L x) = 0 := fk (LinearMap.mem_range_self _ _)
    rw [← zero_add (f b), ← hx, ← map_add, ← hu, ← Finset.univ_sum_single (fun i => u i x), map_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  have h : f b • m ∈ S := by
    refine mem_of_eq (sum_mem (t := univ) fun i _ => S.smul_mem (f (Pi.single i 1)) (hm i)) ?_
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.mul_apply, Function.comp_apply]
    rw [← cert (v ω), sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simpa [fn] using S.smul_mem (f b)⁻¹ h

/-- The two elements of the Boolean field. -/
private theorem two_values : ∀ x : K, x = 0 ∨ x = 1 := by decide

/-- One inference in the parity extension. Only one argument per exceptional gate
    is fixed. The number of premises is unrestricted. The affine hypothesis on the
    gate residual holds when the output and right child are affine and each gate is
    AND or OR. 'op' is otherwise free. -/
theorem parity_inference [Fintype I] [Fintype J]
    (E : Equations 2 Ω) [E.Filtered] (d : ℕ) (v : Ω → V)
    (P : I → V → K) (a : V → K) (x y z : J → V → K) (op : J → K → K → K)
    (hP : ∀ i, Aff (P i)) (ha : Aff a) (hx : ∀ j, Aff (x j))
    (hg : ∀ j t, Aff fun w => z j w - op j t (y j w))
    (sound : ∀ w, (∀ i, P i w = 0) → (∀ j, z j w = op j (x j w) (y j w)) → a w = 0)
    (da : a ∘ v ∈ E.B d) (dx : ∀ j, x j ∘ v ∈ E.B d) :
    a ∘ v ∈ E.B ((Fintype.card J + 1) * d) *
      span K (Set.range (fun i => P i ∘ v) ∪
        Set.range (fun j ω => z j (v ω) - op j (x j (v ω)) (y j (v ω)))) := by
  classical
  let X (ω : Ω) (j : J) := x j (v ω)
  let W (β : J → K) := indicator 2 (fun ω => X ω = β)
  have split : a ∘ v = ∑ β : J → K, W β * (a ∘ v) := funext fun ω => by
    simp [W, Finset.sum_apply]
  rw [split]
  refine sum_mem fun β _ => ?_
  have dW : W β ∈ E.B (Fintype.card J * d) := by
    have point (j : J) : indicator 2 (fun ω => X ω j = β j) ∈ E.B d := by
      have hh := E.one_sub_mem ((E.B d).sub_mem (dx j) (E.const_mem (β j) d))
      refine mem_of_eq hh (funext fun ω => ?_)
      change indicator 2 (fun ω => X ω j = β j) ω = 1 - (X ω j - β j)
      simp only [indicator_apply]
      rcases two_values (X ω j) with h|h <;> rcases two_values (β j) with k|k <;> rw [h,k] <;> decide
    have hh := E.prod_mem (s := univ) fun j _ => point j
    rw [prod_indicator, card_univ] at hh
    exact mem_of_eq hh (indicator_congr fun _ => by simp [funext_iff])
  have deg := E.mul_mem dW da (c := (Fintype.card J + 1) * d) (by rw [Nat.add_mul, one_mul])
  let U : (I ⊕ J) ⊕ (J ⊕ Unit) → V → K :=
    Sum.elim (Sum.elim P (fun j w => x j w - β j))
      (Sum.elim (fun j w => z j w - op j (β j) (y j w)) (fun _ w => 1 - a w))
  have aff : ∀ i, Aff (U i) := by
    rintro ((i|j)|(j|_))
    · exact hP i
    · obtain ⟨L, b, e⟩ := hx j
      exact ⟨L, b - β j, fun w => by simp [U, e, add_sub_assoc]⟩
    · exact hg _ _
    · obtain ⟨L, b, e⟩ := ha
      exact ⟨-L, 1 - b, fun w => by
        change 1 - a w = -(L w) + (1 - b)
        rw [e]
        ring⟩
  have bad : ¬∃ w, ∀ i, U i w = 0 := by
    rintro ⟨w, hw⟩
    have pre : ∀ i, P i w = 0 := fun i => hw (.inl (.inl i))
    have gate : ∀ j, z j w = op j (x j w) (y j w) := by
      intro j
      have l : x j w = β j := sub_eq_zero.1 (hw (.inl (.inr j)))
      rw [l]
      exact sub_eq_zero.1 (hw (.inr (.inl j)))
    have no : (1 : K) - a w = 0 := hw (.inr (.inr ()))
    simp [sound w pre gate] at no
  apply affine_elim U aff bad _ _ v
  rintro ((i|j)|(j|_))
  · exact mul_mem_mul deg (subset_span (Or.inl ⟨i, rfl⟩))
  · refine mem_of_eq (zero_mem _) (funext fun ω => ?_)
    by_cases same : X ω = β
    · have hj : x j (v ω) = β j := congrFun same j
      simp [U, hj]
    · simp [W, same]
  · refine mem_of_eq (mul_mem_mul deg (subset_span (Or.inr ⟨j, rfl⟩))) (funext fun ω => ?_)
    by_cases same : X ω = β
    · have hj : x j (v ω) = β j := congrFun same j
      simp [U, hj]
    · simp [W, same]
  · refine mem_of_eq (zero_mem _) (funext fun ω => ?_)
    rcases two_values (a (v ω)) with h|h <;> simp [U, h]

#print axioms affine_elim
#print axioms parity_inference
end FregeModP.Audit
