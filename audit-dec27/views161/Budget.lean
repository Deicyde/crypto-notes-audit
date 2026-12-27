import SumsOfProducts.Remarks.TwoBlocks

/-! The all-functions quantifier in Note 161, Theorem 6.3. First
test each input coordinate. Then test equality on a grid where
each player sees only a row or only a column. -/

noncomputable section
namespace SumsOfProducts.Audit
abbrev Bits (n : ℕ) := Fin n → 𝔽₂
abbrev Views (K n σ : ℕ) := Fin K → Bits n →ₗ[𝔽₂] Bits σ

variable {K n σ r A : ℕ}

/-- The per-view conclusion from Statements.lean, with the views fixed. -/
def Works (r A : ℕ) (V : Views K n σ) : Prop :=
  ∀ p ≤ K ^ A, ∀ f : BoolFun (Fin n ⊕ Fin p), IsLayered r (K ^ A) K f →
    ∃ χ : (Fin (K ^ 2) → 𝔽₂) → Fin K → BoolFun (Fin σ ⊕ Fin p),
      (∀ μ a, HasBranchingProgram (2 ^ K ^ 3) (χ μ a)) ∧
      ∀ k x,
        let product μ := ∏ a, χ μ a (Sum.elim (V a k) x)
        f (Sum.elim k x) = ∑ μ, product μ ∧ ∀ μ μ', product μ = 1 → product μ' = 1 → μ = μ'

theorem empty_layers (X : Type) (B K r : ℕ) : HasLayers B K r (inputBits X) := by
  induction r with
  | zero => exact .inputs
  | succ r ih =>
    simpa using HasLayers.layer (∅ : Finset (BoolFun X)) ih (by simp) (by simp)

theorem coordinate (r B K : ℕ) {X : Type} (i : X) :
    IsLayered r B K (fun x => x i) :=
  ⟨_,empty_layers X B K r,Submodule.subset_span (Set.mem_insert_of_mem _ (show
    (fun x => x i) ∈ inputBits X from ⟨i,rfl⟩))⟩

theorem joined_injective {V : Views K n σ} (h : Works r A V) :
    Function.Injective (fun x : Bits n => fun a => V a x) := by
  intro x y eq
  funext i
  obtain ⟨χ,_,form⟩ := h 0 (Nat.zero_le _) (fun z => z (.inl i)) (coordinate _ _ _ _)
  have hx := (form x Fin.elim0).1
  have hy := (form y Fin.elim0).1
  refine hx.trans (Eq.trans ?_ hy.symm)
  refine Finset.sum_congr rfl (fun μ _ => Finset.prod_congr rfl (fun a _ => ?_))
  rw [show V a x = V a y from congrFun eq a]

theorem enough_bits {V : Views K n σ} (h : Works r A V) : n ≤ σ*K := by
  have sizes := Fintype.card_le_of_injective _ (joined_injective h)
  simpa only [Bits, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul,
    Nat.pow_le_pow_iff_right Nat.one_lt_two] using sizes

theorem no_unit_exponent {V : Views K (K+1) σ} (large : 2 ≤ K)
    (size : σ*K ≤ K+1) (h : Works r A V) : False := by
  have low := enough_bits h
  by_cases small : σ ≤ 1
  · have less := Nat.mul_le_mul_right K small
    rw [one_mul] at less
    omega
  · have big := Nat.mul_le_mul_right K (show 2 ≤ σ by omega)
    omega

/-- One transcript can cover at most one diagonal point. A product
that survives off the diagonal cannot be canceled by another one. -/
theorem grid_limit {I : Type} [Fintype I] {V : Views K n σ}
    (h : Works r A V) (grid : I → I → Bits n)
    (separated : ∀ i j a, V a (grid i j) = V a (grid i i) ∨ V a (grid i j) = V a (grid j j))
    (f : BoolFun (Fin n ⊕ Fin 0)) (cheap : IsLayered r (K^A) K f)
    (tests : ∀ i j, f (Sum.elim (grid i j) Fin.elim0) = 1 ↔ i = j) :
    Fintype.card I ≤ 2^(K^2) := by
  classical
  obtain ⟨χ,_,form⟩ := h 0 (Nat.zero_le _) f cheap
  let hit (i j : I) (μ : Bits (K^2)) := ∏ a, χ μ a (Sum.elim (V a (grid i j)) Fin.elim0)
  have bit (z : 𝔽₂) (hz : z ≠ 0) : z = 1 := by revert hz; revert z; decide
  have accept (i j : I) : i = j ↔ ∃ μ, hit i j μ ≠ 0 := by
    rw [← tests i j, (form (grid i j) Fin.elim0).1]
    change (∑ μ, hit i j μ) = 1 ↔ _
    constructor
    · intro one
      by_contra! none
      simp [none] at one
    · rintro ⟨μ,yes⟩
      refine (Finset.sum_eq_single_of_mem μ (Finset.mem_univ _) ?_).trans (bit _ yes)
      intro ν _ ne
      by_contra also
      exact ne ((form (grid i j) Fin.elim0).2 ν μ (bit _ also) (bit _ yes))
  choose name valid using fun i => (accept i i).mp rfl
  have inj : Function.Injective name := by
    intro i j same
    refine (accept i j).mpr ⟨name i,?_⟩
    have left := valid i
    have right := valid j
    rw [← same] at right
    unfold hit at *
    rw [Finset.prod_ne_zero_iff] at left right ⊢
    intro a ha
    rcases separated i j a with side | side
    · rw [side]
      exact left a ha
    · rw [side]
      exact right a ha
  simpa only [Bits,Fintype.card_fun,Fintype.card_fin,ZMod.card] using
    Fintype.card_le_of_injective name inj

#print axioms empty_layers
#print axioms coordinate
#print axioms joined_injective
#print axioms enough_bits
#print axioms no_unit_exponent
#print axioms grid_limit
end SumsOfProducts.Audit
end

/-! Group the players of Note 161, Theorem 6.3 by the half they
ignore. On a grid computing the inner product the paper's own
two-block lower bound then limits the dimension of each half. -/

noncomputable section
namespace SumsOfProducts.Audit

variable {K n σ r A m : ℕ}

/-- The same half must be invisible to a given player on the whole
grid. The two grouped factors retain transcript disjointness. -/
theorem grid_as_disjoint {V : Views K n σ} (h : Works r A V)
    (grid : (Fin 2 × Fin m → 𝔽₂) → Bits n) (ignored : Fin K → Fin 2)
    (separated : ∀ a, DependsOn (fun z => V a (grid z)) (halves m (ignored a))ᶜ)
    (f : BoolFun (Fin n ⊕ Fin 0)) (cheap : IsLayered r (K^A) K f) :
    IsDisjointSumOnBlocks (halves m) (↑(K^2 : ℕ) : ℝ)
      (fun z => f (Sum.elim (grid z) Fin.elim0)) := by
  classical
  obtain ⟨χ, _, form⟩ := h 0 (Nat.zero_le _) f cheap
  let number := (Fintype.equivFin (Bits (K^2))).symm
  let factor (μ : Bits (K^2)) (z : Fin 2 × Fin m → 𝔽₂) (a : Fin K) :=
    χ μ a (Sum.elim (V a (grid z)) Fin.elim0)
  let part (j : Fin (Fintype.card (Bits (K^2)))) (b : Fin 2) (z : Fin 2 × Fin m → 𝔽₂) :=
    ∏ a : Fin K with ignored a = b, factor (number j) z a
  have join (j : Fin (Fintype.card (Bits (K^2)))) (z : Fin 2 × Fin m → 𝔽₂) :
      ∏ b, part j b z = ∏ a, factor (number j) z a :=
    Finset.prod_fiberwise Finset.univ ignored (factor (number j) z)
  refine ⟨Fintype.card (Bits (K^2)), part, ?_, ?_, ?_, ?_⟩
  · rw [Real.rpow_natCast]
    simp [Bits, ZMod.card]
  · intro j b x y same
    refine Finset.prod_congr rfl fun a ha => ?_
    have ab := (Finset.mem_filter.mp ha).2
    have eq : V a (grid x) = V a (grid y) := separated a (by rw [ab]; exact same)
    unfold factor
    rw [eq]
  · intro z
    simp only [join]
    exact (form (grid z) Fin.elim0).1.trans
      (number.sum_comp (fun μ => ∏ a, factor μ z a)).symm
  · intro z j j' hj hj'
    rw [join] at hj hj'
    exact number.injective ((form (grid z) Fin.elim0).2 _ _ hj hj')

/-- Specialize with `SumsOfProducts.cancellation_helps` from
`SumsOfProducts.Remarks.TwoBlocks`. For positive K, 2^(K²+1) - 1
already exceeds the available number of transcripts. -/
theorem inner_grid_limit (lower : CancellationHelps) (large : 0 < K)
    {V : Views K n σ} (h : Works r A V)
    (grid : (Fin 2 × Fin m → 𝔽₂) → Bits n) (ignored : Fin K → Fin 2)
    (separated : ∀ a, DependsOn (fun z => V a (grid z)) (halves m (ignored a))ᶜ)
    (f : BoolFun (Fin n ⊕ Fin 0)) (cheap : IsLayered r (K^A) K f)
    (tests : ∀ z, f (Sum.elim (grid z) Fin.elim0) = innerProduct m z) :
    m ≤ K^2 := by
  have restricted := grid_as_disjoint h grid ignored separated f cheap
  have eq : (fun z => f (Sum.elim (grid z) Fin.elim0)) = innerProduct m := funext tests
  rw [eq] at restricted
  have low := (lower m).2 _ restricted
  rw [Real.rpow_natCast] at low
  by_contra! big
  have step : (2 : ℝ) ^ (K^2 + 1) ≤ 2 ^ m := pow_le_pow_right₀ one_le_two big
  rw [pow_succ] at step
  have pos : (1 : ℝ) < 2 ^ (K^2) := one_lt_pow₀ one_lt_two (by positivity)
  linarith

#print axioms grid_as_disjoint
#print axioms inner_grid_limit
end SumsOfProducts.Audit
end

/-! Identify the fixed-view predicate with the precise body of
Theorem 6.3 and constrain the exponent in that theorem. -/
namespace SumsOfProducts.Audit
open Filter

def AtExponent (r A e : ℕ) : Prop :=
  ∀ᶠ K : ℕ in atTop, ∀ n, K ≤ n → n ≤ K ^ A →
    ∃ (σ : ℕ) (V : Views K n σ), σ ^ e * K ≤ n ^ e ∧ Works r A V

theorem unpack : NormalForm ↔ ∀ r A, ∃ e ≥ 1, AtExponent r A e := Iff.rfl

theorem at_least_two {r A e : ℕ} (wide : 2 ≤ A) (pos : 1 ≤ e)
    (h : AtExponent r A e) : 2 ≤ e := by
  by_contra! sm
  have one : e = 1 := by omega
  subst e
  obtain ⟨K,hK,big⟩ := (h.and (eventually_ge_atTop 2)).exists
  have size : K + 1 ≤ K ^ A :=
    (show K + 1 ≤ K ^ 2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) wide)
  obtain ⟨σ,V,price,good⟩ := hK (K+1) (by omega) size
  rw [pow_one,pow_one] at price
  exact no_unit_exponent big price good

theorem range_of_views (nf : NormalForm) (r A : ℕ) (wide : 2 ≤ A) :
    ∃ e ≥ 2, ∀ᶠ K : ℕ in atTop, ∀ n, K ≤ n → n ≤ K ^ A →
      ∃ (σ : ℕ) (V : Views K n σ), n ≤ σ * K ∧ σ ^ e * K ≤ n ^ e ∧ Works r A V := by
  obtain ⟨e,pos,fits⟩ := unpack.mp nf r A
  refine ⟨e,at_least_two wide pos fits,?_⟩
  filter_upwards [fits] with K hK n lower upper
  obtain ⟨σ,V,price,good⟩ := hK n lower upper
  exact ⟨σ,V,enough_bits good,price,good⟩

#print axioms unpack
#print axioms at_least_two
#print axioms range_of_views
end SumsOfProducts.Audit

/-! A constraint on *every* bipartition of the players. -/
noncomputable section
namespace SumsOfProducts.Audit
open Module
variable {n m K r σ A : ℕ}
abbrev Two (m : ℕ) := Fin 2 × Fin m → 𝔽₂

private theorem eitherSide (i : Fin 2) : i = 0 ∨ i = 1 := by omega

theorem parity {X : Type} [Fintype X] (L : (X → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) :
    (fun x => L x) ∈ affine (inputBits X) := by
  classical
  have expand : (fun x => L x) = ∑ i, L (fun j => if i = j then 1 else 0) • (fun x : X → 𝔽₂ => x i) := by
    funext x
    rw [L.pi_apply_eq_sum_univ x]
    simp [mul_comm]
  rw [expand]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_insert_of_mem _ (show (fun x : X → 𝔽₂ => x i) ∈ inputBits X from ⟨i,rfl⟩))))

/-- Compute m pairwise products of parities and sum them for free. -/
theorem cheap_inner {X : Type} [Fintype X] (L : (X → 𝔽₂) →ₗ[𝔽₂] Two m)
    (two : 2 ≤ K) (room : m ≤ K^A) (r : ℕ) :
    IsLayered (r+1) (K^A) K (fun x => innerProduct m (L x)) := by
  classical
  let g := fun i : Fin m => fun x => L x (0,i) * L x (1,i)
  let gates := Finset.univ.image g
  have small : gates.card ≤ K^A := Finset.card_image_le.trans (by simpa using room)
  have gate : ∀ f ∈ gates, IsGateOn K (inputBits X) f := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    let a : Fin K := ⟨0,by omega⟩
    let b : Fin K := ⟨1,by omega⟩
    let side (j : Fin K) : Fin 2 := if j = a then 0 else 1
    refine ⟨fun y => y a * y b, fun j x => L x (side j,i), fun j => ?_, fun x => ?_⟩
    · exact parity ((LinearMap.proj (side j,i)).comp L)
    · have ne : b ≠ a := by simp [a,b]
      simp [side,ne,g]
  refine ⟨_,HasLayers.layer gates (empty_layers X (K^A) K r) small gate,?_⟩
  have sum : (fun x => innerProduct m (L x)) = ∑ i, g i := by
    funext x
    simp [innerProduct,g]
  rw [sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span <| Set.mem_insert_of_mem _ <|
    Or.inr (show g i ∈ gates from Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

def select (V : Views K n σ) (side : Fin K → Fin 2) (i : Fin 2) :
    Bits n →ₗ[𝔽₂] ({a // side a = i} → Bits σ) := LinearMap.pi fun a => V a.val

theorem hide {V : Views K n σ} {side : Fin K → Fin 2} {i : Fin 2}
    (large : m ≤ finrank 𝔽₂ (LinearMap.ker (select V side i))) :
    ∃ U : Bits m →ₗ[𝔽₂] Bits n, Function.Injective U ∧ ∀ a, side a = i → ∀ x, V a (U x) = 0 := by
  let P := LinearMap.ker (select V side i)
  obtain ⟨g, inj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank 𝔽₂ (Bits m) ≤ finrank 𝔽₂ P by simpa [Bits] using large)
  refine ⟨P.subtype.comp g, P.subtype_injective.comp inj, fun a ha x => ?_⟩
  exact congrFun (LinearMap.mem_ker.mp (g x).property) ⟨a,ha⟩

def combine (U : Fin 2 → Bits m →ₗ[𝔽₂] Bits n) : Two m →ₗ[𝔽₂] Bits n where
  toFun z := U 0 (fun i => z (0,i)) + U 1 (fun i => z (1,i))
  map_add' x y := by
    change U 0 ((fun i => x (0,i)) + (fun i => y (0,i))) + U 1 ((fun i => x (1,i)) + (fun i => y (1,i))) = _
    rw [map_add, map_add]
    abel
  map_smul' c x := by
    change U 0 (c • (fun i => x (0,i))) + U 1 (c • (fun i => x (1,i))) = _
    rw [map_smul, map_smul, smul_add]
    rfl

theorem hidden_bound (lower : CancellationHelps) (two : 2 ≤ K) (room : m ≤ K^A)
    {V : Views K n σ} (works : Works (r+1) A V) (side : Fin K → Fin 2)
    (large : ∀ i, m ≤ finrank 𝔽₂ (LinearMap.ker (select V side i))) : m ≤ K^2 := by
  choose U inj vanishes using fun i => hide (large i)
  have sep : ∀ a, DependsOn (fun z => V a (combine U z)) (halves m (side a))ᶜ := by
    intro a x y hx
    change V a (U 0 _ + U 1 _) = V a (U 0 _ + U 1 _)
    rw [map_add, map_add]
    rcases eitherSide (side a) with h | h
    · have eq : (fun i => x (1,i)) = (fun i => y (1,i)) := funext fun i => hx (1,i) (by simp [halves,h])
      rw [vanishes 0 a h, vanishes 0 a h, eq]
    · have eq : (fun i => x (0,i)) = (fun i => y (0,i)) := funext fun i => hx (0,i) (by simp [halves,h])
      rw [vanishes 1 a h, vanishes 1 a h, eq]
  have mono : Function.Injective (combine U) := by
    intro x y e
    have first : (fun i => x (0,i)) = (fun i => y (0,i)) := by
      apply inj 0
      apply joined_injective works
      funext a
      rcases eitherSide (side a) with h | h
      · exact (vanishes 0 a h _).trans (vanishes 0 a h _).symm
      · have same := congrArg (V a) e
        simp only [combine, LinearMap.coe_mk, AddHom.coe_mk, map_add, vanishes 1 a h, add_zero] at same
        exact same
    have second : (fun i => x (1,i)) = (fun i => y (1,i)) := by
      apply inj 1
      change U 0 _ + U 1 _ = U 0 _ + U 1 _ at e
      rw [first] at e
      exact add_left_cancel e
    funext ⟨i,j⟩
    rcases eitherSide i with rfl | rfl
    · exact congrFun first j
    · exact congrFun second j
  obtain ⟨D, left⟩ := (combine U).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr mono)
  let main : (Fin n ⊕ Fin 0 → 𝔽₂) →ₗ[𝔽₂] Bits n := LinearMap.pi fun i => LinearMap.proj (Sum.inl i)
  refine inner_grid_limit lower (by omega) works (combine U) side sep _ (cheap_inner (D.comp main) two room r) ?_
  intro z
  exact congrArg (innerProduct m) (DFunLike.congr_fun left z)

/-- At least one of any two groups misses at most K² independent bits. -/
theorem split_ranks (lower : CancellationHelps) (two : 2 ≤ K) (wide : 3 ≤ A)
    {V : Views K n σ} (works : Works (r+1) A V) (side : Fin K → Fin 2) :
    ∃ i, finrank 𝔽₂ (LinearMap.ker (select V side i)) ≤ K^2 := by
  by_contra! bad
  have enough : K^2+1 ≤ K^A := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega) wide)
    nlinarith [Nat.mul_le_mul_left (K^2) two]
  have := hidden_bound lower two enough works side bad
  omega

theorem half (lower : CancellationHelps) (two : 2 ≤ K) (wide : 3 ≤ A)
    {V : Views K n σ} (works : Works (r+1) A V) :
    n ≤ ((K+1)/2)*σ + K^2 := by
  classical
  obtain ⟨S, _, size⟩ := Finset.exists_subset_card_eq
    (show K/2 ≤ (Finset.univ : Finset (Fin K)).card by simp; omega)
  let side := fun a : Fin K => (if a ∈ S then 0 else 1 : Fin 2)
  have small (i : Fin 2) : Fintype.card {a // side a = i} ≤ (K+1)/2 := by
    rw [Fintype.card_subtype]
    rcases eitherSide i with rfl | rfl
    · have eq : Finset.univ.filter (fun a => side a = 0) = S := by ext a; simp [side]
      rw [eq, size]
      omega
    · have eq : Finset.univ.filter (fun a => side a = 1) = Sᶜ := by ext a; simp [side]
      rw [eq, Finset.card_compl, Fintype.card_fin, size]
      omega
  obtain ⟨i, low⟩ := split_ranks lower two wide works side
  have dim : finrank 𝔽₂ ({a // side a = i} → Bits σ) = Fintype.card {a // side a = i} * σ := by
    rw [finrank_pi_fintype]
    simp [Bits]
  have rank := (LinearMap.range (select V side i)).finrank_le
  rw [dim] at rank
  have eq := (select V side i).finrank_range_add_finrank_ker
  rw [show finrank 𝔽₂ (Bits n) = n by simp [Bits]] at eq
  exact eq ▸ Nat.add_le_add (rank.trans (Nat.mul_le_mul_right _ (small i))) low

#print axioms half
#print axioms parity
#print axioms cheap_inner
#print axioms hide
#print axioms hidden_bound
#print axioms split_ranks
end SumsOfProducts.Audit
end

namespace SumsOfProducts.Audit
variable {n K σ r A : ℕ}

/-- Specialization to the upstream two-block theorem. -/
theorem half_of_works (two : 2 ≤ K) (wide : 3 ≤ A) {V : Views K n σ}
    (works : Works (r+1) A V) : n ≤ ((K+1)/2)*σ + K^2 :=
  half cancellation_helps two wide works

open Filter in
theorem normal_view_budget (nf : NormalForm) (r A : ℕ) (wide : 3 ≤ A) :
    ∃ e ≥ 2, ∀ᶠ K : ℕ in atTop, ∀ n, K ≤ n → n ≤ K ^ A →
      ∃ (σ : ℕ) (V : Views K n σ), n ≤ σ * K ∧ n ≤ ((K+1)/2)*σ + K^2 ∧
        σ ^ e * K ≤ n ^ e ∧ Works (r+1) A V := by
  obtain ⟨e, lower, works⟩ := range_of_views nf (r+1) A (by omega)
  refine ⟨e,lower,?_⟩
  filter_upwards [works, eventually_ge_atTop 2] with K hK two n lo hi
  obtain ⟨σ, V, small, budget, ok⟩ := hK n lo hi
  exact ⟨σ,V,small,half_of_works two wide ok,budget,ok⟩

#print axioms half_of_works
#print axioms normal_view_budget
end SumsOfProducts.Audit
