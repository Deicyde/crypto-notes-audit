import Std
import Shared.ProofSystems.ParityResolution.Basic

/-!
The proof graph may reuse premises, repeat inputs and contain irrelevant lines.
The extraction keeps only the clauses needed for a given list of targets.
-/

namespace Cores174
open ProofSystems ProofSystems.ParityResolution

variable {V : Type} {Φ : CNF V} {lines : List (LinearClause V)}

theorem extract (d : Derivation (Infers Φ.toLinear) lines) :
    ∀ targets : List (LinearClause V), targets ⊆ lines →
      ∃ Ψ : CNF V, Ψ ⊆ Φ ∧ 2 * Ψ.length ≤ lines.length + targets.length ∧
      ∀ x, Ψ.Holds x → ∀ C ∈ targets, C.Holds x := by
  classical
  induction d with
  | nil =>
    intro t h
    have e := List.subset_nil.mp h
    subst t
    exact ⟨[],List.nil_subset _,Nat.le_refl _,fun _ _ _ m => by cases m⟩
  | @cons old ps C _ step sub ih =>
    intro t h
    by_cases hit : C ∈ t
    · let tail := t.filter (fun D => decide (D ≠ C))
      have short : tail.length < t.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨C, hit, by simp⟩
      have into : tail ⊆ old := by
        intro D m
        obtain ⟨e, ne⟩ := List.mem_filter.mp m
        exact (List.mem_cons.mp (h e)).resolve_left (of_decide_eq_true ne)
      have rest (D) (m : D ∈ t) : D = C ∨ D ∈ tail := by
        by_cases e : D = C
        · exact .inl e
        · exact .inr (List.mem_filter.mpr ⟨m, by simp [e]⟩)
      cases step with
      | clause mem =>
        obtain ⟨A, ha, rfl⟩ := List.mem_map.mp mem
        obtain ⟨Ψ, incl, cost, entails⟩ := ih tail into
        refine ⟨A :: Ψ, List.cons_subset.mpr ⟨ha, incl⟩, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        intro x sat D m
        rcases rest D m with rfl | e
        · exact Clause.holds_toLinear.mpr (sat _ List.mem_cons_self)
        · exact entails x (fun _ p => sat _ (List.mem_cons_of_mem _ p)) D e
      | @implied A B _ rule =>
        have both : A :: B :: tail ⊆ old :=
          List.cons_subset.mpr ⟨sub List.mem_cons_self,
            List.cons_subset.mpr ⟨sub (List.mem_cons_of_mem _ List.mem_cons_self), into⟩⟩
        obtain ⟨Ψ,incl,cost,entails⟩ := ih _ both
        refine ⟨Ψ, incl, ?_, ?_⟩
        · simp only [List.length_cons] at cost ⊢
          omega
        intro x sat D m
        have good := entails x sat
        rcases rest D m with rfl | e
        · exact rule x (good A List.mem_cons_self)
            (good B (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact good D (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))
    · obtain ⟨Ψ, incl, cost, entails⟩ := ih t (by
        intro D m
        exact (List.mem_cons.mp (h m)).resolve_left (fun e => hit (e ▸ m)))
      refine ⟨Ψ, incl, ?_, entails⟩
      simp only [List.length_cons]
      omega

theorem core (proof : Refutation Φ.toLinear lines) :
    ∃ Ψ : CNF V, Ψ ⊆ Φ ∧ 2 * Ψ.length ≤ lines.length + 1 ∧ ¬Ψ.Satisfiable := by
  obtain ⟨Ψ, incl, cost, entails⟩ := extract proof.1 [[]]
    (List.cons_subset.mpr ⟨proof.2, List.nil_subset _⟩)
  refine ⟨Ψ, incl, cost, ?_⟩
  rintro ⟨x, sat⟩
  exact LinearClause.not_holds_nil (entails x sat [] List.mem_cons_self)

#print axioms extract
#print axioms core
end Cores174

namespace Cores174
open ProofSystems ProofSystems.ParityResolution
variable {V : Type} [DecidableEq V]

/-- The conditional probability of falsifying a clause multiplied by 2^k,
    when the variables in A are fixed and each other bit is fair. -/
def price (A : List V) (x : V → Bool) : Clause V → Nat
  | [] => 1
  | (v,b) :: C =>
    (if v ∈ A then (if x v = b then 0 else 2) else 1) * price A x C

def cost (A : List V) (x : V → Bool) : CNF V → Nat
  | [] => 0
  | C :: Φ => price A x C + cost A x Φ

def flip (x : V → Bool) (v : V) : V → Bool := fun i => if i = v then !x i else x i

def proper (Φ : CNF V) : Prop := ∀ C ∈ Φ, (C.map Prod.fst).Nodup
def uniform (k : Nat) (Φ : CNF V) : Prop := ∀ C ∈ Φ, C.length = k

variable {v : V} {C : Clause V} {Φ : CNF V} {k : Nat}

theorem unchanged (A : List V) (x : V → Bool) (absent : v ∉ C.map Prod.fst) :
    price (v::A) x C = price A x C ∧ price (v::A) (flip x v) C = price A x C := by
  induction C with
  | nil => exact ⟨rfl,rfl⟩
  | cons a C ih =>
    obtain ⟨i,b⟩ := a
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    have neq := Ne.symm absent.1
    obtain ⟨h,g⟩ := ih absent.2
    simp only [price, List.mem_cons, neq, false_or, h, g, flip, ↓reduceIte, and_self]

theorem splitPrice (A : List V) (x : V → Bool) (fresh : v ∉ A)
    (ok : (C.map Prod.fst).Nodup) :
    price (v::A) x C + price (v::A) (flip x v) C = price A x C + price A x C := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    obtain ⟨i,b⟩ := a
    rw [List.map_cons, List.nodup_cons] at ok
    by_cases e : i = v
    · subst i
      obtain ⟨h,g⟩ := unchanged A x ok.1
      cases b <;> cases val : x v <;> simp [price, flip, fresh, val, h, g, Nat.two_mul]
    · simp only [price, List.mem_cons, e, false_or, flip, ↓reduceIte]
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact congrArg _ (ih ok.2)

theorem splitCost (A : List V) (x : V → Bool) (fresh : v ∉ A) (ok : proper Φ) :
    cost (v::A) x Φ + cost (v::A) (flip x v) Φ = cost A x Φ + cost A x Φ := by
  induction Φ with
  | nil => rfl
  | cons C Φ ih =>
    have h := splitPrice A x fresh (ok C List.mem_cons_self)
    have g := ih (fun _ m => ok _ (List.mem_cons_of_mem _ m))
    simp only [cost]
    omega

theorem emptyCost (x : V → Bool) (Φ : CNF V) : cost [] x Φ = Φ.length := by
  have base (C : Clause V) : price [] x C = 1 := by
    induction C with
    | nil => rfl
    | cons a C ih => cases a; simp [price, ih]
  induction Φ with
  | nil => rfl
  | cons C Φ ih => simp [cost, base, ih, Nat.add_comm]

theorem mean (A : List V) (ds : A.Nodup) (ok : proper Φ) (t : Nat)
    (lo : ∀ x, t ≤ cost A x Φ) :
    t ≤ Φ.length ∧ (Φ.length = t → ∀ x, cost A x Φ = t) := by
  induction A with
  | nil => simpa [emptyCost] using
      (show t ≤ Φ.length ∧ (Φ.length = t → ∀ _ : V → Bool, Φ.length = t) from
        ⟨by simpa [emptyCost] using lo (fun _ => false), fun e _ => e⟩)
  | cons v A ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp ds
    have old (x : V → Bool) : t ≤ cost A x Φ := by
      have h := splitCost A x fresh ok
      have := lo x
      have := lo (flip x v)
      omega
    obtain ⟨bound, tight⟩ := ih tail old
    refine ⟨bound, fun eq x => ?_⟩
    have h := splitCost A x fresh ok
    have := tight eq x
    have := lo x
    have := lo (flip x v)
    omega

theorem lastPrice (A : List V) (x : V → Bool) (inside : ∀ l ∈ C, l.1 ∈ A) :
    (C.Holds x → price A x C = 0) ∧ (¬ C.Holds x → price A x C = 2^C.length) := by
  induction C with
  | nil => simp [price]
  | cons a C ih =>
    obtain ⟨v,b⟩ := a
    obtain ⟨yes,no⟩ := ih (fun _ m => inside _ (List.mem_cons_of_mem _ m))
    have hv : v ∈ A := inside _ List.mem_cons_self
    by_cases e : x v = b
    · simp [price, hv, e]
    · by_cases h : Clause.Holds C x
      · simp [price, hv, h, yes h]
      · simp [price, hv, e, h, no h, Nat.pow_succ, Nat.mul_comm]

/-- Number of input positions falsified by x, counting repeats. -/
noncomputable def misses (x : V → Bool) (Φ : CNF V) : Nat := by
  classical
  exact (Φ.filter fun C => decide (¬ C.Holds x)).length

theorem lastCost (A : List V) (x : V → Bool) (same : uniform k Φ)
    (inside : ∀ C ∈ Φ, ∀ l ∈ C, l.1 ∈ A) :
    cost A x Φ = 2^k * misses x Φ := by
  classical
  induction Φ with
  | nil => simp [cost, misses]
  | cons C Φ ih =>
    have e := ih (fun _ m => same _ (List.mem_cons_of_mem _ m))
      (fun _ m => inside _ (List.mem_cons_of_mem _ m))
    obtain ⟨yes,no⟩ := lastPrice A x (inside C List.mem_cons_self)
    have w := same C List.mem_cons_self
    by_cases h : Clause.Holds C x
    · simp [cost, yes h, e, misses, h]
    · simp [cost, no h, w, e, misses, h, Nat.mul_add, Nat.add_comm]

theorem nd {α : Type} [DecidableEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp
  | a :: l => by
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, nd (l.filter fun b => !b == a)⟩
termination_by l => l.length
decreasing_by
  have := List.length_filter_le (fun b => !b == a) l
  simp only [List.length_cons]
  omega

theorem cover (ok : proper Φ) (same : uniform k Φ) (bad : ¬ Φ.Satisfiable) :
    2^k ≤ Φ.length ∧ (Φ.length = 2^k → ∀ x, misses x Φ = 1) := by
  classical
  let A := (Φ.flatMap (fun C => C.map Prod.fst)).eraseDups
  have inside (C : Clause V) (m : C ∈ Φ) (l : Literal V) (e : l ∈ C) : l.1 ∈ A :=
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨C, m, List.mem_map.mpr ⟨l,e,rfl⟩⟩)
  have lo (x : V → Bool) : 2^k ≤ cost A x Φ := by
    have fail : ¬ Φ.Holds x := fun yes => bad ⟨x,yes⟩
    obtain ⟨C, h⟩ := Classical.not_forall.mp fail
    obtain ⟨m, no⟩ := Classical.not_imp.mp h
    rw [lastCost A x same inside]
    apply Nat.le_mul_of_pos_right
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨m, by simpa using no⟩)
  obtain ⟨bound,tight⟩ := mean A (nd _) ok (2^k) lo
  refine ⟨bound, fun eq x => ?_⟩
  have h := tight eq x
  rw [lastCost A x same inside] at h
  exact Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) (h.trans (Nat.mul_one _).symm)

theorem floor {R : List (LinearClause V)} (ok : proper Φ) (same : uniform k Φ)
    (proof : Refutation Φ.toLinear R) :
    2*2^k ≤ R.length+1 ∧
    (R.length ≤ 2*2^k → ∃ Ψ : CNF V, Ψ ⊆ Φ ∧ Ψ.length = 2^k ∧ ∀ x, misses x Ψ = 1) := by
  obtain ⟨Ψ, incl, cost, bad⟩ := core proof
  obtain ⟨bound, tight⟩ := cover (fun _ m => ok _ (incl m)) (k := k)
    (fun _ m => same _ (incl m)) bad
  exact ⟨by omega, fun h => ⟨Ψ,incl,by omega,tight (by omega)⟩⟩

theorem fifteen {R : List (LinearClause V)} (ok : proper Φ) (same : uniform 3 Φ)
    (proof : Refutation Φ.toLinear R) : 15 ≤ R.length := by
  have := (floor ok same proof).1
  omega

theorem ordinary {R : CNF V} (ok : proper Φ) (same : uniform 3 Φ)
    (proof : Resolution.Refutation Φ R) : 15 ≤ R.length := by
  obtain ⟨L, p, h⟩ := proof.toLinear
  rw [← h]
  exact fifteen ok same p

#print axioms splitPrice
#print axioms splitCost
#print axioms mean
#print axioms lastCost
#print axioms cover
#print axioms floor
#print axioms fifteen
#print axioms ordinary
end Cores174
