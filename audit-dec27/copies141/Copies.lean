import TractableCSP.RankLogic.Codes
import TractableCSP.RankLogic.System
import TractableCSP.RankLogic.Isomorphisms

/- The two stages just before the final rank comparison in RankLogic.definable_test.
   The order on code coordinates supplied by Fin is irrelevant. -/
noncomputable section
namespace TractableCSP.RankLogic.Audit141
open Finset Function Classical

def lang : ConstraintLanguage Unit := ⟨0, Fin.elim0, fun i => Fin.elim0 i⟩

theorem tractable : Tractable lang := by
  refine ⟨2, fun _ => (), ?_, le_rfl, ?_⟩
  · intro i
    exact Fin.elim0 i
  · exact fun _ => ⟨fun _ => true, fun _ => false, rfl, rfl, fun _ _ => rfl⟩

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

def blank : Partial V Unit := fun _ => none

omit [Fintype V] [DecidableEq V] in
theorem actual_solution : HasSolution ([] : Instance lang V) :=
  ⟨fun _ => (), by simp⟩

theorem constant_weights (k : ℕ) :
    SolvesSystem k (partialSolutions k ([] : Instance lang V)) blank
      (fun _ => (1 : ZMod 2)) := by
  refine ⟨fun _ _ _ _ => ?_, fun y size out => ?_, rfl, fun y same other => ?_⟩
  · simp
  · exact (out ⟨size, by simp⟩).elim
  · apply (other _).elim
    funext v
    have h : v ∉ vars y := by rw [same]; simp [blank]
    simpa [blank] using h

abbrev Code (k : ℕ) (V : Type) := Fin (width k Unit) → V
abbrev Col (k : ℕ) (V : Type) := Bool × Code k V
abbrev Row (k : ℕ) (V : Type) := Kind × (Option (Fin (width k Unit)) → V)

def tuple (x : Code k V) : Small k V Unit := ⟨decode k Unit x, card_vars_decode x⟩
def place (x : Option (Fin (width k Unit)) → V) : Small k V Unit × V :=
  (tuple fun i => x (some i), x none)

def entryAt (Z : Set (Partial V Unit)) (e : Row k V) (u : Col k V) : Prop :=
  Occurs k Z blank (Prod.map id place e) (Prod.map id tuple u)
def rightAt (e : Row k V) : Prop := IsOne k blank (Prod.map id place e)

def Witness (Z : Set (Partial V Unit)) (w : Col k V → ZMod 2) : Prop :=
  ∀ e : Row k V, ∑ u, (if entryAt Z e u then w u else 0) = if rightAt e then 1 else 0

theorem decision [Nontrivial V] (Z : Set (Partial V Unit)) :
    (∃ w : Col k V → ZMod 2, Witness Z w) ↔ Extendable (ZMod 2) k Z blank := by
  have tuples : Surjective (tuple (V := V) (k := k)) :=
    fun y => (exists_code y.2).imp fun _ => Subtype.ext
  have places : Surjective (place (V := V) (k := k)) := fun (y, v) =>
    (tuples y).elim fun x code => ⟨(Option.elim · v x), Prod.ext code rfl⟩
  have size : #(vars (blank : Partial V Unit)) ≤ k := by simp [vars, blank]
  rw [extendable_iff_solvableMod _ size]
  exact solvableMod_repeat Nat.prime_two (surjective_id.prodMap places)
    (surjective_id.prodMap tuples) _ _

theorem feasible [Nontrivial V] (k : ℕ) :
    ∃ w : Col k V → ZMod 2, Witness (partialSolutions k ([] : Instance lang V)) w :=
  (decision _).2 ⟨_, constant_weights k⟩

def pair (a b : V) : Partial V Unit := assign (assign blank a ()) b ()

theorem needs_pair {Z : Set (Partial V Unit)} (hk : 2 ≤ k) {a b : V} (hab : a ≠ b)
    (ok : Extendable (ZMod 2) k Z blank) : pair a b ∈ Z := by
  obtain ⟨μ, h⟩ := ok
  have e : #(vars (blank : Partial V Unit)) < k := by
    have : 0 < k := by omega
    simpa [vars, blank] using this
  have room : #(vars (assign blank a ())) < k := by
    have s' : #(vars (assign blank a ())) = 1 := by rw [vars_assign]; simp [vars, blank]
    omega
  have first : μ (assign blank a ()) = 1 := by
    simpa [h.fixes.1] using h.marginal blank a e rfl
  have second : μ (pair a b) = 1 := by
    simpa [pair, first] using h.marginal (assign blank a ()) b room (by simp [assign, hab.symm, blank])
  by_contra out
  exact one_ne_zero (second.symm.trans (h.support _ (card_vars_assign room b ()) out))

def turn (e : V ≃ V) (u : Col k V) : Col k V := (u.1, e ∘ u.2)

omit [Fintype V] [DecidableEq V] in
theorem decoded_swap (e : V ≃ V) (x : Code k V) (v : V) :
    decode k Unit (e ∘ x) (e v) = decode k Unit x v := by
  simp only [decode, comp_apply, Equiv.apply_eq_iff_eq]

variable {a b : V} {e : V ≃ V}

omit [Fintype V] in
theorem pair_swap (ha : e a = b) (hb : e b = a) (v : V) : pair a b (e v) = pair a b v := by
  by_cases h : v = a
  · subst v
    rw [ha]
    simp [pair, assign, update_apply]
  by_cases h' : v = b
  · subst v
    rw [hb]
    simp [pair, assign, update_apply]
  have ne₁ : e v ≠ a := fun he => h' (e.injective (he.trans hb.symm))
  have ne₂ : e v ≠ b := fun he => h (e.injective (he.trans ha.symm))
  simp [pair, assign, h, h', ne₁, ne₂, blank]

omit [Fintype V] in
theorem same_pair (ha : e a = b) (hb : e b = a) (x : Code k V) :
    decode k Unit (e ∘ x) = pair a b ↔ decode k Unit x = pair a b := by
  constructor
  · intro h
    funext v
    rw [← decoded_swap e x v, h, pair_swap ha hb]
  · intro h
    funext v
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [decoded_swap, h, pair_swap ha hb]

theorem moved (hab : a ≠ b) (hb : e b = a) (u : Col k V)
    (h : decode k Unit u.2 = pair a b) : turn e u ≠ u := by
  have mem : b ∈ vars (decode k Unit u.2) := by rw [h]; simp [pair, vars_assign]
  obtain ⟨_, j, hj, _⟩ : ∃ c j, u.2 (entry j none) = b ∧ ¬ u.2 (entry j (some c)) = b := by
    simpa [vars, decode, pick] using mem
  intro he
  have same := congrFun (congrArg Prod.snd he) (entry (D := Unit) j none)
  exact hab (by simpa [turn, hj, hb] using same)

theorem pair_zero (hab : a ≠ b) (ha : e a = b) (hb : e b = a) (inv : Involutive e)
    {w : Col k V → ZMod 2}
    (symm : ∀ u : Col k V, decode k Unit u.2 = pair a b → w (turn e u) = w u) :
    ∑ u : Col k V, (if u.1 = true ∧ decode k Unit u.2 = pair a b then w u else 0) = 0 := by
  refine sum_involution (fun u _ => turn e u) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro u _
    have twice : ∀ t : ZMod 2, t + t = 0 := by decide
    by_cases h : decode k Unit u.2 = pair a b
    · rw [symm u h]
      simp only [turn, same_pair ha hb, twice]
    · simp [turn, same_pair ha hb, h]
  · intro u _ nz
    apply moved hab hb
    by_contra no
    exact nz (by simp [no])
  · intro u _
    exact Prod.ext rfl (funext fun i => inv _)

theorem drop_pair {Z : Set (Partial V Unit)} (hab : a ≠ b) (ha : e a = b) (hb : e b = a)
    (inv : Involutive e) {w : Col k V → ZMod 2}
    (symm : ∀ u : Col k V, decode k Unit u.2 = pair a b → w (turn e u) = w u)
    (ok : Witness Z w) : Witness (Z \ {pair a b}) w := by
  rintro ⟨kind, x⟩
  have old := ok (kind, x)
  cases kind
  case opposite => exact old
  case marginal => exact old
  case fix => exact old
  case support =>
    by_cases h : (place x).1.1 = pair a b
    · simpa [entryAt, rightAt, IsOne, Prod.map, id, Occurs, h, tuple] using
        pair_zero hab ha hb inv symm
    · rw [← old]
      refine Finset.sum_congr rfl fun u _ => ?_
      have same : entryAt (Z \ {pair a b}) (.support, x) u ↔ entryAt Z (.support, x) u := by
        simp [entryAt, Prod.map, id, Occurs, h]
      by_cases hu : entryAt Z (.support, x) u
      · rw [ite_eq_left (same.2 hu), ite_eq_left hu]
      · rw [ite_eq_right (mt same.1 hu), ite_eq_right hu]

theorem breaks_symmetry [Nontrivial V] (hk : 2 ≤ k) (hab : a ≠ b)
    (ha : e a = b) (hb : e b = a) (inv : Involutive e)
    {Z : Set (Partial V Unit)} {w : Col k V → ZMod 2} (ok : Witness Z w) :
    ¬ ∀ u : Col k V, decode k Unit u.2 = pair a b → w (turn e u) = w u := by
  intro symm
  have h := (decision _).1 ⟨w, drop_pair hab ha hb inv symm ok⟩
  exact (needs_pair hk hab h).2 rfl

theorem cannot_tie [Nontrivial V] (hk : 2 ≤ k) (hab : a ≠ b)
    {Z : Set (Partial V Unit)} {w : Col k V → ZMod 2} (ok : Witness Z w) :
    ¬ ∀ u v : Col k V, u.1 = v.1 → decode k Unit u.2 = decode k Unit v.2 → w u = w v := by
  intro tie
  refine breaks_symmetry hk hab (Equiv.swap_apply_left a b) (Equiv.swap_apply_right a b)
    (Equiv.swap_apply_self a b) ok (fun u hu => tie _ _ rfl ?_)
  exact (((same_pair (Equiv.swap_apply_left a b) (Equiv.swap_apply_right a b) u.2).2 hu).trans hu.symm)

omit [Fintype V] in
theorem target_fixed (k : ℕ) {a b c : V} (ha : c ≠ a) (hb : c ≠ b) :
    decode k Unit (fun _ => c) = blank ∧
      (Equiv.swap a b ∘ (fun _ : Fin (width k Unit) => c)) = (fun _ => c) := by
  refine ⟨?_, funext fun _ => Equiv.swap_apply_of_ne_of_ne ha hb⟩
  funext v
  simp [decode, blank, pick]

/-- Even if the formula is given extra variables as parameters, it cannot choose
    a solution when two names are unused. Parameters can include the target code. -/
theorem no_selection [Nontrivial V] {X : Type} (hk : 2 ≤ k) {a b : V} (hab : a ≠ b)
    (parameters : X → V) (free : ∀ i, parameters i ≠ a ∧ parameters i ≠ b)
    (φ : Bool → Formula lang.vocabulary (X ⊕ Fin (width k Unit)))
    {Z : Set (Partial V Unit)} {w : Col k V → ZMod 2} (ok : Witness Z w) :
    ¬ ∀ u : Col k V, w u = 1 ↔
      (φ u.1).Holds (structureOf ([] : Instance lang V)) (Sum.elim parameters u.2) := by
  intro reads
  apply breaks_symmetry hk hab (Equiv.swap_apply_left a b) (Equiv.swap_apply_right a b)
    (Equiv.swap_apply_self a b) ok
  intro u _
  have bit : ∀ x y : ZMod 2, (x = 1 ↔ y = 1) → x = y := by decide
  refine bit _ _ ((reads _).trans (Iff.trans ?_ (reads _).symm))
  have eq : Sum.elim parameters (turn (Equiv.swap a b) u).2 =
      Equiv.swap a b ∘ Sum.elim parameters u.2 := by
    funext i
    cases i with
    | inl i => exact (Equiv.swap_apply_of_ne_of_ne (free i).1 (free i).2).symm
    | inr j => rfl
  rw [eq]
  exact Formula.holds_iff_of_bijection (Equiv.swap a b) (φ u.1)
    (fun _ R => by cases R with | mk i => exact Fin.elim0 i) _

#print axioms tractable
#print axioms actual_solution
#print axioms constant_weights
#print axioms decision
#print axioms feasible
#print axioms needs_pair
#print axioms decoded_swap
#print axioms pair_swap
#print axioms same_pair
#print axioms moved
#print axioms pair_zero
#print axioms drop_pair
#print axioms breaks_symmetry
#print axioms cannot_tie
#print axioms target_fixed
#print axioms no_selection

end TractableCSP.RankLogic.Audit141
