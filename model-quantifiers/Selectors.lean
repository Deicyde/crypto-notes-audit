import Std

/-!
An independent finite-state argument for Note 166. The hypotheses are the three
tests obtained by words for the diagonal selector matrices. No Mathlib or
upstream project files are imported. Silent transitions are allowed.
-/
namespace SelectorAudit

variable {h s : Nat} {α : Type}

theorem size_le (f : Fin h → Fin s) (hf : Function.Injective f) : h ≤ s := by
  induction h generalizing s with
  | zero => omega
  | succ h ih =>
    cases s with
    | zero => exact Fin.elim0 (f 0)
    | succ s =>
      have avoid (i : Fin h) : (f i.succ).val ≠ (f 0).val := by
        intro same
        have eq := hf (Fin.ext same)
        exact Fin.succ_ne_zero i eq
      let g : Fin h → Fin s := fun i =>
        ⟨if (f i.succ).val < (f 0).val then (f i.succ).val else (f i.succ).val - 1,
          by have := avoid i; split <;> omega⟩
      have inj : Function.Injective g := by
        intro i j eq
        have same := congrArg Fin.val eq
        change (if (f i.succ).val < (f 0).val then (f i.succ).val else (f i.succ).val - 1)
          = (if (f j.succ).val < (f 0).val then (f j.succ).val else (f j.succ).val - 1) at same
        have ai := avoid i
        have aj := avoid j
        have e := hf (show f i.succ = f j.succ by apply Fin.ext; split at same <;> split at same <;> omega)
        exact Fin.succ_inj.mp e
      exact Nat.succ_le_succ (ih g inj)

theorem onto_of_size_le (f : Fin h → Fin s) (hf : Function.Injective f) (small : s ≤ h) :
    Function.Surjective f := by
  intro y
  apply Classical.byContradiction; intro missing
  let g : Fin (h + 1) → Fin s := Fin.cases y f
  have inj : Function.Injective g := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [g, Fin.cases_zero, Fin.cases_succ]
    · exact fun _ => True.intro
    · exact fun e => False.elim (missing ⟨_, e.symm⟩)
    · exact fun e => False.elim (missing ⟨_, e⟩)
    · exact fun e => congrArg Fin.succ (hf e)
  have := size_le g inj
  omega

structure Machine (α : Type) (s : Nat) where
  initial : Fin s → Prop
  final : Fin s → Prop
  silent : Fin s → Fin s → Prop
  step : α → Fin s → Fin s → Prop

namespace Machine

variable (M : Machine α s)

inductive Path : Fin s → List α → Fin s → Prop
  | done (p : Fin s) : Path p [] p
  | eps {p q r w} : M.silent p q → Path q w r → Path p w r
  | read {p q r w a} : M.step a p q → Path q w r → Path p (a :: w) r

def accepts (w : List α) := ∃ p r, M.initial p ∧ M.Path p w r ∧ M.final r

def left (w : List α) (q : Fin s) := ∃ p, M.initial p ∧ M.Path p w q

def right (w : List α) (q : Fin s) := ∃ r, M.Path q w r ∧ M.final r

variable {M}

theorem Path.join {p q r x y} (a : M.Path p x q) (b : M.Path q y r) : M.Path p (x ++ y) r := by
  induction a with
  | done => exact b
  | eps e _ ih => exact .eps e (ih b)
  | read e _ ih => exact .read e (ih b)

theorem Path.cut {p r w} (a : M.Path p w r) :
    ∀ x y, w = x ++ y → ∃ q, M.Path p x q ∧ M.Path q y r := by
  induction a with
  | done p =>
    intro x y e
    cases x with
    | nil => simp at e; subst y; exact ⟨p, .done _, .done _⟩
    | cons => simp at e
  | eps e _ ih =>
    intro x y eq
    obtain ⟨q, a, b⟩ := ih x y eq
    exact ⟨q, .eps e a, b⟩
  | read e tail ih =>
    intro x y eq
    cases x with
    | nil => simp only [List.nil_append] at eq; subst y; exact ⟨_, .done _, .read e tail⟩
    | cons a x =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, eq⟩ := eq
      obtain ⟨q, left, right⟩ := ih x y eq
      exact ⟨q, .read e left, right⟩

theorem cut_accepts {x y} : M.accepts (x ++ y) ↔ ∃ q, M.left x q ∧ M.right y q := by
  constructor
  · rintro ⟨p, r, i, a, f⟩
    obtain ⟨q, l, t⟩ := a.cut x y rfl
    exact ⟨q, ⟨p, i, l⟩, r, t, f⟩
  · rintro ⟨q, ⟨p, i, l⟩, r, t, f⟩
    exact ⟨p, r, i, l.join t, f⟩

theorem Path.only_silent {p r w} (path : M.Path p w r) (trivial : ∀ u v, M.silent u v → u = v)
    (empty : w = []) : p = r := by
  induction path with
  | done => rfl
  | eps e _ ih => exact (trivial _ _ e).trans (ih empty)
  | read => cases empty

theorem Path.one {p r w a} (path : M.Path p w r) (trivial : ∀ u v, M.silent u v → u = v)
    (single : w = [a]) : M.step a p r := by
  induction path with
  | done => cases single
  | eps e _ ih => rw [trivial _ _ e]; exact ih single
  | read e tail =>
    obtain ⟨rfl, empty⟩ := List.cons.inj single
    rw [← tail.only_silent trivial empty]
    exact e

end Machine

/-- What the language says on the three forms of selector words. -/
structure Tests (M : Machine α s) (t : Fin h → List α) (A : α → Fin h → Fin h → Prop) : Prop where
  live : ∀ i, M.accepts (t i)
  pair : ∀ i j, M.accepts (t i ++ t j) ↔ i = j
  edge : ∀ i j a, M.accepts (t i ++ [a] ++ t j) ↔ A a i j

variable {M : Machine α s} {t : Fin h → List α} {A : α → Fin h → Fin h → Prop}

theorem Tests.witnesses (tests : Tests M t A) :
    ∃ q : Fin h → Fin s, Function.Injective q ∧ ∀ i, M.left (t i) (q i) ∧ M.right (t i) (q i) := by
  have wit (i : Fin h) := Machine.cut_accepts.mp ((tests.pair i i).mpr rfl)
  let q := fun i => Classical.choose (wit i)
  have both (i : Fin h) : M.left (t i) (q i) ∧ M.right (t i) (q i) := Classical.choose_spec (wit i)
  refine ⟨q, ?_, both⟩
  intro i j e
  exact (tests.pair i j).mp (Machine.cut_accepts.mpr ⟨q j, e ▸ (both i).1, (both j).2⟩)

theorem Tests.size (tests : Tests M t A) : h ≤ s := by
  obtain ⟨q, inj, _⟩ := tests.witnesses
  exact size_le q inj

/-- With no extra states, the initial states, final states, and every transition are forced.
The only optional silent transitions are self-loops. -/
theorem Tests.rigid (tests : Tests M t A) (small : s ≤ h) :
    ∃ q : Fin h → Fin s, Function.Injective q ∧ Function.Surjective q ∧
      (∀ u, M.initial u) ∧ (∀ u, M.final u) ∧ (∀ u v, M.silent u v → u = v) ∧
      (∀ a i j, M.step a (q i) (q j) ↔ A a i j) := by
  obtain ⟨q, inj, both⟩ := tests.witnesses
  have onto := onto_of_size_le q inj small
  have left (i : Fin h) (u : Fin s) (p : M.left (t i) u) : u = q i := by
    obtain ⟨j, rfl⟩ := onto u
    have e := (tests.pair i j).mp (Machine.cut_accepts.mpr ⟨q j, p, (both j).2⟩)
    exact congrArg q e.symm
  have right (i : Fin h) (u : Fin s) (p : M.right (t i) u) : u = q i := by
    obtain ⟨j, rfl⟩ := onto u
    have e := (tests.pair j i).mp (Machine.cut_accepts.mpr ⟨q j, (both j).1, p⟩)
    exact congrArg q e
  have trivial (u v : Fin s) (e : M.silent u v) : u = v := by
    obtain ⟨i, rfl⟩ := onto v
    obtain ⟨r, path, f⟩ := (both i).2
    exact right i u ⟨r, .eps e path, f⟩
  refine ⟨q, inj, onto, ?_, ?_, trivial, ?_⟩
  · intro u
    obtain ⟨i, rfl⟩ := onto u
    obtain ⟨p, r, init, path, final⟩ := tests.live i
    exact (right i p ⟨r, path, final⟩) ▸ init
  · intro u
    obtain ⟨i, rfl⟩ := onto u
    obtain ⟨p, r, init, path, final⟩ := tests.live i
    exact (left i r ⟨p, init, path⟩) ▸ final
  intro a i j
  rw [← tests.edge]
  constructor
  · intro step
    obtain ⟨p, init, path⟩ := (both i).1
    exact Machine.cut_accepts.mpr ⟨q j, ⟨p, init, path.join (.read step (.done _))⟩, (both j).2⟩
  · intro accept
    obtain ⟨v, ⟨p, init, path⟩, fin⟩ := Machine.cut_accepts.mp accept
    obtain ⟨u, l, mid⟩ := path.cut (t i) [a] rfl
    rw [← left i u ⟨p, init, l⟩, ← right j v fin]
    exact mid.one trivial rfl

theorem Tests.single_start (tests : Tests M t A) (hh : 2 ≤ h)
    (one : ∀ u v, M.initial u → M.initial v → u = v) : h + 1 ≤ s := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨q, inj, _, all, _⟩ := tests.rigid (by omega)
  let i : Fin h := ⟨0, by omega⟩
  let j : Fin h := ⟨1, by omega⟩
  have same := congrArg Fin.val (inj (one (q i) (q j) (all _) (all _)))
  exact Nat.zero_ne_one same

#print axioms Tests.size
#print axioms Tests.rigid
#print axioms Tests.single_start
end SelectorAudit

namespace SelectorAudit

variable {h s : Nat} {α : Type}

/-- Boolean matrix product, with an existential choice of each intermediate lane. -/
def product (A : α → Fin h → Fin h → Prop) : List α → Fin h → Fin h → Prop
  | [], u, v => u = v
  | a :: w, u, v => ∃ z, A a u z ∧ product A w z v

theorem product_append (A : α → Fin h → Fin h → Prop) (x y : List α) (u v : Fin h) :
    product A (x ++ y) u v ↔ ∃ z, product A x u z ∧ product A y z v := by
  induction x generalizing u with
  | nil => simp [product]
  | cons a x ih =>
    simp only [List.cons_append, product, ih]
    constructor
    · rintro ⟨k, uk, z, kz, zv⟩
      exact ⟨z, ⟨k, uk, kz⟩, zv⟩
    · rintro ⟨z, ⟨k, uk, kz⟩, zv⟩
      exact ⟨k, uk, z, kz, zv⟩

/-- Agreement on nonempty words suffices. The selectors are assumed to have
Boolean product E_ii. Their existence is upstream's diagonal-matrix lemma. -/
theorem of_liveness (M : Machine α s) (A : α → Fin h → Fin h → Prop) (t : Fin h → List α)
    (diag : ∀ i u v, product A (t i) u v ↔ u = i ∧ v = i) (nonempty : ∀ i, t i ≠ [])
    (correct : ∀ w, w ≠ [] → (M.accepts w ↔ ∃ u v, product A w u v)) :
    Tests M t A := by
  constructor
  · intro i
    exact (correct _ (nonempty i)).mpr ⟨i, i, (diag i _ _).mpr ⟨rfl, rfl⟩⟩
  · intro i j
    rw [correct _ (by simp [nonempty])]
    simp only [product_append, diag]
    constructor
    · rintro ⟨u, v, z, ⟨-, a⟩, b, -⟩
      exact a.symm.trans b
    · rintro rfl
      exact ⟨i, i, i, ⟨rfl, rfl⟩, rfl, rfl⟩
  · intro i j a
    rw [correct _ (by simp)]
    simp only [product_append, diag, product]
    constructor
    · rintro ⟨u, v, z, ⟨k, ⟨-, rfl⟩, l, e, rfl⟩, rfl, -⟩
      exact e
    · intro e
      exact ⟨i, j, j, ⟨i, ⟨rfl, rfl⟩, j, e, rfl⟩, rfl, rfl⟩

#print axioms of_liveness

end SelectorAudit
