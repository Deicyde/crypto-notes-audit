import Std

/-! A query returns the whole image of a point. No bound on the work
between queries. The depth bound holds even on unpromised inputs. -/
namespace Families168

variable {A : Type}

/-- A duplicate-free enumeration of the finite set. -/
def Enumerated (A : Type) : Prop :=
  ∃ l : List A, l.Nodup ∧ ∀ a : A, a ∈ l

theorem distinct_images {B : Type} {f : A → B} {l : List A}
    (inj : Function.Injective f) (nd : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (inj eq)) nd)

theorem hits (enum : Enumerated A) {f : A → A}
    (inj : Function.Injective f) (goal : A) : ∃ x, f x = goal := by
  obtain ⟨l,nd,all⟩ := enum
  have mem : goal ∈ l.map f := by
    apply Classical.byContradiction; intro absent
    have bigger := List.nodup_cons.mpr ⟨absent,distinct_images inj nd⟩
    have h := bigger.length_le_of_subset (l₂ := l) (fun {a} _ => all a)
    simp at h; omega
  obtain ⟨x,_,eq⟩ := List.mem_map.mp mem
  exact ⟨x,eq⟩

section
variable [DecidableEq A]

def bucket (L : List (A → A)) (x a : A) := L.filter fun f => decide (f x = a)

theorem in_bucket {L : List (A → A)} {x a : A} {f : A → A} :
    f ∈ bucket L x a ↔ f ∈ L ∧ f x = a := by simp [bucket]

/-- Distinct inputs cannot both receive the same answer from a strict
majority. Count even if the list includes repeated maps. -/
theorem disjoint_counts (L : List (A → A)) (inj : ∀ f ∈ L, Function.Injective f)
    {x y : A} (ne : x ≠ y) (a : A) :
    (bucket L x a).length + (bucket L y a).length ≤ L.length := by
  induction L with
  | nil => simp [bucket]
  | cons f L ih =>
    have bound := ih (fun g h => inj g (List.mem_cons_of_mem _ h))
    have one : f x = a → f y ≠ a := fun e h => ne (inj f List.mem_cons_self (e.trans h.symm))
    unfold bucket at *
    by_cases hx : f x = a
    · simp [hx, one hx]; omega
    · by_cases hy : f y = a <;> simp [hx, hy] <;> omega

/-- For the selected query, every nonterminal answer halves the list. -/
theorem splitting_query (enum : Enumerated A) (goal : A) (L : List (A → A))
    (inj : ∀ f ∈ L, Function.Injective f) :
    ∃ x, ∀ a, a ≠ goal → 2 * (bucket L x a).length ≤ L.length := by
  apply Classical.byContradiction; intro no
  have heavy (x : A) : ∃ a, a ≠ goal ∧ L.length < 2 * (bucket L x a).length := by
    apply Classical.byContradiction; intro none
    exact no ⟨x, fun a ne => Nat.le_of_not_lt (fun lt => none ⟨a,ne,lt⟩)⟩
  let g (x : A) := Classical.choose (heavy x)
  have h (x : A) : g x ≠ goal ∧ L.length < 2 * (bucket L x (g x)).length :=
    Classical.choose_spec (heavy x)
  have one : Function.Injective g := by
    intro x y eq
    apply Classical.byContradiction; intro ne
    have b := disjoint_counts L inj ne (g y)
    have hx := (h x).2
    rw [eq] at hx
    have hy := (h y).2
    omega
  obtain ⟨x,e⟩ := hits enum one goal
  exact (h x).1 e

end

inductive Tree (A : Type)
  | done (x : A)
  | ask (x : A) (next : A → Tree A)

def run (f : A → A) : Tree A → A
  | .done x => x
  | .ask x next => run f (next (f x))

/-- Universal bound on every branch, including inconsistent answers. -/
def Within : Tree A → Nat → Prop
  | .done _, _ => True
  | .ask _ _, 0 => False
  | .ask _ next, q+1 => ∀ a, Within (next a) q

/-- A list of up to 2^(q+1)-1 permutations requires at most q queries
to invert at any specified target. The empty list is harmless. -/
theorem search_below (enum : Enumerated A) (goal : A) (q : Nat)
    (L : List (A → A)) (inj : ∀ f ∈ L, Function.Injective f)
    (small : L.length < 2^(q+1)) :
    ∃ t : Tree A, Within t q ∧ ∀ f ∈ L, f (run f t) = goal := by
  classical
  induction q generalizing L with
  | zero =>
    cases L with
    | nil => exact ⟨.done goal, trivial, by simp⟩
    | cons f L =>
      obtain ⟨x,eq⟩ := hits enum (inj f List.mem_cons_self) goal
      have z : L.length = 0 := by simp at small; omega
      rw [List.eq_nil_of_length_eq_zero z]
      exact ⟨.done x, trivial, by simpa [run]⟩
  | succ q ih =>
    obtain ⟨x,split⟩ := splitting_query enum goal L inj
    have child (a : A) : ∃ t : Tree A, Within t q ∧ ∀ f ∈ bucket L x a, f (run f t) = goal := by
      by_cases win : a = goal
      · exact ⟨.done x, trivial, fun _ h => (in_bucket.mp h).2.trans win⟩
      have bound := split a win
      rw [Nat.pow_succ] at small
      exact ih (bucket L x a) (fun f hf => inj f (in_bucket.mp hf).1) (by omega)
    refine ⟨.ask x (fun a => Classical.choose (child a)), ?_, ?_⟩
    · exact fun a => (Classical.choose_spec (child a)).1
    · exact fun f hf => (Classical.choose_spec (child (f x))).2 f (in_bucket.mpr ⟨hf,rfl⟩)

theorem logarithmic (enum : Enumerated A) (goal : A) (L : List (A → A))
    (inj : ∀ f ∈ L, Function.Injective f) :
    ∃ t : Tree A, Within t L.length.log2 ∧ ∀ f ∈ L, f (run f t) = goal :=
  search_below enum goal _ L inj Nat.lt_log2_self

#print axioms distinct_images
#print axioms hits
#print axioms in_bucket
#print axioms disjoint_counts
#print axioms splitting_query
#print axioms search_below
#print axioms logarithmic

end Families168
