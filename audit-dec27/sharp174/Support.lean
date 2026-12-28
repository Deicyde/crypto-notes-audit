import Std

namespace Sharp174
variable {V : Type} {P Q R : List (List V)} {xs ys A B C : List V}

def hits (p : V → Bool) (P : List (List V)) := (P.filter fun A => A.all p).length

/-- For a set of chosen names, the number of fully contained clauses
    can exceed the number of chosen labels only for the entire family. -/
def Balanced (P : List (List V)) (xs : List V) :=
  ∀ p : V → Bool, hits p P ≤ (xs.filter p).length + 1 ∧
    (hits p P < P.length → hits p P ≤ (xs.filter p).length)

theorem base : Balanced ([[]] : List (List V)) [] := by
  intro p
  change 1 ≤ 0+1 ∧ (1 < 1 → 1 ≤ 0)
  omega

def attach (u : V) (P : List (List V)) := P.map fun L => u::L

theorem mark (p : V → Bool) (u : V) (P : List (List V)) :
    hits p (attach u P) = if p u then hits p P else 0 := by
  induction P with
  | nil => simp [hits,attach]
  | cons A P ih =>
    unfold hits attach at *
    cases e : p u <;> cases f : A.all p <;> simp [e,f] at ih ⊢ <;> omega

theorem join_support (l : Balanced P xs) (r : Balanced Q ys) (u : V) :
    Balanced (attach u P ++ attach u Q) (u::(xs++ys)) := by
  intro p
  have eq : hits p (attach u P ++ attach u Q) = hits p (attach u P) + hits p (attach u Q) := by
    simp [hits]
  rw [eq,mark,mark]
  have left := l p
  have right := r p
  have a : hits p P ≤ P.length := List.length_filter_le _ _
  have b : hits p Q ≤ Q.length := List.length_filter_le _ _
  cases e : p u <;> simp [attach,e] <;> omega

theorem hits_cons (p : V → Bool) (A : List V) (P : List (List V)) :
    hits p (A::P) = (if A.all p then 1 else 0) + hits p P := by
  cases h : A.all p <;> simp [hits,h,Nat.add_comm]

theorem hits_append (p : V → Bool) (P Q : List (List V)) :
    hits p (P++Q) = hits p P + hits p Q := by simp [hits]

/-- Any nonempty proper subfamily touches more variables than clauses.
    The names in xs are listed once each in our application. -/
def Strict (P : List (List V)) (xs : List V) :=
  ∀ p : V → Bool, hits p P ≤ (xs.filter p).length ∧
    (0 < hits p P → hits p P < P.length → hits p P < (xs.filter p).length)

theorem add_common (old : Balanced P xs) (x : V) :
    Strict (attach x P) (x::xs) := by
  intro p
  rw [mark]
  have a := old p
  cases e : p x <;> simp [attach,e] <;> omega

theorem active {p : V → Bool} (meet : ∃ u ∈ A, u ∈ xs) (yes : A.all p = true) :
    0 < (xs.filter p).length := by
  obtain ⟨u,hA,hx⟩ := meet
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,List.all_eq_true.mp yes u hA⟩)

private theorem split_count (s l n : Nat) (a b c z : Bool)
    (old : s + (if a then 1 else 0) ≤ n ∧
      (0 < s + (if a then 1 else 0) → s + (if a then 1 else 0) < l + 1 →
        s + (if a then 1 else 0) < n))
    (both : b = true → c = true → a = true)
    (left : b = true → 0 < n) (right : c = true → 0 < n) (few : s ≤ l) :
    let r := s + (if z && b then 1 else 0) + (if z && c then 1 else 0)
    let m := n + (if z then 1 else 0)
    r ≤ m ∧ (0 < r → r < l+2 → r < m) := by
  cases z <;> cases a <;> cases b <;> cases c <;> simp_all <;> omega

/-- Replace one clause by two clauses sharing a fresh label. Both touch
    at least one old name. Between them they keep every old literal's name.
    They may also mention other old names. -/
theorem split (old : Strict (P++A::R) xs) (keep : A ⊆ B++C) (z : V)
    (left : ∃ u ∈ B, u ∈ xs) (right : ∃ u ∈ C, u ∈ xs) :
    Strict (P++(z::B)::(z::C)::R) (z::xs) := by
  intro p
  have h := old p
  have both : B.all p = true → C.all p = true → A.all p = true := by
    intro b c
    apply List.all_eq_true.mpr
    intro u hu
    rcases List.mem_append.mp (keep hu) with hb | hc
    · exact List.all_eq_true.mp b u hb
    · exact List.all_eq_true.mp c u hc
  rw [hits_append,hits_cons] at h
  simp only [List.length_append,List.length_cons] at h
  have small : hits p P + hits p R ≤ P.length + R.length :=
    Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)
  have est := split_count (hits p P + hits p R) (P.length + R.length)
    (xs.filter p).length (A.all p) (B.all p) (C.all p) (p z) (by omega)
    both (active left) (active right) small
  have plus : ((z::xs).filter p).length = (xs.filter p).length + (if p z then 1 else 0) := by
    cases e : p z <;> simp [e]
  rw [hits_append,hits_cons,hits_cons,plus]
  simp only [List.length_append,List.length_cons,List.all_cons]
  by_cases hb : (p z && B.all p) = true <;> by_cases hc : (p z && C.all p) = true <;>
    simp only [hb,hc,ite_true] at est ⊢ <;> omega

#print axioms base
#print axioms mark
#print axioms join_support
#print axioms hits_cons
#print axioms hits_append
#print axioms add_common
#print axioms active
#print axioms split
end Sharp174
