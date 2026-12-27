import Std

/-! Two unate functions on at least 3k variables have a common k-dimensional
constant subcube. The finite ground set is a list of distinct variables.
Coordinates outside the list keep any prescribed assignment. -/
namespace Freeze
variable {α : Type}
abbrev Point (α : Type) := α → Bool
abbrev Fn (α : Type) := Point α → Bool

def Fixes (x y : Point α) (free : List α) : Prop :=
  ∀ i, i ∉ free → y i = x i

def Stable (f : Fn α) (x : Point α) (free : List α) : Prop :=
  ∀ y, Fixes x y free → f y = f x

-- Flipping any subset of coordinates toward the preferred signs preserves
-- true. Flipping away from them preserves false.
def Unate (f : Fn α) (sign : Point α) : Prop :=
  ∀ x y, (∀ i, y i ≠ x i → (y i == sign i) = f x) → f y = f x

variable {f g : Fn α} {p q x y : Point α} {V R S : List α} {k : Nat}

theorem sub (h : Stable f x V) (inside : ∀ i ∈ S, i ∈ V) (agree : Fixes x y V) :
    Stable f y S := by
  intro z hz
  rw [h y agree]
  exact h z fun i hi => (hz i fun hs => hi (inside i hs)).trans (agree i hi)

theorem flip_value : ∀ a b p : Bool, a ≠ b → (a == p) = !(b == p) := by decide

theorem one (hf : Unate f p) (v : V.Nodup) (size : 2*k ≤ V.length) (base : Point α) :
    ∃ x S, S.Nodup ∧ k ≤ S.length ∧ (∀ i ∈ S, i ∈ V) ∧ Fixes base x V ∧ Stable f x S := by
  classical
  let A := V.take k
  let B := V.drop k
  have join : A ++ B = V := List.take_append_drop k V
  have dis : ∀ i ∈ A, i ∈ B → False := by
    have clean : (A ++ B).Nodup := join.symm ▸ v
    exact fun i hi h => (List.nodup_append.mp clean).2.2 i hi i h rfl
  let x : Point α := fun i => if i ∈ A then p i else if i ∈ B then !(p i) else base i
  have inclA : ∀ i ∈ A, i ∈ V := fun i hi => List.mem_of_mem_take hi
  have inclB : ∀ i ∈ B, i ∈ V := fun i hi => List.mem_of_mem_drop hi
  have hx : Fixes base x V := by
    intro i hi
    simp [x, show i ∉ A from fun h => hi (inclA i h), show i ∉ B from fun h => hi (inclB i h)]
  cases e : f x with
  | false =>
    refine ⟨x,A,v.take,by simp [A]; omega,inclA,hx,?_⟩
    intro y hy
    apply hf
    intro i diff
    have h : i ∈ A := Classical.byContradiction fun h => diff (hy i h)
    have a : x i = p i := by simp [x,h]
    rw [e, flip_value _ _ _ diff, a]
    simp
  | true =>
    refine ⟨x,B,v.drop,by simp [B]; omega,inclB,hx,?_⟩
    intro y hy
    apply hf
    intro i diff
    have h : i ∈ B := Classical.byContradiction fun h => diff (hy i h)
    have a : x i = !(p i) := by simp [x,h, show i ∉ A from fun ha => dis i ha h]
    rw [e, flip_value _ _ _ diff, a]
    cases p i <;> rfl

-- If x points in one direction on A, keeping A fixed forces that output
-- unless f is already constant on an A-dimensional subcube.
def Easy (f : Fn α) (V : List α) (k : Nat) : Prop :=
  ∃ x S, S.Nodup ∧ 2*k ≤ S.length ∧ (∀ i ∈ S, i ∈ V) ∧ Stable f x S

theorem forced (hf : Unate f p) (hard : ¬ Easy f V k)
    (clean : S.Nodup) (large : 2*k ≤ S.length) (inside : ∀ i ∈ S, i ∈ V)
    (b : Bool) (all : ∀ i ∈ S, (x i == p i) = b) : f x = b := by
  classical
  by_cases eq : f x = b
  · exact eq
  exact False.elim (hard ⟨x,S,clean,large,inside,by
    intro y hy
    apply hf
    intro i diff
    have h : i ∈ S := Classical.byContradiction fun h => diff (hy i h)
    rw [flip_value _ _ _ diff, all i h]
    exact (show ∀ v w : Bool, v ≠ w → (!w) = v by decide) _ _ eq⟩)

theorem easy_pair (hg : Unate g q) (easy : Easy f V k) :
    ∃ y S, S.Nodup ∧ k ≤ S.length ∧ (∀ i ∈ S, i ∈ V) ∧ Stable f y S ∧ Stable g y S := by
  obtain ⟨x,R,hr,large,inside,h⟩ := easy
  obtain ⟨y,S,hs,n,subS,agree,ok⟩ := one hg hr large x
  exact ⟨y,S,hs,n,fun i hi => inside i (subS i hi),sub h subS agree,ok⟩

theorem sum_filter (c : α → Bool) (l : List α) :
    (l.filter c).length + (l.filter (fun i => !(c i))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : c a <;> simp [List.filter,h] <;> omega

theorem pair (hf : Unate f p) (hg : Unate g q) (v : V.Nodup) (size : 3*k ≤ V.length) :
    ∃ y S, S.Nodup ∧ k ≤ S.length ∧ (∀ i ∈ S, i ∈ V) ∧ Stable f y S ∧ Stable g y S := by
  classical
  by_cases ef : Easy f V k
  · exact easy_pair hg ef
  by_cases eg : Easy g V k
  · obtain ⟨y,S,h,n,i,g',f'⟩ := easy_pair hf eg
    exact ⟨y,S,h,n,i,f',g'⟩
  let good := fun i => (p i == q i) == g p
  let A := V.filter good
  let B := V.filter fun i => !(good i)
  have clean : (A ++ B).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨v.filter _, v.filter _, ?_⟩
    intro i hi j hj eq
    subst j
    have pos := (List.mem_filter.mp hi).2
    have neg := (List.mem_filter.mp hj).2
    simp [pos] at neg
  have inside : ∀ i ∈ A ++ B, i ∈ V := by
    intro i hi
    rcases List.mem_append.mp hi with h|h <;> exact (List.mem_filter.mp h).1
  have total : (A ++ B).length = V.length := by
    rw [List.length_append]
    exact sum_filter good V
  let R := (A ++ B).take (2*k)
  let S := (A ++ B).drop (2*k)
  have nr : 2*k ≤ R.length := by simp [R,total]; omega
  have inR : ∀ i ∈ R, i ∈ V := fun i h => inside i (List.mem_of_mem_take h)
  have joint : (R ++ S).Nodup := by simp [R,S,List.take_append_drop,clean]
  have dis : ∀ i ∈ R, i ∉ S := fun i h => fun m => (List.nodup_append.mp joint).2.2 i h i m rfl
  refine ⟨p,S,clean.drop,by simp [S,total]; omega,fun i h => inside i (List.mem_of_mem_drop h),?_,?_⟩
  · have ok (x : Point α) (hx : Fixes p x S) : f x = true := by
      apply forced hf ef clean.take nr inR
      intro i hi
      simp [hx i (dis i hi)]
    intro y hy
    exact (ok y hy).trans (ok p (fun _ _ => rfl)).symm
  · intro y hy
    by_cases many : 2*k ≤ A.length
    · apply forced hg eg clean.take nr inR
      intro i hi
      have ar : R = A.take (2*k) := List.take_append_of_le_length many
      have sublist : i ∈ A.take (2*k) := by rw [← ar]; exact hi
      have mem : i ∈ A := List.mem_of_mem_take sublist
      rw [hy i (dis i hi)]
      exact beq_iff_eq.mp (List.mem_filter.mp mem).2
    · apply hg
      intro i diff
      have mem : i ∈ S := Classical.byContradiction fun h => diff (hy i h)
      have rem : S = B.drop (2*k-A.length) := by
        unfold S
        rw [List.drop_append, List.drop_eq_nil_of_le (show A.length ≤ 2*k by omega)]
        rfl
      have rest : i ∈ B.drop (2*k-A.length) := by rw [← rem]; exact mem
      have neg := (List.mem_filter.mp (show i ∈ B from List.mem_of_mem_drop rest)).2
      rw [flip_value _ _ _ diff]
      exact (show ∀ u v : Bool, (!(u == v)) = true → (!u) = v by decide) _ _ neg

#print axioms one
#print axioms forced
#print axioms pair
end Freeze
