import Std

namespace Advice164
variable {F G : Type}

def pairs (xs : List F) (ys : List G) :=
  xs.flatMap (fun x => ys.map fun y => (x,y))

theorem pairs_length (xs : List F) (ys : List G) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
    omega

theorem pairs_mem (xs : List F) (ys : List G) (x : F) (y : G) :
    (x,y) ∈ pairs xs ys ↔ x ∈ xs ∧ y ∈ ys := by simp [pairs]

theorem nodup_map_on {xs : List F} (nd : xs.Nodup) (f : F → G)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun {x y} hx hy ne eq => ne (inj x hx y hy eq)) nd)

theorem pairs_nodup {xs : List F} {ys : List G} (nd : xs.Nodup) (ne : ys.Nodup) :
    (pairs xs ys).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    change ((ys.map fun y => (x,y)) ++ pairs xs ys).Nodup
    refine List.nodup_append.mpr ⟨nodup_map_on ne _ (by simp), ih rest, ?_⟩
    rintro _ hm _ hp rfl
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hm
    exact fresh ((pairs_mem xs ys x y).mp hp).1

/-- Any map from more than |F| ordered pairs into F repeats a value. -/
theorem collision {xs all : List F} (nd : xs.Nodup) (complete : ∀ x, x ∈ all)
    (many : all.length < xs.length * xs.length) (f : F → F → F) :
    ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs, ∃ e ∈ xs, (a,b) ≠ (c,e) ∧ f a b = f c e := by
  apply Classical.byContradiction
  intro absent
  have inj : ∀ p ∈ pairs xs xs, ∀ q ∈ pairs xs xs,
      f p.1 p.2 = f q.1 q.2 → p = q := by
    rintro ⟨a,b⟩ hp ⟨c,e⟩ hq eq
    have hab := (pairs_mem xs xs a b).mp hp
    have hce := (pairs_mem xs xs c e).mp hq
    exact Classical.byContradiction fun ne =>
      absent ⟨a,hab.1,b,hab.2,c,hce.1,e,hce.2,ne,eq⟩
  have unique := nodup_map_on (pairs_nodup nd nd) (fun p => f p.1 p.2) inj
  have bound := unique.length_le_of_subset (l₂ := all) (fun {x} _ => complete x)
  rw [List.length_map,pairs_length] at bound
  omega

theorem onto_of_inj {all : List F} (nd : all.Nodup) (complete : ∀ x, x ∈ all)
    {g : F → F} (inj : ∀ x y, g x = g y → x = y) : ∀ z, ∃ x, g x = z := by
  intro z
  apply Classical.byContradiction
  intro none
  have fresh : z ∉ all.map g := by
    intro hz
    obtain ⟨x, _, hm⟩ := List.mem_map.mp hz
    exact none ⟨x,hm⟩
  have unique := List.nodup_cons.mpr ⟨fresh,nodup_map_on nd g (fun x _ y _ => inj x y)⟩
  have bound := unique.length_le_of_subset (l₂ := all) (fun {x} _ => complete x)
  simp at bound
  omega

variable [Add F] [Mul F] [Div F] [OfNat F 0] [OfNat F 1]

/-- The elementary characteristic-two identities used below. -/
structure ScalarRules (F : Type) [Add F] [Mul F] [Div F] [OfNat F 0] where
  cancel : ∀ a c t : F, a + t = c + t → a = c
  cross : ∀ a b c e : F, a + b = c + e → a + c = b + e
  dist : ∀ z b e : F, z * b + z * e = z * (b + e)
  ratio : ∀ z b e : F, b ≠ e → z * (b + e) / (b + e) = z

/-- Costs are ranks of A M_x - M_y A. The assumptions state the
    elementary rank inequalities, not any classification of A. -/
structure RankRules (d : F → F → Nat) (n : Nat) : Prop where
  z : d 0 0 = 0
  o : d 1 1 = 0
  add : ∀ x y u v, d (x+u) (y+v) ≤ d x y + d u v
  mul : ∀ x y u v, d (x*u) (y*v) ≤ d x y + d u v
  divide : ∀ x y b e b' e', b ≠ e → b' ≠ e' →
    d (x/(b+e)) (y/(b'+e')) ≤ d x y + d (b+e) (b'+e')
  left : ∀ x y v, y ≠ v → n ≤ d x y + d x v
  right : ∀ x y u, x ≠ u → n ≤ d x y + d u y

variable {d : F → F → Nat} {n r : Nat}

theorem extend_match (law : ScalarRules F) (rank : RankRules d n)
    {xs all : List F} (nd : xs.Nodup) (complete : ∀ x, x ∈ all)
    (many : all.length < xs.length * xs.length) (thin : 12*r < n)
    (g : F → F) (good : ∀ x ∈ xs, d x (g x) ≤ r) :
    ∀ z, ∃ y, d z y ≤ 4*r := by
  intro z
  obtain ⟨a,ha,b,hb,c,hc,e,he,ne,eq⟩ := collision nd complete many (fun u v => u + z*v)
  have diff : b ≠ e := by
    intro h
    subst e
    exact ne (by rw [law.cancel _ _ _ eq])
  have gdiff : g b ≠ g e := by
    intro h
    have l := rank.right b (g b) e diff
    have h₁ := good b hb
    have h₂ := good e he
    rw [h] at l h₁
    omega
  have val : (a+c)/(b+e) = z := by
    rw [law.cross _ _ _ _ eq,law.dist,law.ratio _ _ _ diff]
  refine ⟨(g a+g c)/(g b+g e),?_⟩
  rw [← val]
  have cost := rank.divide (a+c) (g a+g c) b e (g b) (g e) diff gdiff
  have upper := rank.add a (g a) c (g c)
  have lower := rank.add b (g b) e (g e)
  have := good a ha
  have := good b hb
  have := good c hc
  have := good e he
  omega

structure Auto (s : F → F) : Prop where
  z : s 0 = 0
  o : s 1 = 1
  add : ∀ x y, s (x+y) = s x+s y
  mul : ∀ x y, s (x*y) = s x*s y
  inj : ∀ x y, s x = s y → x = y
  onto : ∀ z, ∃ x, s x = z

theorem rigid (law : ScalarRules F) (rank : RankRules d n)
    {xs all : List F} (nd : xs.Nodup) (univ : all.Nodup) (complete : ∀ x, x ∈ all)
    (many : all.length < xs.length * xs.length) (thin : 12*r < n)
    (g : F → F) (good : ∀ x ∈ xs, d x (g x) ≤ r) :
    ∃ s, Auto s ∧ ∀ x, d x (s x) ≤ 4*r := by
  obtain ⟨s, cost⟩ := Classical.skolem.mp (extend_match law rank nd complete many thin g good)
  have same (x y : F) (cheap : d x y ≤ 8*r) : s x = y := by
    apply Classical.byContradiction
    intro ne
    have := rank.left x (s x) y ne
    have := cost x
    omega
  have inj : ∀ x y, s x = s y → x = y := by
    intro x y eq
    apply Classical.byContradiction
    intro ne
    have := rank.right x (s x) y ne
    have := cost x
    have bound := cost y
    rw [← eq] at bound
    omega
  refine ⟨s,⟨same 0 0 (by rw [rank.z]; omega), same 1 1 (by rw [rank.o]; omega),
    ?_, ?_, inj, onto_of_inj univ complete inj⟩,cost⟩
  · intro x y
    refine same _ _ ?_
    have := rank.add x (s x) y (s y)
    have := cost x
    have := cost y
    omega
  · intro x y
    refine same _ _ ?_
    have := rank.mul x (s x) y (s y)
    have := cost x
    have := cost y
    omega

end Advice164

#print axioms Advice164.pairs_length
#print axioms Advice164.pairs_mem
#print axioms Advice164.nodup_map_on
#print axioms Advice164.pairs_nodup
#print axioms Advice164.collision
#print axioms Advice164.onto_of_inj
#print axioms Advice164.extend_match
#print axioms Advice164.rigid
