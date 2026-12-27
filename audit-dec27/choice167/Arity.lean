import Std

/- Two parts of the row-width comparison. No results about a particular
   circuit, grid group, or program are postulated here. -/
namespace Choice167

variable {A I : Type}

/-- A domain absorbs a third value as soon as two arguments belong to it. -/
def Absorbs (m : A → A → A → A) (P : A → Prop) : Prop :=
  ∀ x y z, (P x ∧ P y) ∨ (P x ∧ P z) ∨ (P y ∧ P z) → P (m x y z)

/-- A common operation of this kind gives the finite pairwise intersection property. -/
theorem meet (base : A) (m : A → A → A → A) (P : I → A → Prop)
    (closed : ∀ i, Absorbs m (P i)) (S : List I)
    (pairs : ∀ i ∈ S, ∀ j ∈ S, ∃ a, P i a ∧ P j a) :
    ∃ a, ∀ i ∈ S, P i a := by
  match S with
  | [] => exact ⟨base, by simp⟩
  | [i] =>
    obtain ⟨x,hx,_⟩ := pairs i (by simp) i (by simp)
    exact ⟨x, by simpa⟩
  | [i,j] =>
    obtain ⟨x,hx,hy⟩ := pairs i (by simp) j (by simp)
    exact ⟨x, by simp [hx,hy]⟩
  | i :: j :: k :: l =>
    have subset (t : List I) (h : ∀ x ∈ t, x ∈ i :: j :: k :: l) :=
      fun a (ha : a ∈ t) b (hb : b ∈ t) => pairs a (h a ha) b (h b hb)
    obtain ⟨x,hx⟩ := meet base m P closed (j :: k :: l)
      (subset _ (by simp only [List.mem_cons]; grind))
    obtain ⟨y,hy⟩ := meet base m P closed (i :: k :: l)
      (subset _ (by simp only [List.mem_cons]; grind))
    obtain ⟨z,hz⟩ := meet base m P closed (i :: j :: l)
      (subset _ (by simp only [List.mem_cons]; grind))
    refine ⟨m x y z, fun a ha => closed a x y z ?_⟩
    simp only [List.mem_cons] at ha hx hy hz
    grind
termination_by S.length

def Compatible (R : I → I → A → A → Prop) (S : List I) (f : I → A) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, R i j (f i) (f j)

/-- Symmetric surviving pair table with path consistency, including diagonal pairs. -/
structure Stable (R : I → I → A → A → Prop) (m : A → A → A → A) : Prop where
  live : ∀ i, ∃ a, R i i a a
  symm : ∀ i j a b, R i j a b → R j i b a
  endpoint : ∀ i j a b, R i j a b → R j j b b
  path : ∀ i j k a b, R i j a b → ∃ c, R i k a c ∧ R j k b c
  fiber : ∀ i j a, Absorbs m (R i j a)

/-- All intermediates are considered, including the two endpoints. -/
def prune (R : I → I → A → A → Prop) (i j : I) (a b : A) : Prop :=
  R i j a b ∧ ∀ k, ∃ c, R i k a c ∧ R j k b c

theorem prune_symm {R : I → I → A → A → Prop}
    (symm : ∀ i j a b, R i j a b → R j i b a) (i j : I) (a b : A)
    (h : prune R i j a b) : prune R j i b a := by
  refine ⟨symm _ _ _ _ h.1, fun k => ?_⟩
  obtain ⟨v,hv,hv'⟩ := h.2 k
  exact ⟨v,hv',hv⟩

theorem prune_preserves {R : I → I → A → A → Prop} (f : I → A)
    (h : ∀ i j, R i j (f i) (f j)) : ∀ i j, prune R i j (f i) (f j) :=
  fun i j => ⟨h i j, fun k => ⟨f k, h i k, h j k⟩⟩

theorem stable_of_fixed {R : I → I → A → A → Prop} {m : A → A → A → A}
    (fixed : prune R = R)
    (live : ∀ i, ∃ a, R i i a a) (diag : ∀ i a b, R i i a b → a = b)
    (symm : ∀ i j a b, R i j a b → R j i b a)
    (fibers : ∀ i j a, Absorbs m (R i j a)) : Stable R m := by
  have path (i j k : I) (a b : A) (h : R i j a b) : ∃ c, R i k a c ∧ R j k b c :=
    (show prune R i j a b by rwa [fixed]).2 k
  refine ⟨live, symm, ?_, path, fibers⟩
  intro i j a b h
  obtain ⟨c,_,hh⟩ := path i j j a b h
  exact (diag j b c hh).symm ▸ hh

theorem extend_one {R : I → I → A → A → Prop} {m : A → A → A → A}
    (h : Stable R m) (S : List I) (f : I → A) (ok : Compatible R S f) (z : I) :
    ∃ g, Compatible R (z :: S) g ∧ ∀ i ∈ S, g i = f i := by
  classical
  by_cases old : z ∈ S
  · exact ⟨f, fun i hi j hj => ok i (by simp_all only [List.mem_cons]; grind)
        j (by simp_all only [List.mem_cons]; grind), fun _ _ => rfl⟩
  obtain ⟨a,ha⟩ := h.live z
  have witness : ∃ b, R z z b b ∧ ∀ i ∈ S, R i z (f i) b := by
    obtain ⟨b,hb⟩ := meet a m (fun i => R i z (f i)) (fun i => h.fiber i z (f i)) S
      (fun i hi j hj => h.path i j z _ _ (ok i hi j hj))
    cases S with
    | nil => exact ⟨a,ha,by simp⟩
    | cons i l => exact ⟨b,h.endpoint i z _ _ (hb i (by simp)),hb⟩
  obtain ⟨b,bb,all⟩ := witness
  let g (i : I) := if i = z then b else f i
  have eq (i : I) (hi : i ∈ S) : g i = f i := by
    have ne : i ≠ z := fun e => old (e ▸ hi)
    exact ite_eq_right ne
  have atZ : g z = b := ite_eq_left rfl
  refine ⟨g, ?_, eq⟩
  intro i hi j hj
  rcases List.mem_cons.mp hi with rfl | ti <;> rcases List.mem_cons.mp hj with rfl | tj
  · rwa [atZ]
  · rw [atZ,eq _ tj]
    exact h.symm _ _ _ _ (all _ tj)
  · rw [eq _ ti,atZ]
    exact all _ ti
  · rw [eq _ ti,eq _ tj]
    exact ok _ ti _ tj

theorem extend_all {R : I → I → A → A → Prop} {m : A → A → A → A}
    (h : Stable R m) (S : List I) (f : I → A) (ok : Compatible R S f) (L : List I) :
    ∃ g, Compatible R (L ++ S) g ∧ ∀ i ∈ S, g i = f i := by
  induction L with
  | nil => exact ⟨f,ok, fun _ _ => rfl⟩
  | cons z l ih =>
    obtain ⟨g,hg,eq⟩ := ih
    obtain ⟨u,hu,same⟩ := extend_one h _ g hg z
    exact ⟨u,hu,fun i hi => (same i (List.mem_append_right _ hi)).trans (eq i hi)⟩

/-- One existential per intermediate variable. Inputs are already signed summands. -/
def Chain [Add A] [Sub A] [OfNat A 0] (a b : A) (tail : List A) (rhs : A) : Prop :=
  match tail with
  | [] => False
  | [c] => a + b + c = rhs
  | c :: d :: l => ∃ z, a + b - z = 0 ∧ Chain z c (d :: l) rhs

theorem chain_iff [Add A] [Sub A] [OfNat A 0] (law : ∀ x y : A, x - y = 0 ↔ x = y)
    (a b : A) (tail : List A) (rhs : A) (ne : tail ≠ []) :
    Chain a b tail rhs ↔ tail.foldl (· + ·) (a+b) = rhs := by
  match tail with
  | [] => contradiction
  | [c] => simp [Chain]
  | c :: d :: l =>
    rw [Chain]
    simp only [law, exists_eq_left', List.foldl_cons]
    exact chain_iff law _ _ _ _ (by simp)
termination_by tail.length

theorem size_bound (k : Nat) (lo : 3 ≤ k) (hi : k ≤ 6) :
    1 ≤ (k-2) + (k-3) ∧ (k-2) + (k-3) ≤ 7 := by omega

#print axioms meet
#print axioms prune_preserves
#print axioms prune_symm
#print axioms stable_of_fixed
#print axioms extend_one
#print axioms extend_all
#print axioms chain_iff
#print axioms size_bound
end Choice167
