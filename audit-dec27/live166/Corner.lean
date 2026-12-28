import Std

namespace Audit166

/-- A sequence in a list of values has a repeated value. -/
theorem repeated {A : Type} (l : List A) (f : Nat → A) (hf : ∀ i, f i ∈ l) :
    ∃ i j, i < j ∧ f i = f j := by
  induction l generalizing f with
  | nil => have := hf 0; contradiction
  | cons a l ih =>
    by_cases occurs : ∃ i, f i = a
    · obtain ⟨i,hi⟩ := occurs
      by_cases again : ∃ j, i < j ∧ f j = a
      · obtain ⟨j,hj,h⟩ := again
        exact ⟨i,j,hj,hi.trans h.symm⟩
      have tail (n : Nat) : f (i+1+n) ∈ l := by
        rcases List.mem_cons.mp (hf (i+1+n)) with h | h
        · exact False.elim (again ⟨_,by omega,h⟩)
        · exact h
      obtain ⟨u,v,h,e⟩ := ih (fun n => f (i+1+n)) tail
      exact ⟨i+1+u,i+1+v,by omega,e⟩
    · apply ih f
      intro i
      rcases List.mem_cons.mp (hf i) with h | h
      · exact False.elim (occurs ⟨i,h⟩)
      · exact h

/-- Select a minimal element of a finite nonempty family, below a given seed.
    Reflexivity is required only on eligible elements. -/
theorem minimal {A : Type} (l : List A) (P : A → Prop) (le : A → A → Prop)
    (refl : ∀ x, P x → le x x)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (anti : ∀ x y, le x y → le y x → x = y)
    (seed : A) (hs : P seed) :
    ∃ e, P e ∧ le e seed ∧ ∀ x ∈ l, P x → le x e → x = e := by
  induction l generalizing seed with
  | nil => exact ⟨seed,hs,refl seed hs,by simp⟩
  | cons a l ih =>
    by_cases good : P a ∧ le a seed
    · obtain ⟨e,he,ee,f⟩ := ih a good.1
      refine ⟨e,he,trans _ _ _ ee good.2,?_⟩
      intro x hx g h
      rcases List.mem_cons.mp hx with rfl | r
      · exact anti _ _ h ee
      · exact f x r g h
    · obtain ⟨e,he,ee,f⟩ := ih seed hs
      refine ⟨e,he,ee,?_⟩
      intro x hx g h
      rcases List.mem_cons.mp hx with rfl | r
      · exact False.elim (good ⟨g,trans _ _ _ h ee⟩)
      · exact f x r g h

abbrev Rel (Q : Type) := Q → Q → Prop
variable {Q : Type}

def mul (x y : Rel Q) : Rel Q := fun p r => ∃ q, x p q ∧ y q r
local infixl:70 " ◇ " => mul

theorem assoc (x y z : Rel Q) : x ◇ y ◇ z = x ◇ (y ◇ z) := by
  funext p r
  apply propext
  constructor
  · rintro ⟨j,⟨i,pi,ij⟩,jr⟩
    exact ⟨i,pi,j,ij,jr⟩
  · rintro ⟨i,pi,j,ij,jr⟩
    exact ⟨j,⟨i,pi,ij⟩,jr⟩

def pw (x : Rel Q) : Nat → Rel Q
  | 0 => fun p q => p = q
  | n+1 => pw x n ◇ x

theorem pw_one (x : Rel Q) : pw x 1 = x := by
  funext p q
  simp [pw,mul]

theorem pw_add (x : Rel Q) (i j : Nat) : pw x (i+j) = pw x i ◇ pw x j := by
  induction j with
  | zero =>
    funext p q
    simp [pw,mul]
  | succ j ih =>
    rw [Nat.add_succ,pw,ih,assoc]; rfl

def idem (x : Rel Q) := x ◇ x = x
def below (x e : Rel Q) := x ◇ e = x ∧ e ◇ x = x

theorem below_trans (x y z : Rel Q) (xy : below x y) (yz : below y z) : below x z := by
  constructor
  · calc
      _ = x ◇ y ◇ z := by rw [xy.1]
      _ = _ := by rw [assoc,yz.1,xy.1]
  · calc
      _ = z ◇ (y ◇ x) := by rw [xy.2]
      _ = _ := by rw [← assoc,yz.2,xy.2]

structure Family (M : Rel Q → Prop) : Prop where
  finite : ∃ l : List (Rel Q), ∀ x, M x → x ∈ l
  nonempty : ∃ x, M x
  closed : ∀ x y, M x → M y → M (x ◇ y)
  live : ∀ x, M x → ∃ p q, x p q
  unique : ∀ x y, M x → M y → ∀ p i j q, x p i → y i q → x p j → y j q → i = j

variable {M : Rel Q → Prop}

theorem pw_mem (fam : Family M) (x : Rel Q) (hx : M x) (n : Nat) (hn : 0 < n) : M (pw x n) := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => rw [pw_one]; exact hx
    | succ n ih => exact fam.closed _ _ (ih (by omega)) hx

/-- Every relation in this finite family has an idempotent power of exponent at least two. -/
theorem idem_power (fam : Family M) (x : Rel Q) (hx : M x) :
    ∃ t, 2 ≤ t ∧ idem (pw x t) := by
  obtain ⟨l,hl⟩ := fam.finite
  obtain ⟨i,j,lt,eq⟩ := repeated l (fun t => pw x (t+1))
    (fun t => hl _ (pw_mem fam x hx (t+1) (by omega)))
  let p := j-i
  have shift (n : Nat) (h : i+1 ≤ n) : pw x (n+p) = pw x n := by
    have l1 : n+p = j+1+(n-(i+1)) := by unfold p; omega
    have l2 : n = i+1+(n-(i+1)) := by omega
    rw [l1,pw_add,← eq,← pw_add,← l2]
  have iter (a : Nat) (n : Nat) (h : i+1 ≤ n) : pw x (n+a*p) = pw x n := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_mul,← Nat.add_assoc,shift _ (by omega),ih]
  let t := (i+2)*p
  have lb : i+2 ≤ t := by
    have := Nat.mul_le_mul_left (i+2) (show 1 ≤ p by unfold p; omega)
    simpa [t] using this
  exact ⟨t,by omega,by unfold idem; rw [← pw_add]; exact iter (i+2) t (by omega)⟩

theorem corner (fam : Family M) :
    ∃ e, M e ∧ idem e ∧ ∀ f, M f → below f e →
      ∃ g, M g ∧ below g e ∧ f ◇ g = e ∧ g ◇ f = e := by
  obtain ⟨l,hl⟩ := fam.finite
  obtain ⟨a,ha⟩ := fam.nonempty
  obtain ⟨t,ht,hi⟩ := idem_power fam a ha
  obtain ⟨e,⟨me,ie⟩,_,localmin⟩ := minimal l (fun x => M x ∧ idem x) below
    (fun _ i => ⟨i.2,i.2⟩) below_trans (fun x y u v => u.1.symm.trans v.2)
    (pw a t) ⟨pw_mem fam a ha _ (by omega),hi⟩
  refine ⟨e,me,ie,?_⟩
  intro f mf le
  obtain ⟨u,hu,id⟩ := idem_power fam f mf
  obtain ⟨k,eq⟩ : ∃ k, u = k+1 := ⟨u-1,by omega⟩
  subst u
  have under (n : Nat) : below (pw f (n+1)) e := by
    induction n with
    | zero => rw [pw_one]; exact le
    | succ n ih =>
      change below (pw f (n+1) ◇ f) e
      constructor
      · rw [assoc,le.1]
      · rw [← assoc,ih.2]
  have mem := pw_mem fam f mf (k+1) (by omega)
  have ret := localmin _ (hl _ mem) ⟨mem,id⟩ (under k)
  refine ⟨pw f k,pw_mem fam f mf k (by omega),?_,?_,ret⟩
  · have h := under (k-1)
    rw [show k-1+1=k by omega] at h
    exact h
  calc
    _ = pw f 1 ◇ pw f k := by rw [pw_one]
    _ = e := by rw [← pw_add,Nat.add_comm]; exact ret

#print axioms repeated
#print axioms minimal
#print axioms assoc
#print axioms pw_one
#print axioms pw_add
#print axioms below_trans
#print axioms pw_mem
#print axioms idem_power
#print axioms corner

end Audit166
