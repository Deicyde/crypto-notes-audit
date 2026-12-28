import Std

namespace EssentialDouble

variable {I J V W K : Type}

/-- The residual is left side minus right side. Its zero set is the row's trace. -/
structure Family (I V K : Type) where
  residual : Option I → (V → Bool) → K
  coeff : Option I → V → K

structure Essential (z : K) (A : Family I V K) : Prop where
  proper : ∀ i, ∃ v, A.coeff i v ≠ z
  covers : ∀ x, ∃ i, A.residual i x = z
  own : ∀ i, ∃ x, A.residual i x = z ∧ ∀ j, A.residual j x = z → j = i
  axes : ∀ v, ∃ i, A.coeff i v ≠ z

variable (z : K) (plus : K → K → K) (A : Family I V K) (B : Family J W K)

def join : Family (I ⊕ J) (V ⊕ W) K where
  residual
    | none, x => plus (A.residual none (x ∘ Sum.inl)) (B.residual none (x ∘ Sum.inr))
    | some (.inl i), x => A.residual (some i) (x ∘ Sum.inl)
    | some (.inr i), x => B.residual (some i) (x ∘ Sum.inr)
  coeff
    | none, .inl v => A.coeff none v
    | none, .inr v => B.coeff none v
    | some (.inl i), .inl v => A.coeff (some i) v
    | some (.inr i), .inr v => B.coeff (some i) v
    | some (.inl _), .inr _ => z
    | some (.inr _), .inl _ => z

def pair (x : V → Bool) (y : W → Bool) : V ⊕ W → Bool
  | .inl v => x v
  | .inr w => y w

theorem preserves (left : ∀ k, plus z k = k) (right : ∀ k, plus k z = k)
    (hA : Essential z A) (hB : Essential z B) : Essential z (join z plus A B) := by
  constructor
  · rintro (_ | (i | j))
    · obtain ⟨v,h⟩ := hA.proper none
      exact ⟨.inl v,h⟩
    · obtain ⟨v,h⟩ := hA.proper (some i)
      exact ⟨.inl v,h⟩
    · obtain ⟨w,h⟩ := hB.proper (some j)
      exact ⟨.inr w,h⟩
  · intro x
    obtain ⟨_ | i,first⟩ := hA.covers (x ∘ Sum.inl)
    · obtain ⟨_ | j,second⟩ := hB.covers (x ∘ Sum.inr)
      · exact ⟨none,by simp only [join,first,second,left]⟩
      · exact ⟨some (.inr j),second⟩
    · exact ⟨some (.inl i),first⟩
  · obtain ⟨a,ha,onlyA⟩ := hA.own none
    obtain ⟨b,hb,onlyB⟩ := hB.own none
    rintro (_ | (i | j))
    · refine ⟨pair a b,?_,?_⟩
      · change plus (A.residual none a) (B.residual none b) = z
        rw [ha,hb,left]
      · rintro (_ | (k | k)) h
        · rfl
        · exact False.elim (Option.some_ne_none _ (onlyA (some k) h))
        · exact False.elim (Option.some_ne_none _ (onlyB (some k) h))
    · obtain ⟨x,hx,only⟩ := hA.own (some i)
      refine ⟨pair x b,hx,?_⟩
      rintro (_ | (k | k)) h
      · change plus (A.residual none x) (B.residual none b) = z at h
        rw [hb,right] at h
        exact False.elim (Option.some_ne_none _ (only none h).symm)
      · rw [Option.some.inj (only (some k) h)]
      · exact False.elim (Option.some_ne_none _ (onlyB (some k) h))
    · obtain ⟨y,hy,only⟩ := hB.own (some j)
      refine ⟨pair a y,hy,?_⟩
      rintro (_ | (k | k)) h
      · change plus (A.residual none a) (B.residual none y) = z at h
        rw [ha,left] at h
        exact False.elim (Option.some_ne_none _ (only none h).symm)
      · exact False.elim (Option.some_ne_none _ (onlyA (some k) h))
      · rw [Option.some.inj (only (some k) h)]
  · rintro (v | w)
    · obtain ⟨_ | i,h⟩ := hA.axes v
      · exact ⟨none,h⟩
      · exact ⟨some (.inl i),h⟩
    · obtain ⟨_ | j,h⟩ := hB.axes w
      · exact ⟨none,h⟩
      · exact ⟨some (.inr j),h⟩

theorem distinct (h : Essential z A) {i j : Option I}
    (same : ∀ x, A.residual i x = z ↔ A.residual j x = z) : i = j := by
  obtain ⟨x,hx,only⟩ := h.own i
  exact (only j ((same x).mp hx)).symm

/-- Arithmetic for a family with r unmarked rows and one marked row. -/
theorem exact_from_even (n r : Nat) (weak : 2*n + 1 ≤ 2*(r+r+1)) :
    (n+1)/2+1 ≤ r+1 := by omega

theorem tight_failure (r n : Nat) (fails : r+1 < (n+1)/2+1) :
    2*(r+r+1) ≤ 2*n := by omega

/-- Turning a bit from zero to one increments a residual by its coefficient. -/
def Affine (op : K → K → K) (F : Family I V K) :=
  ∀ i v x y, x v = false → y v = true → (∀ w, w ≠ v → x w = y w) →
    F.residual i y = op (F.residual i x) (F.coeff i v)

theorem affine_join (right : ∀ k, plus k z = k)
    (assoc : ∀ a b c, plus a (plus b c) = plus (plus a b) c)
    (swap : ∀ a b c, plus (plus a c) b = plus (plus a b) c)
    (hA : Affine plus A) (hB : Affine plus B) : Affine plus (join z plus A B) := by
  rintro i (v | w) x y off on rest
  · have same : x ∘ Sum.inr = y ∘ Sum.inr := funext fun _ => rest _ Sum.inr_ne_inl
    have inc (j) := hA j v (x ∘ Sum.inl) (y ∘ Sum.inl) off on
      (fun _ ne => rest _ (fun e => ne (Sum.inl.inj e)))
    rcases i with _ | (j | j)
    · simp only [join, inc, same]
      exact swap _ _ _
    · exact inc _
    · simp only [join, same, right]
  · have same : x ∘ Sum.inl = y ∘ Sum.inl := funext fun _ => rest _ Sum.inl_ne_inr
    have inc (j) := hB j w (x ∘ Sum.inr) (y ∘ Sum.inr) off on
      (fun _ ne => rest _ (fun e => ne (Sum.inr.inj e)))
    rcases i with _ | (j | j)
    · simp only [join, inc, same]
      exact assoc _ _ _
    · simp only [join, same, right]
    · exact inc _

def Count (V : Type) (n : Nat) := ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l) ∧ l.length = n

theorem map_distinct (f : V → W) (inj : ∀ {a b}, f a = f b → a = b)
    (l : List V) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨none,tail⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih tail⟩
    intro m
    obtain ⟨b,mb,eq⟩ := List.mem_map.mp m
    exact none (inj eq ▸ mb)

theorem add_counts {n m : Nat} (hv : Count V n) (hw : Count W m) : Count (V ⊕ W) (n+m) := by
  obtain ⟨l,nl,allL,rfl⟩ := hv
  obtain ⟨r,nr,allR,rfl⟩ := hw
  refine ⟨l.map Sum.inl ++ r.map Sum.inr,?_,?_,by simp⟩
  · refine List.nodup_append.mpr ⟨map_distinct _ Sum.inl.inj _ nl, map_distinct _ Sum.inr.inj _ nr,?_⟩
    intro a ma b mb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ma
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mb
    exact Sum.inl_ne_inr
  · rintro (v | w)
    · exact List.mem_append.mpr (.inl (List.mem_map_of_mem (allL v)))
    · exact List.mem_append.mpr (.inr (List.mem_map_of_mem (allR w)))

/-- Only the weaker bound in even dimensions is assumed. The marked row is indexed by none. -/
def WeakEven (zero : K) (op : K → K → K) : Prop :=
  ∀ (J W : Type) (n s : Nat), 1 ≤ n → Count W (2*n) → Count J s →
    ∀ F : Family J W K, Affine op F → Essential zero F → 2*n + 1 ≤ 2*(s+1)

theorem reduce (left : ∀ k, plus z k = k) (right : ∀ k, plus k z = k)
    (assoc : ∀ a b c, plus a (plus b c) = plus (plus a b) c)
    (swap : ∀ a b c, plus (plus a c) b = plus (plus a b) c)
    (weak : WeakEven z plus) (n r : Nat) (hn : 1 ≤ n) (axes : Count V n) (other : Count I r)
    (aff : Affine plus A) (ess : Essential z A) : (n+1)/2+1 ≤ r+1 := by
  apply exact_from_even n r
  have count : Count (V ⊕ V) (2*n) := by simpa only [Nat.two_mul] using add_counts axes axes
  exact weak _ _ n (r+r) hn count (add_counts other other) (join z plus A A)
    (affine_join z plus A A right assoc swap aff aff) (preserves z plus A A left right ess ess)

def Avoid (zero : K) (F : Family I V K) := ∃ x, ∀ i, F.residual i x ≠ zero

theorem projects (zz : plus z z = z) (miss : Avoid z (join z plus A B)) :
    Avoid z A ∨ Avoid z B := by
  obtain ⟨x,all⟩ := miss
  by_cases h : A.residual none (x ∘ Sum.inl) = z
  · right
    refine ⟨x ∘ Sum.inr,?_⟩
    rintro (_ | i)
    · intro eq
      exact all none (by simp only [join,h,eq,zz])
    · exact all (some (.inr i))
  · left
    refine ⟨x ∘ Sum.inl,?_⟩
    rintro (_ | i)
    · exact h
    · exact all (some (.inl i))

/-- For a set containing the merged row, charge the marked row once on each side. -/
theorem merged_budget (a b u v : Nat) (h : 2*(a+1) ≤ u+1) (g : 2*(b+1) ≤ v+1) :
    2*(a+b+1) ≤ u+v := by omega

/-- The intersection of two tight sets is tight and nonempty.
    Here i, t are intersection and union sizes, u, v their support budgets. -/
theorem tight (a b i t u v : Nat) (count : a+b=i+t)
    (submod : u+v+2 ≤ 2*a+2*b) (li : 2*i ≤ u+1) (lt : 2*t ≤ v+1) :
    0 < i ∧ 2*i = u+1 := by omega

#print axioms projects
#print axioms merged_budget
#print axioms tight
#print axioms preserves
#print axioms distinct
#print axioms exact_from_even
#print axioms tight_failure
#print axioms affine_join
#print axioms add_counts
#print axioms reduce
end EssentialDouble
