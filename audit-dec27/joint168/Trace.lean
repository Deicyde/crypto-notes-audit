import Std

namespace Answer168

/-- Shape after erasing all coordinate and string data. -/
inductive Plan where
  | finish
  | test (light heavy : Plan)

def Plan.follow (light heavy : Plan) (b : Bool) : Plan :=
  if b then heavy else light

/-- The last component records only a *completed* terminal test, if present. -/
inductive Legal : Plan → List Bool → List Bool → Option Bool → Prop where
  | refused (p) : Legal p [] [true] none
  | terminal (b) : Legal .finish [b] [false] (some b)
  | step {light heavy lean paper last} (b : Bool)
      (tail : Legal (Plan.follow light heavy b) lean paper last) :
      Legal (.test light heavy) (b :: lean) (false :: (!b) :: paper) last

def paperBits : Plan → List Bool → List Bool
  | _, [] => [true]
  | .finish, _ :: _ => [false]
  | .test light heavy, b :: bs => false :: (!b) :: paperBits (Plan.follow light heavy b) bs

def leanBits : Plan → List Bool → Bool → List Bool
  | .finish, [false], last => [last]
  | .test light heavy, false :: b :: bs, last =>
    (!b) :: leanBits (Plan.follow light heavy (!b)) bs last
  | _, _, _ => []

theorem toPaper {p : Plan} {a b : List Bool} {last : Option Bool}
    (h : Legal p a b last) : paperBits p a = b := by
  induction h with
  | refused p => simp [paperBits]
  | terminal z => rfl
  | step z _ ih => simp [paperBits, ih]

theorem toLean {p : Plan} {a b : List Bool} {last : Option Bool}
    (h : Legal p a b last) (flag : Bool) (good : ∀ t, last = some t → flag = t) :
    leanBits p b flag = a := by
  induction h with
  | refused p => cases p <;> rfl
  | terminal z => rw [good z rfl]; rfl
  | step z _ ih => simp [leanBits, ih good]

theorem atMostTwo {p : Plan} {a b : List Bool} {last : Option Bool}
    (h : Legal p a b last) :
    a = leanBits p b false ∨ a = leanBits p b true := by
  cases e : last with
  | none => exact .inl (toLean h false (by simp [e])).symm
  | some z =>
    have same := toLean h z (by simp [e])
    cases z
    · exact .inl same.symm
    · exact .inr same.symm

/-- A mismatch count on a surviving list of shared target coordinates. -/
def misses {ι : Type} (v z : ι → Bool) (s : List ι) : Nat :=
  (s.filter (fun i => v i != z i)).length

theorem directed {ι : Type} (v u z : ι → Bool) (s : List ι) (h : Nat)
    (hv : h ≤ misses v z s) (hu : misses u z s < h) :
    ∃ i ∈ s, z i = u i ∧ z i ≠ v i := by
  have lt : misses u z s < misses v z s := Nat.lt_of_lt_of_le hu hv
  clear hu hv
  induction s with
  | nil => simp [misses] at lt
  | cons i s ih =>
    by_cases hi : z i = u i ∧ z i ≠ v i
    · exact ⟨i, by simp, hi⟩
    · have sub : misses u z s < misses v z s := by
        unfold misses at *
        cases ev : v i <;> cases eu : u i <;> cases ez : z i <;>
          simp [List.filter, ev, eu, ez] at hi lt <;> omega
      obtain ⟨a, ha, ht⟩ := ih sub
      exact ⟨a, List.mem_cons_of_mem i ha, ht⟩

/-- The sequence of full bit vectors after completed writes determines
    the surviving coordinates of a witness, even if some later bit reverts. -/
def survives {ι : Type} (z : ι → Bool) (s : List ι) : List (ι → Bool) → List ι
  | [] => s
  | y :: ys => survives y (s.filter fun i => z i == y i) ys

theorem fewer {ι : Type} (v z : ι → Bool) (s : List ι) (ys : List (ι → Bool)) :
    misses v z (survives z s ys) ≤ misses v z s := by
  suffices aux : ∀ (current : ι → Bool) (w : List ι),
      misses v z (survives current w ys) ≤ misses v z w from aux z s
  induction ys with
  | nil => intro current w; exact Nat.le_refl _
  | cons y ys ih =>
    intro current w
    rw [survives]
    apply Nat.le_trans (ih y _)
    induction w with
    | nil => exact Nat.le_refl _
    | cons i rest ind =>
      unfold misses at *
      cases eq : (current i == y i) <;> cases diff : (v i != z i) <;>
        simp only [List.filter, eq, diff, List.length_cons] <;> omega

theorem fixed {ι : Type} (z : ι → Bool) (s : List ι) (ys : List (ι → Bool))
    (i : ι) (mem : i ∈ survives z s ys) : i ∈ s ∧ ∀ y ∈ ys, y i = z i := by
  induction ys generalizing z s with
  | nil => exact ⟨mem, by simp⟩
  | cons y ys ih =>
    rw [survives] at mem
    obtain ⟨inFilter, later⟩ := ih y _ mem
    obtain ⟨orig, eq⟩ := List.mem_filter.mp inFilter
    have value : y i = z i := (beq_iff_eq.mp eq).symm
    refine ⟨orig, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | laterMem
    · exact value
    · exact (later u laterMem).trans value

/-- Refusal may pick *any* failing witness. Its own threshold is the one that matters. -/
theorem refusedDirection {ι : Type} (v u z : ι → Bool)
    (remnants : List (List ι × Nat)) (ys : List (ι → Bool))
    (keep : ∀ w ∈ remnants, w.2 ≤ misses v z (survives z w.1 ys))
    (deny : ¬ ∀ w ∈ remnants, w.2 ≤ misses u z w.1) :
    ∃ w ∈ remnants, ∃ i ∈ w.1, z i = u i ∧ z i ≠ v i ∧ ∀ y ∈ ys, y i = z i := by
  apply Classical.byContradiction
  intro no
  apply deny
  intro w hw
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨i, hi, ueq, vne⟩ := directed v u z _ w.2 (keep w hw)
    (Nat.lt_of_le_of_lt (fewer u z w.1 ys) bad)
  obtain ⟨orig, stable⟩ := fixed z w.1 ys i hi
  exact no ⟨w, hw, i, orig, ueq, vne, stable⟩

#print axioms toPaper
#print axioms toLean
#print axioms atMostTwo
#print axioms directed
#print axioms fewer
#print axioms fixed
#print axioms refusedDirection

end Answer168
