import Restrict
import Shared.ProofSystems.Resolution

/-! A family of CNFs with a fixed list of switches and pairs of alternatives.
The sign of the switch is used only in the two ternary clauses. -/
namespace Signs174
open ProofSystems RestrictCheck
variable {V I : Type}

abbrev Row (I V : Type) := I × (Bool → Clause V)

def lock (z u : V) : CNF V := [[(z,false),(u,true)],[(z,false),(u,false)]]

def pin (z x y : V) (b : Bool) : CNF V :=
  [[(x,true),(y,true)],[(x,false),(y,false)],
   [(x,b),(y,!b),(z,true)],[(x,!b),(y,b),(z,false)]]

def guarded (x : I → V) (r : Row I V) : CNF V :=
  [(x r.1,false) :: r.2 true, (x r.1,true) :: r.2 false]

def old (D : CNF V) (R : List (Row I V)) (b : I → Bool) :=
  D ++ R.map (fun r => r.2 (b r.1))

def full (z u : V) (x y : I → V) (J : List I) (D : CNF V) (R : List (Row I V)) (b : I → Bool) :=
  lock z u ++ J.flatMap (fun i => pin z (x i) (y i) (b i)) ++ D ++ R.flatMap (guarded x)

variable (z u : V) (x y : I → V) (J : List I) (D : CNF V) (R : List (Row I V)) (b : I → Bool)

theorem forced (a : V → Bool) (h : (lock z u).Holds a) : a z = false := by
  simp [lock,CNF.Holds,Clause.Holds] at h
  grind

theorem switch (a : V → Bool) (v w : V) (c : Bool) (hz : a z = false)
    (h : (pin z v w c).Holds a) : a v = c := by
  cases c <;> simp [pin,CNF.Holds,Clause.Holds] at h <;> grind

theorem projects (used : ∀ r ∈ R, r.1 ∈ J)
    (a : V → Bool) (h : (full z u x y J D R b).Holds a) :
    (old D R b).Holds a := by
  simp only [full,CNF.Holds,List.forall_mem_append] at h
  have hz := forced z u a h.1.1.1
  simp only [old,CNF.Holds,List.forall_mem_append,List.forall_mem_map]
  refine ⟨h.1.2,?_⟩
  intro r hr
  have ha := switch z a (x r.1) (y r.1) (b r.1) hz (fun C hC =>
    h.1.1.2 C (List.mem_flatMap.mpr ⟨_,used r hr,hC⟩))
  have hm : (x r.1,!(b r.1)) :: r.2 (b r.1) ∈ guarded x r := by
    cases b r.1 <;> simp [guarded]
  have ht := h.2 _ (List.mem_flatMap.mpr ⟨r,hr,hm⟩)
  simpa [Clause.Holds,ha] using ht

variable (s : V → Option Bool)

theorem append (A B : CNF V) : residual s (A ++ B) = residual s A ++ residual s B := by
  simp [residual,List.filter_append]

theorem vanish (A : CNF V) (off : ∀ C ∈ A, keep s C = false) : residual s A = [] := by
  simpa [residual,List.filter_eq_nil_iff] using off

theorem plain (C : Clause V) (h : ∀ l ∈ C, s l.1 = none) :
    keep s C = true ∧ erase s C = C := by
  constructor
  · exact List.all_eq_true.mpr fun l hl => by simp [h l hl]
  · exact List.filter_eq_self.mpr fun l hl => by simp [h l hl]

theorem untouched (A : CNF V) (h : ∀ C ∈ A, ∀ l ∈ C, s l.1 = none) :
    residual s A = A := by
  induction A with
  | nil => rfl
  | cons C cs ih =>
    have hp := plain s C (h C (by simp))
    have ht := ih (fun a ha => h a (by simp [ha]))
    simpa [residual,List.filter,hp.1,hp.2] using congrArg (C :: ·) ht

theorem inactive (C : Clause V) (v : V) (c : Bool) (a : s v = some c) :
    keep s ((v,c)::C) = false := by simp [keep,a]

theorem active (C : Clause V) (v : V) (c : Bool) (a : s v = some c)
    (free : ∀ l ∈ C, s l.1 = none) :
    residual s [(v,!c)::C] = [C] := by
  obtain ⟨kc,ec⟩ := plain s C free
  have kept : keep s ((v,!c)::C) = true := by
    change ((s v != some (!c)) && keep s C) = true
    rw [a,kc]
    cases c <;> rfl
  have erased : erase s ((v,!c)::C) = C := by
    unfold erase at *
    simp [List.filter,a,ec]
  simp [residual,kept,erased]

theorem row_restrict (r : Row I V) (hx : s (x r.1) = some (b r.1))
    (free : ∀ l ∈ r.2 (b r.1), s l.1 = none) :
    residual s (guarded x r) = [r.2 (b r.1)] := by
  have stay := active s _ _ _ hx free
  cases h : b r.1 <;> rw [h] at hx stay
  · have drop : residual s [(x r.1,false)::r.2 true] = [] := by
      simp [residual,inactive s _ _ _ hx]
    rw [guarded,← List.singleton_append,append,drop]
    exact stay
  · have drop : residual s [(x r.1,true)::r.2 false] = [] := by
      simp [residual,inactive s _ _ _ hx]
    rw [guarded,← List.singleton_append,append,drop,List.append_nil]
    exact stay

theorem reduce (hz : s z = some false) (hx : ∀ i, s (x i) = some (b i))
    (hy : ∀ i, s (y i) = some (!b i))
    (free : ∀ C ∈ old D R b, ∀ l ∈ C, s l.1 = none) :
    residual s (full z u x y J D R b) = old D R b := by
  have l : residual s (lock z u) = [] := by simp [lock,residual,keep,hz]
  have p : residual s (J.flatMap (fun i => pin z (x i) (y i) (b i))) = [] := by
    apply vanish
    intro C hC
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hC
    have a := hx i
    have e := hy i
    cases h : b i <;> simp [h] at hi a e <;>
      simp [pin] at hi <;> rcases hi with rfl|rfl|rfl|rfl <;> simp [keep,hz,a,e]
  have d := untouched s D (fun C hC => free C (by simp [old,hC]))
  have rows : ∀ r ∈ R, ∀ a ∈ r.2 (b r.1), s a.1 = none :=
    fun r hr => free _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun r : Row I V => r.2 (b r.1)) hr))
  unfold full old
  rw [append,append,append,l,p,d]
  simp only [List.nil_append]
  congr 1
  clear free
  induction R with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,append,row_restrict x b s r (hx r.1) (rows r (by simp)),
      ih (fun t ht => rows t (by simp [ht]))]
    rfl

theorem lower (hz : s z = some false) (hx : ∀ i, s (x i) = some (b i))
    (hy : ∀ i, s (y i) = some (!b i))
    (free : ∀ C ∈ old D R b, ∀ l ∈ C, s l.1 = none)
    (P : List (LinearClause V))
    (proof : ParityResolution.Refutation (full z u x y J D R b).toLinear P) :
    ∃ Q, ParityResolution.Refutation (old D R b).toLinear Q ∧ Q.length ≤ P.length := by
  have h := restriction s proof
  rwa [reduce z u x y J D R b s hz hx hy free] at h

#print axioms forced
#print axioms switch
#print axioms projects
#print axioms append
#print axioms vanish
#print axioms plain
#print axioms untouched
#print axioms inactive
#print axioms row_restrict
#print axioms reduce
#print axioms lower
end Signs174
