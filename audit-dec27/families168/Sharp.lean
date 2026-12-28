import Cube

/-! A sharp family for outmap queries. The polytope realization is
explained in the accompanying text. -/
namespace Families168.Example
variable {n : Nat}

def Agree (x y : Vertex n) (k : Nat) : Prop :=
  ∀ i : Fin n, i.val < k → x i = y i

/-- The edge points to the hidden bit while the earlier bits match.
After a mismatch it points to zero. -/
noncomputable def wanted (s x : Vertex n) (i : Fin n) : Bool := by
  classical
  exact if Agree x s i.val then s i else false

noncomputable def answer (s : Vertex n) : Outmap n :=
  fun x i => decide (x i ≠ wanted s x i)

theorem target_stable (s : Vertex n) {x y : Vertex n} {i : Fin n} (e : Agree x y i.val) :
    wanted s x i = wanted s y i := by
  have eq : Agree x s i.val = Agree y s i.val := propext
    ⟨fun p j hj => (e j hj).symm.trans (p j hj), fun p j hj => (e j hj).trans (p j hj)⟩
  by_cases yes : Agree x s i.val
  · have yyes : Agree y s i.val := eq ▸ yes
    simp [wanted,yes,yyes]
  · have yno : ¬Agree y s i.val := eq ▸ yes
    simp [wanted,yes,yno]

def fits (F : Face n) (s x : Vertex n) (k : Nat) : Prop :=
  ∀ i : Fin n, i.val < k → check (F i) (x i) (answer s x i)

theorem complete_prefix (F : Face n) (s : Vertex n) (k : Nat) (le : k ≤ n) :
    ∃ x, fits F s x k := by
  induction k with
  | zero => exact ⟨zero,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨u,good⟩ := ih (by omega)
    let i : Fin n := ⟨k,le⟩
    let b := (F i).getD (wanted s u i)
    let x : Vertex n := fun j => if j.val = k then b else u j
    have prev : Agree x u k := by
      intro j lt
      simp [x, Nat.ne_of_lt lt]
    refine ⟨x,fun j lt => ?_⟩
    have eq : wanted s x j = wanted s u j :=
      target_stable s (fun a ha => prev a (by omega))
    by_cases earlier : j.val < k
    · simpa only [answer,eq,prev j earlier] using good j earlier
    · have ji : j = i := Fin.ext (by change j.val = k; omega)
      subst j
      have chosen : x i = b := by simp [x,i]
      unfold answer
      rw [chosen,eq]
      cases h : F i <;> simp [check,b,h]

theorem legal (s : Vertex n) : USO (answer s) := by
  intro F
  obtain ⟨x,good⟩ := complete_prefix F s n (Nat.le_refl _)
  refine ⟨x,fun j => good j j.isLt,fun y hy => ?_⟩
  have same (k : Nat) : Agree y x k := by
    induction k with
    | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
    | succ k ih =>
      intro j lt
      have eq : wanted s y j = wanted s x j :=
        target_stable s (fun a ha => ih a (by omega))
      have p := hy j
      have q := good j j.isLt
      cases h : F j <;> simp [h,check,answer,eq] at p q <;> exact p.trans q.symm
  exact funext fun i => same n i i.isLt

theorem solution (s v : Vertex n) : answer s v = zero ↔ v = s := by
  have yes : answer s s = zero := by
    funext i
    have p : Agree s s i.val := fun _ _ => rfl
    simp [answer,wanted,p,zero]
  constructor
  · intro ok
    exact same (legal s (fun _ => none))
      (fun j => congrFun ok j) (fun j => congrFun yes j)
  · rintro rfl
    exact yes

def force (s x : Vertex n) (k : Nat) : Vertex n :=
  fun i => if i.val = k then !(x i) else s i

theorem preserves (s x : Vertex n) (k : Nat) : Agree (force s x k) s k := by
  intro i hi
  simp [force,Nat.ne_of_lt hi]

/-- Spending one new bit suffices to settle every bit of the answer. -/
theorem response (s x w : Vertex n) (k : Nat) (lt : k < n)
    (e : Agree w (force s x k) (k+1)) :
    answer w x = answer (force s x k) x := by
  funext i
  by_cases first : i.val ≤ k
  · have eq : Agree x w i.val = Agree x (force s x k) i.val := propext
      ⟨fun p j hj => (p j hj).trans (e j (by omega)),
       fun p j hj => (p j hj).trans (e j (by omega)).symm⟩
    by_cases yes : Agree x w i.val
    · have both : Agree x (force s x k) i.val := eq ▸ yes
      simp [answer,wanted,yes,both,e i (by omega)]
    · have neither : ¬Agree x (force s x k) i.val := eq ▸ yes
      simp [answer,wanted,yes,neither]
  · let j : Fin n := ⟨k,lt⟩
    have mismatch : x j ≠ force s x k j := by simp [force,j]
    have no : ¬Agree x (force s x k) i.val := fun p => mismatch (p j (Nat.lt_of_not_ge first))
    have no' : ¬Agree x w i.val := fun p =>
      mismatch ((p j (Nat.lt_of_not_ge first)).trans (e j (Nat.lt_succ_self k)))
    simp [answer,wanted,no,no']

theorem defeat (t : Tree (Vertex n)) (q : Nat) (bound : Within t q)
    (s : Vertex n) (k : Nat) (room : k+q < n) :
    ∃ w, Agree w s k ∧ run (answer w) t ≠ w := by
  induction t generalizing q k s with
  | done x =>
    refine ⟨force s x k,preserves s x k,fun eq => ?_⟩
    have bad := congrFun eq (⟨k,by omega⟩ : Fin n)
    simp [run,force] at bad
  | ask x next ih =>
    cases q with
    | zero => exact False.elim bound
    | succ q =>
      let a := answer (force s x k) x
      obtain ⟨w,h,miss⟩ := ih a q (bound a) (force s x k) (k+1) (by omega)
      refine ⟨w,fun i hi => (h i (by omega)).trans (preserves s x k i hi),?_⟩
      rw [run,response s x w k (by omega) h]
      exact miss

theorem sharp (t : Tree (Vertex n)) (q : Nat) (bound : Within t q) (lt : q < n) :
    ∃ s : Vertex n, USO (answer s) ∧ answer s (run (answer s) t) ≠ zero := by
  obtain ⟨s,_,wrong⟩ := defeat t q bound zero 0 (by omega)
  exact ⟨s,legal s,fun e => wrong ((solution _ _).mp e)⟩

#print axioms target_stable
#print axioms complete_prefix
#print axioms legal
#print axioms solution
#print axioms preserves
#print axioms response
#print axioms defeat
#print axioms sharp

end Families168.Example
