import Std
/- Two markers enforce the missing alignment. No assumption on the contents of the four words. -/
namespace AlignmentAudit
variable {α : Type} {a b : α} {X Y R S : List α}

def test (a b : α) (X Y R S : List α) : Prop :=
  (X ++ a :: R) ++ (S ++ b :: Y) = (S ++ a :: Y) ++ (X ++ b :: R)

theorem test_iff (ab : a ≠ b) (xy : X.length = Y.length) (rs : R.length = S.length) :
    test a b X Y R S ↔ X = S ∧ R = Y := by
  constructor
  · intro h
    have aligned : (X ++ a :: R).length = (S ++ a :: Y).length := by simp; omega
    obtain ⟨ha, hb⟩ := List.append_inj h aligned
    have lengths : X.length = S.length := by
      rcases Nat.lt_trichotomy X.length S.length with l | e | g
      · have i := congrArg (fun w : List α => w[X.length]?) ha
        have j := congrArg (fun w : List α => w[X.length]?) hb
        simp [List.getElem?_append_left l] at i j
        exact False.elim (ab (Option.some.inj (i.trans j)))
      · exact e
      · have i := congrArg (fun w : List α => w[S.length]?) ha
        have j := congrArg (fun w : List α => w[S.length]?) hb
        simp [List.getElem?_append_left g] at i j
        exact False.elim (ab (Option.some.inj (i.symm.trans j.symm)))
    obtain ⟨eq, tail⟩ := List.append_inj ha lengths
    exact ⟨eq, (List.cons.inj tail).2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem feasible_iff (ab : a ≠ b) (u v : Nat) :
    (∃ X Y R S : List α, X.length = u ∧ Y.length = u ∧ R.length = v ∧ S.length = v ∧
      test a b X Y R S) ↔ u = v := by
  constructor
  · rintro ⟨X,Y,R,S,hx,hy,hr,hs,t⟩
    have xs := ((test_iff ab (hx.trans hy.symm) (hr.trans hs.symm)).mp t).1
    exact hx.symm.trans ((congrArg List.length xs).trans hs)
  · rintro rfl
    let w := List.replicate u a
    exact ⟨w,w,w,w,by simp [w],by simp [w],by simp [w],by simp [w],rfl⟩

#print axioms test_iff
#print axioms feasible_iff
end AlignmentAudit
