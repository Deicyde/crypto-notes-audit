import Mathlib.Tactic.Ring

namespace Compact

variable {α : Type}

/-- Each concatenation boundary is forced by the component lengths. -/
theorem splitAll (rows : List (List α × List α))
    (balanced : ∀ r ∈ rows, r.1.length = r.2.length) :
    rows.flatMap Prod.fst = rows.flatMap Prod.snd ↔ ∀ r ∈ rows, r.1 = r.2 := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    have h := balanced r (by simp)
    have rest := ih (fun s hs => balanced s (by simp [hs]))
    rw [List.flatMap_cons, List.flatMap_cons, List.forall_mem_cons, ← rest]
    constructor
    · intro eq
      exact ⟨List.append_inj_left eq h, List.append_inj_right eq h⟩
    · rintro ⟨e, f⟩
      rw [e, f]

/-- For adjacent border indices, r is the sum of the three entries of P. -/
theorem border (m r x y : ℤ) (a l v b w t : List α)
    (ha : (a.length : ℤ) = x-m) (hl : (l.length : ℤ) = r-y)
    (hv : (v.length : ℤ) = r-x-1) (hb : (b.length : ℤ) = y-m)
    (hw : (w.length : ℤ) = r-x) (ht : (t.length : ℤ) = r-y-1)
    (c d : α) :
    (a ++ c :: v).length = (l ++ b).length ∧
    (w ++ a).length = (b ++ d :: t).length := by
  simp only [List.length_append, List.length_cons]
  omega

theorem divisor (X Y Z₁ Z₂ : List α) (a b : α) (h : X.length = Y.length) :
    (a :: X ++ Z₁).length = (Z₁ ++ a :: Y).length ∧
    (Z₂ ++ b :: Y).length = (b :: X ++ Z₂).length := by
  simp only [List.length_append, List.length_cons]
  omega

/-- An output variable and one large square suffice, including t=0. -/
theorem shifted (K t s : ℕ) :
    s + 2*K*t + K^2 = (K+t)^2 ↔ s = t^2 := by
  rw [show (K+t)^2 = t^2 + 2*K*t + K^2 by ring]
  omega

theorem squareGate (K : ℕ) (test : ℕ → ℕ → Prop)
    (exactTest : ∀ u v, K ≤ u → (test u v ↔ v = u^2)) (t s : ℕ) :
    test (K+t) (s + 2*K*t + K^2) ↔ s = t^2 := by
  rw [exactTest _ _ (by omega), shifted]

theorem product (x y w : ℕ) :
    2*w + x^2 + y^2 = (x+y)^2 ↔ w = x*y := by
  rw [show (x+y)^2 = 2*(x*y) + x^2 + y^2 by ring]
  omega

theorem nextBit (x k v : ℕ) (h : v = x^k) :
    v^2 = x^(2*k) ∧ v^2*x = x^(2*k+1) := by
  rw [h, Nat.mul_comm 2 k, pow_succ x (k*2), pow_mul]
  exact ⟨rfl,rfl⟩

/-- A compact certificate for real words at enormous prescribed lengths. -/
def Boundary (W : List α) (i : ℤ) (a : α) : Prop :=
  ∃ U V L : List α, (U.length : ℤ) = i ∧ W = U ++ a :: V ∧ W = L ++ U

theorem inheritBoundary {W H : List α} {i : ℤ} {a : α} (h : Boundary W i a)
    {P Q : List α} (hp : H = P ++ W) (hq : H = W ++ Q) : Boundary H i a := by
  obtain ⟨U,V,L,len,r,s⟩ := h
  exact ⟨U,V++Q,P++L,len,by rw [hq,r]; simp, by rw [hp,s,List.append_assoc]⟩

theorem enclose (U : List α) (a : α) (n : ℤ) (h : 2*(U.length : ℤ) < n) :
    ∃ W P Q : List α, (W.length : ℤ) = n ∧ W = P ++ U ∧ W = U ++ Q ∧ Boundary W U.length a := by
  let F := List.replicate (n - 2*U.length - 1).toNat a
  refine ⟨U ++ a :: (F ++ U),U ++ a :: F,a :: (F ++ U),?_,by simp,rfl,?_⟩
  · simp only [F, List.length_append, List.length_cons, List.length_replicate]
    omega
  · exact ⟨U,F++U,U ++ a :: F,rfl,rfl,by simp⟩

def CanMake (α : Type) (m x y z : ℤ) : Prop :=
  ∀ a b c : α, ∃ W : List α, (W.length : ℤ) = x+y+z-m ∧
    Boundary W (x-m) a ∧ Boundary W (y-m) b ∧ Boundary W (z-m) c

def Check (m x y z : ℤ) : ℕ → Prop
  | 0 => z ≥ m ∧ 2*z-y < m ∧ 2*y-x < m ∧ x-y-z < m
  | k+1 => Check m y z (x-y-z) k

theorem realize (m x y z : ℤ) (k : ℕ) (cert : Check m x y z k) : CanMake α m x y z := by
  induction k generalizing x y z with
  | zero =>
    simp only [Check] at cert
    intro a b c
    let U := List.replicate (z-m).toNat a
    have length : (U.length : ℤ) = z-m := by simp only [U,List.length_replicate]; omega
    obtain ⟨B,P,Q,lB,_,_,cB⟩ := enclose U c (y-m) (by omega)
    obtain ⟨A,R,T,lA,h₁,h₂,bA⟩ := enclose B b (x-m) (by omega)
    obtain ⟨W,L,M,lW,h₃,h₄,aW⟩ := enclose A a (x+y+z-m) (by omega)
    rw [length] at cB
    rw [lB] at bA
    rw [lA] at aW
    exact ⟨W,lW,aW,inheritBoundary bA h₃ h₄,
      inheritBoundary (inheritBoundary cB h₁ h₂) h₃ h₄⟩
  | succ k ih =>
    intro a b c
    obtain ⟨W,n,hb,hc,U,V,L,lU,e,f⟩ := ih y z (x-y-z) cert b c a
    have q : L ++ W = W ++ a :: V := by
      calc L ++ W = L ++ (U ++ a :: V) := congrArg (L ++ ·) e
           _ = W ++ a :: V := by rw [← List.append_assoc, ← f]
    refine ⟨L ++ W, ?_, ⟨W,V,L,by omega,q,rfl⟩,
      inheritBoundary hb rfl q, inheritBoundary hc rfl q⟩
    have s := congrArg List.length f
    rw [List.length_append] at s ⊢
    omega

def passes (m x y z : ℤ) : ℕ → Bool
  | 0 => decide (z ≥ m ∧ 2*z-y < m ∧ 2*y-x < m ∧ x-y-z < m)
  | k+1 => passes m y z (x-y-z) k

theorem passes_check (m x y z : ℤ) (k : ℕ) :
    passes m x y z k = true → Check m x y z k := by
  induction k generalizing x y z with
  | zero => simp [passes,Check]
  | succ k ih => exact ih y z (x-y-z)

abbrev Triple := ℤ × ℤ × ℤ

def nine (x y z : ℤ) : List Triple :=
  [z,z+1,z+2].flatMap fun w => [(x,y,w),(x+w,x-w,2*y+w-x),(y+w,x-y,y-w)]

def valid (t slack y z : ℤ) : Bool :=
  let u := 20000000000000 + t
  (nine (u^2 + slack) y z).all fun P => passes (300*u) P.1 P.2.1 P.2.2 39

theorem all_words (t slack y z : ℤ) (ok : valid t slack y z = true) :
    let u := 20000000000000 + t
    ∀ P ∈ nine (u^2 + slack) y z, CanMake α (300*u) P.1 P.2.1 P.2.2 := by
  simp only [valid,List.all_eq_true] at ok
  intro u P h
  exact realize _ _ _ _ 39 (passes_check _ _ _ _ _ (ok P h))

theorem sample0 :
    valid 0 193293421728000000000000000 322567114696000000000000000
      175376196116000000000000000 = true := by decide +kernel

theorem sample1 :
    valid 1 193293421727989664671086399 322567114696016128355734800
      175376196116008768809805800 = true := by decide +kernel

#print axioms passes_check
#print axioms all_words
#print axioms sample0
#print axioms sample1

#print axioms inheritBoundary
#print axioms enclose
#print axioms realize

#print axioms splitAll
#print axioms border
#print axioms divisor
#print axioms shifted
#print axioms squareGate
#print axioms product
#print axioms nextBit

end Compact
