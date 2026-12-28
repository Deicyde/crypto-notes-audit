import Cube
namespace Private
variable {A : Type} [Zero A] [Sub A] [Add A] [Mul A] [One A] [DecidableEq A]

omit [Add A] [Mul A] [One A] [Sub A] in
theorem weight_zero (n : Nat) (f : Pt → A) :
    weight n f = 0 ↔ ∀ x, x.length = n → f x = 0 := by
  induction n generalizing f with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight, Nat.add_eq_zero_iff, ih, ih]
    constructor
    · rintro ⟨a,b⟩ (_|⟨c,x⟩) hx
      · simp at hx
      simp only [List.length_cons,Nat.succ.injEq] at hx
      cases c
      · exact a _ hx
      · exact b _ hx
    · intro h
      exact ⟨fun x hx => h (false::x) (by simp [hx]),fun x hx => h (true::x) (by simp [hx])⟩

variable (laws : Laws A)
include laws

theorem compare_weights (n : Nat) (f g : Pt → A) :
    let w := weight n (fun x => f x - g x)
    w ≤ weight n f + weight n g ∧
    (w = 0 → weight n f = weight n g) ∧
    (w = weight n f + weight n g → ∀ x, x.length = n → f x = 0 ∨ g x = 0) := by
  induction n generalizing f g with
  | zero =>
    simp [weight,laws.diff]
    by_cases e : f [] = g []
    · simp [e]
      split <;> simp_all
    · by_cases z : f [] = 0
      · have ne : g [] ≠ 0 := fun eq => e (z.trans eq.symm)
        simp [z,ne,Ne.symm ne]
      · by_cases y : g [] = 0 <;> simp [e,z,y]
  | succ n ih =>
    have a := ih (side f false) (side g false)
    have b := ih (side f true) (side g true)
    have join (v : Bool) : side (fun x => f x - g x) v = fun x => side f v x - side g v x := rfl
    dsimp only at a b
    simp only [weight,join]
    refine ⟨by omega, by omega, ?_⟩
    rintro e (_|⟨c,x⟩) hx
    · simp at hx
    simp only [List.length_cons,Nat.succ.injEq] at hx
    cases c
    · exact a.2.2 (by omega) x hx
    · exact b.2.2 (by omega) x hx

theorem support (n d : Nat) (f : Pt → A) (deg : below n (d+1) f)
    (nonempty : weight n f ≠ 0) : 2^n ≤ weight n f * 2^d := by
  induction n generalizing d f with
  | zero =>
    rw [weight] at nonempty ⊢
    split
    · rename_i h
      simp [h] at nonempty
    · rw [Nat.one_mul, Nat.pow_zero]
      exact Nat.pow_pos (by decide)
  | succ n ih =>
    have c := compare_weights laws n (side f true) (side f false)
    change weight n (delta f) ≤ _ ∧ (weight n (delta f) = 0 → _) ∧ _ at c
    rw [below] at deg
    rw [weight] at nonempty ⊢
    rw [Nat.pow_succ]
    by_cases h : weight n (delta f) = 0
    · have e := c.2.1 h
      have a := ih d _ deg.1 (by omega)
      rw [e, Nat.add_mul]
      omega
    · cases d with
      | zero =>
        exact False.elim <| h ((weight_zero n _).mpr (at_zero n _ deg.2.2))
      | succ d =>
        have b := ih d (delta f) deg.2.2 h
        have hi := Nat.mul_le_mul_right (2^d) c.1
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_comm (weight n (side f false))]
        omega

theorem equality_step (n d : Nat) (f : Pt → A) (deg : below (n+1) (d+1+1) f)
    (active : weight n (delta f) ≠ 0)
    (tight : weight (n+1) f * 2^(d+1) = 2^(n+1)) :
    weight n (delta f) * 2^d = 2^n ∧
    ∀ x, x.length=n → side f true x = 0 ∨ side f false x = 0 := by
  rw [below] at deg
  have low := support laws n d _ deg.2.2 active
  have h := compare_weights laws n (side f true) (side f false)
  have upper : weight (n+1) f * 2^d = 2^n := by
    rw [Nat.pow_succ,Nat.pow_succ 2 n,←Nat.mul_assoc] at tight
    omega
  have le : weight (n+1) f ≤ weight n (delta f) :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_of_eq upper) low) (Nat.pow_pos (by decide))
  rw [weight,Nat.add_comm] at le upper
  have eqn : weight n (delta f) = weight n (side f true) + weight n (side f false) :=
    Nat.le_antisymm h.1 le
  exact ⟨eqn ▸ upper,h.2.2 eqn⟩

theorem holes (n : Nat) (fs : List (Pt → A)) (each : ∀ f ∈ fs, below n 2 f)
    (hit : ∃ x, x.length = n ∧ ∀ f ∈ fs, f x ≠ 0) :
    2^n ≤ weight n (prod fs) * 2^fs.length := by
  apply support laws _ _ _ (prod_degree laws n fs each)
  obtain ⟨x,hx,miss⟩ := hit
  exact fun z => (prod_ne laws fs x).mpr miss ((weight_zero n _).mp z x hx)

def equation (e : List A × A) := residual e.1 e.2

theorem at_boundary {n : Nat} (es : List (List A × A))
    (shape : ∀ e ∈ es, e.1.length = n) (card : es.length = (n+1)/2)
    (miss : ∃ x, x.length = n ∧ ∀ e ∈ es, equation e x ≠ 0) :
    2^(n/2) ≤ weight n (prod (es.map equation)) := by
  have each : ∀ f ∈ es.map equation, below n 2 f := by
    intro f hf
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hf
    rw [← shape e mem]
    exact affine laws e.1 e.2
  obtain ⟨x,xlen,all⟩ := miss
  have no : ∀ f ∈ es.map equation, f x ≠ 0 := by
    intro f hf
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hf
    exact all e mem
  have b := holes laws n _ each ⟨x,xlen,no⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^((n+1)/2) from Nat.pow_pos (by decide))
  rw [← Nat.pow_add, show n/2 + (n+1)/2 = n by omega]
  simpa only [List.length_map,card] using b

#print axioms at_boundary
#print axioms weight_zero
#print axioms compare_weights
#print axioms support
#print axioms equality_step
#print axioms holes
end Private
