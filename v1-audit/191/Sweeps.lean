import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring

/- One step pairs a rightward move with an extra leftward return move.
   The marked choice has integer update y + 1 = A*x. -/
namespace Sweeps

inductive Reach (A X : ℕ) : ℕ → ℕ → Prop
  | start : Reach A X 0 X
  | blank {t x} : Reach A X t x → Reach A X (t+1) (x*A)
  | mark {t x y} : Reach A X t x → y + 1 = x*A → Reach A X (t+1) y

variable {A X t x m a d : ℕ}

theorem positive (ha : 2 ≤ A) (hx : 0 < X) (h : Reach A X t x) : 0 < x := by
  induction h with
  | start => exact hx
  | blank _ ih => exact Nat.mul_pos ih (by omega)
  | @mark t x y _ eq ih =>
    have h2 : 2 ≤ x*A := Nat.le_trans ha (Nat.le_mul_of_pos_left A ih)
    omega

theorem pad (h : Reach A X t x) (j : ℕ) : Reach A X (t+j) (x*A^j) := by
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ, ← Nat.mul_assoc]; exact .blank ih

theorem block (ha : 2 ≤ A) (hx : 0 < X) (h : Reach A X t x) (hd : 0 < d) :
    ∃ y, Reach A X (t+d) y ∧ y+1=x*A^d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have pos := positive ha hx (pad h j)
  have pos' : 0 < x*A^j*A := Nat.mul_pos pos (by omega)
  exact ⟨x*A^j*A-1, .mark (pad h j) (by omega), by rw [pow_succ, ← Nat.mul_assoc]; omega⟩

theorem repeat_power (A : ℕ) (hm : 0 < m) :
    ∃ a d : ℕ, 0 < d ∧ a+d ≤ m ∧ A^(a+d) ≡ A^a [MOD m] := by
  let f : Fin (m+1) → Fin m := fun i => ⟨A^i.val % m, Nat.mod_lt _ hm⟩
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have he : A^i.val ≡ A^j.val [MOD m] := congrArg Fin.val e
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => ne (Fin.ext h)) with h|h
  · exact ⟨i.val,j.val-i.val,by omega,by omega,by rw [Nat.add_sub_of_le h.le]; exact he.symm⟩
  · exact ⟨j.val,i.val-j.val,by omega,by omega,by rw [Nat.add_sub_of_le h.le]; exact he⟩

theorem blocks (ha : 2 ≤ A) (hx : 0 < X) (hd : 0 < d)
    (period : A^(a+d) ≡ A^a [MOD m]) (k : ℕ) :
    ∃ y, Reach A X (k*d) y ∧ (y+k)*A^a ≡ X*A^a [MOD m] := by
  induction k with
  | zero => exact ⟨X, by simpa using (Reach.start (A:=A) (X:=X)), Nat.ModEq.refl _⟩
  | succ k ih =>
    obtain ⟨x,hx',old⟩ := ih
    obtain ⟨y,reach,eq⟩ := block ha hx hx' hd
    refine ⟨y, by rw [Nat.succ_mul]; exact reach, ?_⟩
    calc
      (y+(k+1))*A^a = x*A^(a+d) + k*A^a := by rw [pow_add, show y+(k+1) = y+1+k by omega, eq]; ring
      _ ≡ x*A^a + k*A^a [MOD m] := (period.mul_left x).add (Nat.ModEq.refl _)
      _ = (x+k)*A^a := by ring
      _ ≡ X*A^a [MOD m] := old

theorem residue (ha : 2 ≤ A) (hx : 0 < X) (hm : 0 < m) :
    ∃ t y, t ≤ m*m ∧ Reach A X t y ∧ m ∣ y ∧ 0 < y := by
  obtain ⟨a,d,hd,le,period⟩ := repeat_power A hm
  obtain ⟨y,h,cong⟩ := blocks ha hx hd period (X%m)
  have endpt : y*A^a ≡ 0 [MOD m] := by
    have c := cong.trans ((Nat.mod_modEq X m).mul_right (A^a)).symm
    rw [Nat.add_mul, Nat.add_comm] at c
    exact (Nat.ModEq.refl ((X%m)*A^a)).add_left_cancel (by simpa using c)
  refine ⟨X%m*d+a, y*A^a, ?_, pad h a, Nat.modEq_zero_iff_dvd.mp endpt, positive ha hx (pad h a)⟩
  calc
    X%m*d+a ≤ m*d+m*a := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mod_lt _ hm).le)
      (Nat.le_mul_of_pos_left _ hm)
    _ = m*(a+d) := by ring
    _ ≤ m*m := Nat.mul_le_mul_left _ le

#print axioms positive
#print axioms pad
#print axioms block
#print axioms repeat_power
#print axioms blocks
#print axioms residue

/- A fixed row r of the suffix and column c of the prefix. In the
   unwrapped basis the last switch is diag(P,2) and the return step
   is diag(1,A). The outgoing step has top row (A,-K*bit). -/
def entry (P r₀ r₁ u v : ℤ) := r₀ * P * u + 2*r₁*v

theorem paired (P r₀ r₁ u v K c₁ bit B : ℤ) :
    entry P r₀ r₁ (u*B - K*c₁*bit) (v*B) =
      entry P r₀ r₁ u v * B - (r₀*P*K*c₁)*bit := by
  unfold entry
  ring

/-- The same sequence of choices multiplies every entry by the same
    positive integer. The initial scalar identity is a hypothesis. -/
theorem all_entries {ι : Type} (C : ι → ℤ) (realized : ℕ → (ι → ℤ) → Prop)
    (start : realized 0 (fun i => (X:ℤ)*C i))
    (next : ∀ j f, realized j f → ∀ b : ℕ, b ≤ 1 →
      realized (j+1) (fun i => f i * (A:ℤ) - C i * b))
    (reach : Reach A X t x) : realized t (fun i => (x:ℤ)*C i) := by
  induction reach with
  | start => exact start
  | @blank t y _ ih =>
    convert next _ _ ih 0 (by decide) using 1
    funext i
    push_cast
    ring
  | @mark t y z _ he ih =>
    convert next _ _ ih 1 (by decide) using 1
    funext i
    have eq : (z:ℤ)+1 = (y:ℤ)*A := by exact_mod_cast he
    rw [show (z:ℤ) = (y:ℤ)*A - 1 by omega]
    ring

#print axioms paired
#print axioms all_entries
end Sweeps
