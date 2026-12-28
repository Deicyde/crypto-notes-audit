import Std

/-! Counting the worlds with a unique violation at one designated vertex.
The linear-algebra bound on any one bit's coverage is supplied separately. -/
namespace Full176
variable {I T : Type}

def reached (S : List I) (hit : I → T → Bool) (t : T) : Bool :=
  S.any (fun i => hit i t)

theorem subadd (p q : T → Bool) (W : List T) :
    (W.filter (fun t => p t || q t)).length ≤ (W.filter p).length + (W.filter q).length := by
  induction W with
  | nil => simp
  | cons z W ih =>
    cases a : p z <;> cases b : q z <;> simp [a,b] <;> omega

theorem union_bound (S : List I) (W : List T) (hit : I → T → Bool) (cost : Nat)
    (few : ∀ i ∈ S, cost * (W.filter (hit i)).length ≤ W.length) :
    cost * (W.filter (reached S hit)).length ≤ S.length * W.length := by
  induction S with
  | nil =>
    have eq : reached ([] : List I) hit = (fun _ => false) := rfl
    have empty : W.filter (reached ([] : List I) hit) = [] := List.filter_eq_nil_iff.mpr (by simp [eq])
    simp [empty]
  | cons i S ih =>
    have first := few i List.mem_cons_self
    have rest := ih fun j h => few j (List.mem_cons_of_mem _ h)
    have count := Nat.mul_le_mul_left cost (subadd (hit i) (reached S hit) W)
    rw [Nat.mul_add] at count
    have eq : reached (i :: S) hit = fun t => hit i t || reached S hit t :=
      funext fun _ => rfl
    rw [eq,List.length_cons,Nat.succ_mul]
    omega

theorem cover_size (S : List I) (W : List T) (hit : I → T → Bool) (cost : Nat)
    (positive : 0 < W.length)
    (every : ∀ w ∈ W, ∃ i ∈ S, hit i w = true)
    (few : ∀ i ∈ S, cost * (W.filter (hit i)).length ≤ W.length) :
    cost ≤ S.length := by
  have all : W.filter (reached S hit) = W :=
    List.filter_eq_self.mpr fun w h => List.any_eq_true.mpr (every w h)
  have bound := union_bound S W hit cost few
  rw [all] at bound
  exact Nat.le_of_mul_le_mul_right bound positive

/-- K possible local addresses and at most Y / 2^ρ allowed tables out
of Y. The independent product of addresses and tables is essential. -/
theorem single_bit (M Y K Z rho : Nat) (half : 2*K ≤ 2^rho) (rare : 2^rho * Z ≤ Y) :
    (2*M) * (K*Z) ≤ M*Y := by
  have eq : (2*M) * (K*Z) = M * ((2*K)*Z) := by
    rw [Nat.mul_comm 2 M,Nat.mul_assoc,Nat.mul_assoc 2 K Z]
  rw [eq]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ half) rare)

#print axioms subadd
#print axioms union_bound
#print axioms cover_size
#print axioms single_bit
end Full176
