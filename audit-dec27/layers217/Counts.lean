import Std

namespace Layers217

/-- For a fixed input direction, use 0,1,2 for the ordered pairs
    (0,0), (0,1), (1,1) at a bottom gate. Only state 1 contributes. -/
def ordered (a : Nat) : List Nat → Prop
  | [] => a ≤ 2
  | b::xs => a ≤ b ∧ ordered b xs

def change (a b : Nat) := if decide (a = 1) = decide (b = 1) then 0 else 1

/-- The empty tail counts the return to zero after the last point. -/
def jumps (a : Nat) : List Nat → Nat
  | [] => change a 2
  | b::xs => change a b + jumps b xs

theorem at_most_twice (a : Nat) (xs : List Nat) (h : ordered a xs) :
    a + jumps a xs ≤ 2 := by
  induction xs generalizing a with
  | nil =>
    change a ≤ 2 at h
    simp [jumps,change]
    split <;> omega
  | cons b xs ih =>
    obtain ⟨inc,rest⟩ := h
    have budget := ih b rest
    have use : a + change a b ≤ b := by
      by_cases eq : a = b
      · subst b; simp [change]
      · unfold change; split <;> omega
    rw [jumps]
    omega

/-- When the two sentinel steps are required, there is no slack for
    odd n at minimum fanout and one unit at even n. -/
theorem tight_budget (q n used : Nat) (qeq : q = n/2) (required : n+1 ≤ used)
    (available : used ≤ 2*(q+1)) :
    (n = 2*q+1 → used = n+1) ∧ (n = 2*q → used ≤ n+2) := by omega

theorem bit_cost (n q d gates : Nat) (qeq : q = n/2) (edges : n-1 ≤ 2*gates)
    (sentinel : d = 0 → n+1 ≤ 2*gates) :
    q ≤ gates ∧ q+1 ≤ d + gates ∧ (d = 0 → q+1 ≤ gates) := by omega

/-- Two disjoint endpoint collisions at an even tight coordinate take
    more than the single available unit of slack. -/
theorem no_two_collisions (q f g middle u v : Nat) (first : 1 ≤ f) (next : 1 ≤ g)
    (before : 1 ≤ u) (last : 1 ≤ v) (inside : 2*q-3 ≤ middle)
    (left : f = 1 → 2 ≤ g) (right : v = 1 → 2 ≤ u)
    (budget : f+g+middle+u+v ≤ 2*(q+1)) : False := by omega

theorem no_three_at_one_step (q rest selected : Nat) (others : 2*q ≤ rest)
    (wrong : 3 ≤ selected) (budget : rest+selected ≤ 2*(q+1)) : False := by omega

/-- A gate required to supply the unique change cannot have
    that same change at the opposite parity. -/
theorem translated (sign on first : Bool) (here : (sign == on) = first)
    (there : (sign == on) = !first) : False := by
  rw [here] at there
  cases first <;> contradiction

/-- A maximal chain assigns positive direct coefficients to falls,
    and negative coefficients to rises. -/
def need (p q a b r : Nat) := r + min a q + min b p

theorem cases_for_need (p q a b r : Nat) (total : a+b+r = p+q) :
    need p q a b r =
      if q ≤ a then q+b+r else if p ≤ b then p+a+r else p+q := by
  unfold need
  split <;> (try split) <;> omega

theorem absent_bound (p q a b c r : Nat) (total : a+b+c = p+q)
    (half : q ≤ p) (missing : r ≤ c) :
    q + min r p ≤ need p q a b c := by unfold need; omega

theorem parity_even_terms (u v w : Nat) :
    (u : Int) - v + 2*v + w - 2*((u+v+w : Nat)/2 : Nat) =
      ((u+v+w : Nat)%2 : Nat) := by omega

theorem parity_odd_terms (u v w : Nat) :
    (u : Int) - v - 2*u - w + 2*((u+v+w+1 : Nat)/2 : Nat) =
      ((u+v+w : Nat)%2 : Nat) := by omega

theorem small_direct_perturbation (n a b : Nat) (size : a+b ≤ n) (odd : Bool) :
    (n+1 : Int) ≤ (if odd then 2*(n : Int)+2 else 0)+(a : Int)-b ↔ odd = true := by
  cases odd <;> simp <;> omega

/-- With a odd, one initial outside bit frees the first rise before
    any private gate can turn on. The reverse argument counts falls. -/
theorem available_slots (q a : Nat) (small : a ≤ 2*q) :
    (if a % 2 = 0 then q-a/2 else 1+(q-(a+1)/2)) = q-a/2 := by
  split <;> omega

theorem private_bound (q a b pos neg : Nat) (many : q ≤ a+b) (room : a+b ≤ 2*q)
    (positive : a+min b (q-a/2) ≤ pos) (negative : b+min a (q-b/2) ≤ neg) :
    q + (a+b) ≤ pos + neg := by omega

/-- The two costs add because only gate arguments are charged.
    A missing coordinate outside the tight set costs one extra. -/
theorem total_wires (n q r t gates inputs wires : Nat) (tight : t ≤ r)
    (incidence : n*(q+1)+(r-t) ≤ inputs) (bottom : q+t ≤ gates)
    (count : inputs+gates ≤ wires) : n*(q+1)+q+r ≤ wires := by omega

theorem construction_wires (n q r : Nat) (eligible : r ≤ n) :
    n*q+r+(n-r)+(q+r) = n*(q+1)+q+r := by rw [Nat.mul_add,Nat.mul_one]; omega

end Layers217

#print axioms Layers217.at_most_twice
#print axioms Layers217.tight_budget
#print axioms Layers217.bit_cost
#print axioms Layers217.no_two_collisions
#print axioms Layers217.no_three_at_one_step
#print axioms Layers217.translated
#print axioms Layers217.cases_for_need
#print axioms Layers217.absent_bound
#print axioms Layers217.parity_even_terms
#print axioms Layers217.parity_odd_terms
#print axioms Layers217.small_direct_perturbation
#print axioms Layers217.available_slots
#print axioms Layers217.private_bound
#print axioms Layers217.total_wires
#print axioms Layers217.construction_wires
