import Std

/- Positions act on residual targets. In the application the map for v is x ↦ x - v.
   Counts are positional, so equal maps can occur several times. -/
namespace Occurrences
variable {A : Type} [DecidableEq A] (z : A)

def hit : List (A → A) → A → List Bool → Int
  | f :: fs, x, b :: bs => hit fs (if b then f x else x) bs
  | [], x, [] => if x = z then 1 else 0
  | _, _, _ => 0

def alternating : Nat → (List Bool → Int) → Int
  | 0, F => F []
  | d + 1, F => alternating d (fun bs => F (true :: bs)) -
                 alternating d (fun bs => F (false :: bs))

def signed : List (A → A) → A → Int
  | [], x => if x = z then 1 else 0
  | f :: fs, x => signed fs (f x) - signed fs x

def ways : List (A → A) → A → Nat
  | [], x => if x = z then 1 else 0
  | f :: fs, x => ways fs (f x) + ways fs x

theorem difference_eq_signed (fs : List (A → A)) (x : A) :
    alternating fs.length (hit z fs x) = signed z fs x := by
  induction fs generalizing x with
  | nil => simp [alternating, hit, signed]
  | cons f fs ih => simp [alternating, hit, signed, ih]

theorem zero_ways (fs : List (A → A)) (x : A) (h : ways z fs x = 0) :
    signed z fs x = 0 := by
  induction fs generalizing x with
  | nil => simpa [ways, signed] using h
  | cons f fs ih =>
    simp only [ways, Nat.add_eq_zero_iff] at h
    rw [signed, ih (f x) h.1, ih x h.2, Int.sub_zero]

variable {p c : Int} {S : List (A → A)}

theorem extra_kills (cert : ∀ x, signed z S x % p = c)
    (extra : List (A → A)) (ne : extra ≠ []) (x : A) :
    signed z (extra ++ S) x % p = 0 := by
  induction extra generalizing x with
  | nil => contradiction
  | cons f fs ih =>
    rw [List.cons_append, signed, Int.sub_emod]
    by_cases e : fs = []
    · simp [e, cert]
    · simp [ih e]

theorem many_ways (cert : ∀ x, signed z S x % p = c) (hc : c ≠ 0)
    (extra : List (A → A)) (x : A) :
    2 ^ extra.length ≤ ways z (extra ++ S) x := by
  induction extra generalizing x with
  | nil =>
    have h : ways z S x ≠ 0 := by
      intro h0
      apply hc
      rw [← cert x, zero_ways z S x h0]
      simp
    simp only [List.length_nil, Nat.pow_zero, List.nil_append]
    omega
  | cons f fs ih =>
    rw [List.length_cons, Nat.pow_succ, List.cons_append, ways]
    have h₁ := ih (f x)
    have h₂ := ih x
    omega

/-- Coefficients are full alternating differences on sublists, setting every
    other selector to false. This predicate uses no polynomial library. -/
def degreeExactly (m : List (A → A)) (x : A) (p : Int) (D : Nat) : Prop :=
  (∀ r : List (A → A), r.Sublist m → D < r.length →
    alternating r.length (hit z r x) % p = 0) ∧
  (∃ r : List (A → A), r.Sublist m ∧ r.length = D ∧
    alternating r.length (hit z r x) % p ≠ 0)

theorem degree_of_cert {m : List (A → A)} (sub : S.Sublist m)
    (cert : ∀ x, signed z S x % p = c) (hc : c ≠ 0)
    (upper : ∀ r : List (A → A), r.Sublist m → S.length < r.length →
      ∀ y, signed z r y % p = 0) (x : A) :
    degreeExactly z m x p S.length := by
  constructor
  · intro r hr hd
    rw [difference_eq_signed, upper r hr hd x]
  · refine ⟨S, sub, rfl, ?_⟩
    rw [difference_eq_signed, cert x]
    exact hc

#print axioms difference_eq_signed
#print axioms zero_ways
#print axioms extra_kills
#print axioms many_ways
#print axioms degree_of_cert
end Occurrences
