import Init

/- A finite-bit version of the step from partitions of pairs of shares
   to partitions of inputs. This check does not import the circuit development. -/
namespace Rectangles

variable {I B : Type}
abbrev Bits (I : Type) := I → Bool
abbrev Shares (I : Type) := Bits I × Bits I
abbrev Views (I B : Type) := Bool → Bits I → B

def plus (x y : Bits I) : Bits I := fun i => (x i).xor (y i)
def total (p : Shares I) : Bits I := plus p.1 p.2
def split (s : I → Bool) (x : Bits I) : Shares I :=
  (fun i => if s i then x i else false, fun i => if s i then false else x i)
def delta (s : I → Bool) (p : Shares I) : Bits I :=
  fun i => if s i then p.2 i else p.1 i
def move (c : Bits I) (p : Shares I) : Shares I := (plus p.1 c, plus p.2 c)

/-- The two side tests for membership of q in the product associated to p. -/
def inside (v : Views I B) (p q : Shares I) : Prop :=
  v true (plus q.1 p.2) = v true (total p) ∧
  v false (plus p.1 q.2) = v false (total p)

/-- The two equalities supplied by Combinable.both in Note 143. -/
def square (v : Views I B) : Prop :=
  ∀ p q, inside v p q →
    v true (total q) = v true (plus p.1 q.2) ∧
    v false (total q) = v false (plus q.1 p.2)

/-- Each view fixes the bits held by the opposite side. -/
def known (s : I → Bool) (v : Views I B) : Prop :=
  ∀ b x y, v b x = v b y → ∀ i, s i ≠ b → x i = y i

variable {s : I → Bool} {v : Views I B} {p q u : Shares I}

theorem common_base (h : square v) (hq : inside v p q) (hu : inside v p u) :
    inside v q u := by
  have a := h p (u.1, q.2) ⟨hu.1, hq.2⟩
  have b := h p (q.1, u.2) ⟨hq.1, hu.2⟩
  have c := h p q hq
  exact ⟨a.1.trans c.1.symm, b.2.trans c.2.symm⟩

theorem coincide (h : square v) (hp : inside v p u) (hq : inside v q u) :
    ∀ z, inside v p z ↔ inside v q z := by
  intro z
  have backp := common_base h hp (show inside v p p from ⟨rfl,rfl⟩)
  have backq := common_base h hq (show inside v q q from ⟨rfl,rfl⟩)
  exact ⟨fun hz => common_base h backq (common_base h hp hz),
         fun hz => common_base h backp (common_base h hq hz)⟩

theorem cancel (a b c : Bits I) : plus (plus a c) (plus b c) = plus a b := by
  funext i
  simp only [plus]
  cases a i <;> cases b i <;> cases c i <;> rfl

theorem translates (c : Bits I) : inside v (move c p) (move c q) ↔ inside v p q := by
  simp only [inside, total, move, cancel]

theorem normalizes (k : known s v) (h : inside v p q) :
    move (delta s p) q = split s (total q) := by
  have left (i : I) (hi : s i = false) : q.1 i = p.1 i := by
    have e := k true _ _ h.1 i (by simp [hi])
    simp only [total, plus] at e
    cases e1 : q.1 i <;> cases e2 : p.1 i <;> cases e3 : p.2 i <;>
      simp [e1,e2,e3] at e ⊢
  have right (i : I) (hi : s i = true) : q.2 i = p.2 i := by
    have e := k false _ _ h.2 i (by simp [hi])
    simp only [total, plus] at e
    cases e1 : q.2 i <;> cases e2 : p.2 i <;> cases e3 : p.1 i <;>
      simp [e1,e2,e3] at e ⊢
  apply Prod.ext <;> funext i <;> simp only [move, plus, delta, split, total] <;>
    cases hi : s i <;> simp [left, right, hi]
  cases q.2 i <;> cases p.1 i <;> rfl

/-- Normalization preserves every membership test, even for arbitrary input shares. -/
theorem normalized_block (k : known s v) (p : Shares I) (z : Shares I) :
    (∃ q, inside v p q ∧ move (delta s p) q = z) ↔
      inside v (split s (total p)) z := by
  have e := normalizes k (show inside v p p from ⟨rfl,rfl⟩)
  rw [← e]
  constructor
  · rintro ⟨q,h,rfl⟩
    exact (translates _).2 h
  · intro hz
    have inv : move (delta s p) (move (delta s p) z) = z := by
      apply Prod.ext <;> funext i <;> simp only [move, plus] <;>
        cases z.1 i <;> cases z.2 i <;> cases delta s p i <;> rfl
    refine ⟨move (delta s p) z, ?_, inv⟩
    apply (translates (delta s p)).1
    rwa [inv]

/-- Membership in the normalized rectangle, expressed on the original input. -/
def block (s : I → Bool) (v : Views I B) (x y : Bits I) : Prop :=
  inside v (split s x) (split s y)

theorem partitions (s : I → Bool) (h : square v) :
    (∀ x, block s v x x) ∧
    ∀ x y z, block s v x z → block s v y z → ∀ t, block s v x t ↔ block s v y t :=
  ⟨fun _ => ⟨rfl,rfl⟩, fun _ _ _ hx hy t => coincide h hx hy (split s t)⟩

theorem total_split (s : I → Bool) (x : Bits I) : total (split s x) = x := by
  funext i
  simp only [total, plus, split]
  cases s i <;> cases x i <;> rfl

/-- The sums of the original product are exactly the canonical input block. -/
theorem sums_iff (k : known s v) (p : Shares I) (x : Bits I) :
    (∃ q, inside v p q ∧ total q = x) ↔ block s v (total p) x := by
  unfold block
  rw [← normalized_block k p (split s x)]
  constructor
  · rintro ⟨q, h, rfl⟩
    exact ⟨q, h, normalizes k h⟩
  · rintro ⟨q, h, e⟩
    rw [normalizes k h] at e
    have e' := congrArg total e
    rw [total_split, total_split] at e'
    exact ⟨q,h,e'⟩

#print axioms normalized_block
#print axioms sums_iff
#print axioms partitions
end Rectangles
