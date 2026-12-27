import Std

namespace Matching153

/-- For a replacement path 0, …, 2l+1, every edge is available except
    that edge 0--1 reads the old input bit x. An optional chord joins 1--4. -/
def along (i j : Nat) := i+1 = j ∨ j+1 = i
def chord (i j : Nat) := (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1)
def available (x extra : Prop) (i j : Nat) :=
  (along i j ∧ (i = 0 ∨ j = 0 → x)) ∨ (extra ∧ chord i j)

def outer (i : Nat) := if i%2 = 0 then i+1 else i-1
def inner (i : Nat) := if i%2 = 0 then i-1 else i+1
def detour (i : Nat) := if 1 ≤ i ∧ i ≤ 4 then 5-i else inner i

def paired (lo hi : Nat) (x extra : Prop) (f : Nat → Nat) :=
  ∀ i, lo ≤ i → i ≤ hi →
    lo ≤ f i ∧ f i ≤ hi ∧ f (f i) = i ∧ available x extra i (f i)

theorem outer_pairs (l : Nat) (extra : Prop) : paired 0 (2*l+1) True extra outer := by
  intro i _ hi
  refine ⟨Nat.zero_le _, ?_, ?_, Or.inl ⟨?_, fun _ => trivial⟩⟩
  · unfold outer; split <;> omega
  · unfold outer; split <;> (try split) <;> omega
  · unfold along outer; split <;> omega

theorem inner_pairs (l : Nat) (x extra : Prop) : paired 1 (2*l) x extra inner := by
  intro i lo hi
  refine ⟨?_, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
  · unfold inner; split <;> omega
  · unfold inner; split <;> omega
  · unfold inner; split <;> (try split) <;> omega
  · unfold along inner; split <;> omega
  · intro h; unfold inner at h; split at h <;> omega

theorem chord_pairs (l : Nat) (hl : 2 ≤ l) (x : Prop) : paired 1 (2*l) x True detour := by
  intro i lo hi
  by_cases h : i ≤ 4
  · have hd : detour i = 5-i := by simp [detour, lo, h]
    rw [hd, show detour (5-i) = i by unfold detour; split <;> omega]
    refine ⟨by omega, by omega, rfl, ?_⟩
    by_cases z : i = 1 ∨ i = 4
    · exact Or.inr ⟨trivial, by unfold chord; omega⟩
    · exact Or.inl ⟨by unfold along; omega, by intro; omega⟩
  · have h1 : detour i = inner i := by simp [detour, h]
    have h2 : detour (inner i) = inner (inner i) := by
      have more : ¬inner i ≤ 4 := by unfold inner; split <;> omega
      simp [detour, more]
    rw [h1, h2]
    exact inner_pairs l x True i lo hi

/-- The two alternating matchings together use every path edge, and neither
    uses the chord. The third matching uses the chord. -/
theorem used_and_omitted (l i : Nat) (hi : i ≤ 2*l) :
    ((outer i = i+1 ∧ ¬(1 ≤ i ∧ i < 2*l ∧ inner i = i+1)) ∨
      (outer i ≠ i+1 ∧ 1 ≤ i ∧ i < 2*l ∧ inner i = i+1)) ∧
    outer 1 ≠ 4 ∧ inner 1 ≠ 4 ∧ detour 1 = 4 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  unfold outer inner
  split <;> omega

/-- Every new vertex has the cut membership of the old right endpoint. -/
def mark (u v : Prop) (i : Nat) := if i = 0 then u else v

theorem cut (u v x extra : Prop) (old : x → (u ↔ v)) (i j : Nat)
    (h : available x extra i j) : mark u v i ↔ mark u v j := by
  by_cases hi : i = 0
  · have hj : j ≠ 0 := by unfold available along chord at h; grind
    have hx : x := by unfold available chord at h; grind
    simpa [mark, hi, hj] using old hx
  · by_cases hj : j = 0
    · have hx : x := by unfold available chord at h; grind
      simpa [mark, hi, hj] using (old hx).symm
    · simp [mark,hi,hj]

theorem balance (L R l : Nat) (h : R = L+1) : R+l = L+l+1 := by omega

#print axioms outer_pairs
#print axioms inner_pairs
#print axioms chord_pairs
#print axioms used_and_omitted
#print axioms cut
#print axioms balance
end Matching153
