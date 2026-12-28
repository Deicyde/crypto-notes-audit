import Std

namespace Audit208

abbrev Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def zeros : (n : Nat) → Cube n
  | 0 => ()
  | n+1 => (false,zeros n)

def wt : (n : Nat) → Cube n → Nat
  | 0, _ => 0
  | n+1, (b,m) => b.toNat + wt n m

/-- Alternating sum. Positions flagged by m vary. Other bits are clamped to z. -/
def alt : (n : Nat) → (Cube n → Int) → Cube n → Cube n → Int
  | 0, f, _, _ => f ()
  | n+1, f, (b,m), (a,z) =>
      if b then alt n (fun x => f (false,x)) m z - alt n (fun x => f (true,x)) m z
      else alt n (fun x => f (a,x)) m z

/-- At the origin the tested quantity is the multilinear coefficient up to sign.
    The threshold k is d+1. Divisibility by 0 means equality to 0. -/
def Low (n k : Nat) (p : Int) (f : Cube n → Int) : Prop :=
  ∀ m, k ≤ wt n m → p ∣ alt n f m (zeros n)

def Faces (n k : Nat) (p : Int) (f : Cube n → Int) : Prop :=
  ∀ m z, wt n m = k → p ∣ alt n f m z

theorem sub_alt (n : Nat) (f g : Cube n → Int) (m z : Cube n) :
    alt n (fun x => f x - g x) m z = alt n f m z - alt n g m z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,m⟩ := m
    obtain ⟨a,z⟩ := z
    cases b <;> simp only [alt, Bool.false_eq_true, ite_false, ite_true, ih] <;> omega

/-- Expanding the fixed bits of a face only uses monomials containing its free bits. -/
theorem on_faces (n k : Nat) (p : Int) (f : Cube n → Int) (h : Low n k p f) :
    ∀ m z, k ≤ wt n m → p ∣ alt n f m z := by
  induction n generalizing k with
  | zero => exact fun m _ hm => h m hm
  | succ n ih =>
    intro ⟨b,m⟩ ⟨a,z⟩ hm
    have h0 : Low n k p (fun x => f (false,x)) := fun t ht =>
      h (false,t) (by simpa [wt] using ht)
    have hd : Low n (k-1) p (fun x => f (false,x) - f (true,x)) := by
      intro t ht
      rw [sub_alt]
      exact h (true,t) (by simp [wt]; omega)
    cases b with
    | false =>
      have hm' : k ≤ wt n m := by simpa [wt] using hm
      have left := ih k _ h0 m z hm'
      cases a with
      | false => exact left
      | true =>
        have diff := ih (k-1) _ hd m z (by omega)
        rw [sub_alt] at diff
        have sub (i j : Int) : i - (i - j) = j := by omega
        simpa [alt,sub] using Int.dvd_sub left diff
    | true =>
      have diff := ih (k-1) _ hd m z (by simp [wt] at hm; omega)
      rw [sub_alt] at diff
      exact diff

/-- A higher difference is obtained by differencing parallel faces. -/
theorem higher (n k : Nat) (p : Int) (f : Cube n → Int) (h : Faces n k p f) :
    ∀ m z, k ≤ wt n m → p ∣ alt n f m z := by
  induction n generalizing k with
  | zero => exact fun m z hm => h m z (by simp [wt] at *; omega)
  | succ n ih =>
    intro ⟨b,m⟩ ⟨a,z⟩ hm
    have side (c : Bool) : Faces n k p (fun x => f (c,x)) :=
      fun t w ht => h (false,t) (c,w) (by simp [wt,ht])
    cases b with
    | false => exact ih k _ (side a) m z (by simpa [wt] using hm)
    | true =>
      cases k with
      | zero =>
        exact Int.dvd_sub (ih 0 _ (side false) m z (Nat.zero_le _))
          (ih 0 _ (side true) m z (Nat.zero_le _))
      | succ k =>
        have hd : Faces n k p (fun x => f (false,x) - f (true,x)) := by
          intro t w ht
          rw [sub_alt]
          exact h (true,t) (a,w) (by simp [wt,ht]; omega)
        have diff := ih k _ hd m z (by simp [wt] at hm; omega)
        rw [sub_alt] at diff
        exact diff

theorem criterion (n k : Nat) (p : Int) (f : Cube n → Int) :
    Low n k p f ↔ Faces n k p f :=
  ⟨fun h m z hm => on_faces n k p f h m z (by omega),
   fun h m hm => higher n k p f h m (zeros n) hm⟩

theorem point (n : Nat) (f : Cube n → Int) (m z : Cube n) (hm : wt n m = 0) :
    alt n f m z = f z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,m⟩ := m
    obtain ⟨a,z⟩ := z
    cases b with
    | false => exact ih _ m z (by simpa [wt] using hm)
    | true => simp [wt] at hm

theorem cap (n d : Nat) (f : Cube n → Int) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (m z : Cube n) (hm : wt n m = d+1) :
    -(2^d : Int) ≤ alt n f m z ∧ alt n f m z ≤ (2^d : Int) := by
  induction n generalizing d with
  | zero => simp [wt] at hm
  | succ n ih =>
    obtain ⟨b,m⟩ := m
    obtain ⟨a,z⟩ := z
    cases b with
    | false => exact ih d (fun x => f (a,x)) (fun x => hf (a,x)) m z (by simpa [wt] using hm)
    | true =>
      have size : wt n m = d := by simp [wt] at hm; omega
      simp only [alt, ite_true]
      cases d with
      | zero =>
        rw [point _ _ _ _ size, point _ _ _ _ size, Int.pow_zero]
        have l := hf (false,z)
        have r := hf (true,z)
        omega
      | succ d =>
        have l := ih d (fun x => f (false,x)) (fun x => hf (false,x)) m z size
        have r := ih d (fun x => f (true,x)) (fun x => hf (true,x)) m z size
        rw [Int.pow_succ]
        omega

theorem constant_cancel (n : Nat) (m z : Cube n) (hm : 0 < wt n m) :
    alt n (fun _ => 1) m z = 0 := by
  induction n with
  | zero => simp [wt] at hm
  | succ n ih =>
    obtain ⟨b,m⟩ := m
    obtain ⟨a,z⟩ := z
    cases b with
    | false => exact ih m z (by simpa [wt] using hm)
    | true => simp [alt]

theorem positive_sign (n : Nat) (f : Cube n → Int) (m z : Cube n) (hm : 0 < wt n m) :
    alt n (fun x => 1 - f x - f x) m z = -2 * alt n f m z := by
  rw [sub_alt,sub_alt,constant_cancel n m z hm]
  omega

/-- No exceptional prime lies beyond the Boolean face bound. -/
theorem large_characteristic (n d : Nat) (p : Int) (hp : (2:Int)^d < p)
    (f : Cube n → Int) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Low n (d+1) p f ↔ Low n (d+1) 0 f := by
  rw [criterion, criterion]
  constructor
  · intro h m z hm
    have div := h m z hm
    obtain ⟨l,u⟩ := cap n d f hf m z hm
    have eq : alt n f m z = 0 := by
      by_cases h1 : 0 < alt n f m z
      · have := Int.le_of_dvd h1 div
        omega
      by_cases h2 : 0 < -alt n f m z
      · have := Int.le_of_dvd h2 (Int.dvd_neg.mpr div)
        omega
      omega
    rw [eq]
    exact Int.dvd_refl _
  · intro h m z hm
    obtain ⟨c,hc⟩ := h m z hm
    rw [hc, Int.zero_mul]
    exact Int.dvd_zero _

#print axioms large_characteristic
#print axioms sub_alt
#print axioms on_faces
#print axioms higher
#print axioms criterion
#print axioms point
#print axioms cap
#print axioms constant_cancel
#print axioms positive_sign

end Audit208
