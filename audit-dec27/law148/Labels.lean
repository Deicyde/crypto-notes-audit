import Std
namespace Labels148

abbrev Word := List Bool
abbrev Sequence := Nat → Bool

def unary (b : Sequence) (x : Word) : Bool :=
  decide (x = List.replicate x.length true) && b x.length

def lengths (b : Sequence) (x : Word) : Bool := b x.length

theorem paper_to_lean (b : Sequence) (x : Word) :
    unary b (List.replicate x.length true) = lengths b x := by
  simp [unary,lengths]

theorem lean_to_paper (b : Sequence) (x : Word) :
    unary b x = (decide (x = List.replicate x.length true) && lengths b x) := rfl

theorem witness (b : Sequence) (forced : b 1 = true) :
    unary b [false] = false ∧ lengths b [false] = true := by
  simp [unary,lengths,forced]

/-- The two encodings have very different densities on the whole layer. -/
def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem size (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem length_eq (n : Nat) (x : Word) (hx : x ∈ words n) : x.length = n := by
  induction n generalizing x with
  | zero => simp [words] at hx; simp [hx]
  | succ n ih =>
    simp only [words,List.mem_append,List.mem_map] at hx
    rcases hx with ⟨x,h,rfl⟩ | ⟨x,h,rfl⟩ <;> simp [ih x h]

def sumBits (p : Word → Bool) : List Word → Nat
  | [] => 0
  | x :: xs => (p x).toNat + sumBits p xs

theorem all_count (b : Sequence) (n : Nat) :
    sumBits (lengths b) (words n) = 2^n * (b n).toNat := by
  have eq (xs : List Word) (h : ∀ x ∈ xs, x.length = n) :
      sumBits (lengths b) xs = xs.length * (b n).toNat := by
    induction xs with
    | nil => simp [sumBits]
    | cons x xs ih =>
      rw [sumBits,ih (fun y hy => h y (.tail _ hy)),lengths,h x (.head _),
        List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rw [eq _ (length_eq n),size]

theorem sum_append (p : Word → Bool) (xs ys : List Word) :
    sumBits p (xs ++ ys) = sumBits p xs + sumBits p ys := by
  induction xs with
  | nil => simp [sumBits]
  | cons x xs ih => simp [sumBits,ih,Nat.add_assoc]

theorem no_false (b : Sequence) (xs : List Word) :
    sumBits (unary b) (xs.map (false :: ·)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,sumBits,ih]
    simp [unary,List.replicate_succ]

theorem first_true (b : Sequence) (xs : List Word) :
    sumBits (unary b) (xs.map (true :: ·)) = sumBits (unary (fun n => b (n+1))) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,sumBits,ih,sumBits]
    simp [unary,List.replicate_succ]

theorem unary_count (b : Sequence) (n : Nat) :
    sumBits (unary b) (words n) = (b n).toNat := by
  induction n generalizing b with
  | zero => simp [sumBits,unary,words]
  | succ n ih =>
    rw [words,sum_append,no_false,first_true,ih,Nat.zero_add]

/-- The first n labels are frozen. Extending through length N-1 by
    a chosen value gives at most n exceptions. -/
def exceptions (b : Sequence) (v : Bool) : Nat → Nat
  | 0 => 0
  | k+1 => exceptions b v k + (b k != v).toNat

theorem few_errors (b : Sequence) (v : Bool) (n N : Nat)
    (fixed : ∀ k, n ≤ k → k < N → b k = v) : exceptions b v N ≤ n := by
  suffices aux : exceptions b v N ≤ min n N by omega
  induction N with
  | zero => simp [exceptions]
  | succ k ih =>
    have h := ih (fun i hi h' => fixed i hi (by omega))
    rw [exceptions]
    by_cases hk : n ≤ k
    · rw [fixed k hk (by omega)]
      simp
      omega
    · have small : (b k != v).toNat ≤ 1 := by cases b k <;> cases v <;> decide
      omega

theorem long_block (b : Sequence) (v : Bool) (n bound r : Nat) :
    ∃ c : Sequence, ∃ N > bound, (∀ k < n, c k = b k) ∧
      (∀ d : Sequence, (∀ k < N, d k = c k) → r * exceptions d v N < N) := by
  let N := bound + r*n + 1
  refine ⟨fun k => if k < n then b k else v,N,by unfold N; omega,
    fun k hk => by simp [hk],fun d same => ?_⟩
  have h := few_errors d v n N (fun k hk lt => by rw [same k lt]; simp [Nat.not_lt.mpr hk])
  have := Nat.mul_le_mul_left r h
  unfold N at *
  omega

#print axioms paper_to_lean
#print axioms lean_to_paper
#print axioms witness
#print axioms size
#print axioms length_eq
#print axioms all_count
#print axioms unary_count
#print axioms few_errors
#print axioms long_block
end Labels148
