import Std

namespace Balance

variable {K : Type} [DecidableEq K]

def flip (s : K → Bool) (k j : K) : Bool := if j = k then !(s j) else s j

def credit (keys : List K) (p s : K → Bool) := keys.countP fun j => s j == p j

omit [DecidableEq K] in
theorem credit_le (keys : List K) (p s : K → Bool) : credit keys p s ≤ keys.length :=
  List.countP_le_length

theorem unchanged (keys : List K) (p s : K → Bool) (k : K) (h : k ∉ keys) :
    credit keys p (flip s k) = credit keys p s := by
  apply List.countP_congr
  intro j hj
  have ne : j ≠ k := fun e => h (e ▸ hj)
  simp [flip, ne]

def point (u v : Bool) : Nat := if u = v then 1 else 0

theorem exchange (keys : List K) (p s : K → Bool) (k : K)
    (unique : keys.Nodup) (hk : k ∈ keys) :
    2 * point (s k) (p k) + credit keys p (flip s k) = 1 + credit keys p s := by
  induction keys with
  | nil => simp at hk
  | cons j js ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    simp only [credit, List.countP_cons, beq_iff_eq]
    by_cases hj : j = k
    · subst j
      have h := unchanged js p s k fresh
      unfold credit at h
      rw [h]
      cases hs : s k <;> cases hp : p k <;> simp [point, flip, hs] <;> omega
    · have m := ih rest ((List.mem_cons.mp hk).resolve_left (Ne.symm hj))
      unfold credit at m
      have e : flip s k j = s j := by simp [flip, hj]
      rw [e]
      omega

def run (p s : K → Bool) : List K → Nat × (K → Bool)
  | [] => (0, s)
  | k :: ks =>
    let r := run p (flip s k) ks
    (point (s k) (p k) + r.1, r.2)

theorem conservation (keys xs : List K) (p s : K → Bool)
    (unique : keys.Nodup) (cover : ∀ k ∈ xs, k ∈ keys) :
    2 * (run p s xs).1 + credit keys p (run p s xs).2 = xs.length + credit keys p s := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons k ks ih =>
    have e := exchange keys p s k unique (cover k (by simp))
    have h := ih (flip s k) (fun j hj => cover j (List.mem_cons_of_mem _ hj))
    simp only [run, List.length_cons]
    omega

theorem two_sided (keys xs : List K) (p s : K → Bool)
    (unique : keys.Nodup) (cover : ∀ k ∈ xs, k ∈ keys) :
    2 * (run p s xs).1 ≤ xs.length + keys.length ∧
    xs.length ≤ 2 * (run p s xs).1 + keys.length := by
  have := conservation keys xs p s unique cover
  have := credit_le keys p s
  have := credit_le keys p (run p s xs).2
  omega

-- The current color at a key can be recomputed from its earlier occurrences.
theorem recompute (p s : K → Bool) (xs : List K) (j : K) :
    (run p s xs).2 j = if xs.count j % 2 = 0 then s j else !(s j) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons k ks ih =>
    simp only [run, ih, List.count_cons]
    by_cases e : k = j
    · subst k
      simp only [flip, ↓reduceIte, beq_self_eq_true]
      split <;> split <;> simp_all <;> omega
    · simp [flip, e, Ne.symm e]

def allKeys : Nat → List (List Bool)
  | 0 => [[]]
  | q + 1 => (allKeys q).map (false :: ·) ++ (allKeys q).map (true :: ·)

theorem key_count (q : Nat) : (allKeys q).length = 2 ^ q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [allKeys, ih, Nat.pow_succ, Nat.mul_two]

theorem key_cover (k : List Bool) (q : Nat) (h : k.length = q) : k ∈ allKeys q := by
  subst q
  induction k with
  | nil => simp [allKeys]
  | cons b bs ih => cases b <;> simp [allKeys, ih]

theorem key_unique (q : Nat) : (allKeys q).Nodup := by
  induction q with
  | zero => simp [allKeys]
  | succ q ih =>
    rw [allKeys, List.nodup_append]
    exact ⟨ih.map _ (fun _ _ h e => h (List.cons.inj e).2),
      ih.map _ (fun _ _ h e => h (List.cons.inj e).2), by
        intro a ha b hb
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
        simp⟩

theorem block (q b : Nat) (xs : List (List Bool)) (p : List Bool → Bool)
    (h : xs.length = 2 ^ b) (cols : ∀ k ∈ xs, k.length = q) :
    let hits := (run p (fun _ => false) xs).1
    2 * hits ≤ 2 ^ b + 2 ^ q ∧ 2 ^ b ≤ 2 * hits + 2 ^ q := by
  have := two_sided (allKeys q) xs p (fun _ => false) (key_unique q)
    (fun k hk => key_cover k q (cols k hk))
  simpa only [h, key_count] using this

#print axioms credit_le
#print axioms unchanged
#print axioms exchange
#print axioms conservation
#print axioms two_sided
#print axioms recompute
#print axioms key_count
#print axioms key_cover
#print axioms key_unique
#print axioms block

end Balance
