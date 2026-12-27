import Padding
import GraphIsomorphism.Definitions

namespace PaddingAudit
open Complexity GraphIsomorphism
open scoped Classical

noncomputable section

def blank (n : ℕ) : GraphPair := ⟨n, ⊥, ⊥⟩

theorem table {n : ℕ} {β : Type} [Coded β] (f : Fin n → β) (k : ℕ)
    (h : ∀ i, (enc (f i)).size ≤ k) :
    (enc f).size ≤ n * (2*n + k + 2) + 1 := by
  let pairs := (allOf (Fin n)).map fun i => (⟨i, f i⟩ : Σ _ : Fin n, β)
  have bound : ∀ p ∈ pairs, (enc p).size ≤ 2*n + k + 1 := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    change (enc i.val).size + (enc (f i)).size + 1 ≤ _
    rw [size_enc_nat]
    have := h i
    have := i.isLt
    omega
  change (enc pairs).size ≤ _
  have len : pairs.length = n := by simp only [pairs, List.length_map, length_allOf, Nat.card_fin]
  have b := size_enc_list_le bound
  rw [len] at b
  exact b

theorem graph_size {n : ℕ} (G : SimpleGraph (Fin n)) :
    (enc G).size ≤ n * (2*n + (n * (2*n + 3 + 2) + 1) + 2) + 1 := by
  change (enc (fun i j => decide (G.Adj i j))).size ≤ _
  apply table
  intro i
  apply table
  intro j
  cases decide (G.Adj i j) <;> decide

theorem input_bound (n : ℕ) :
    codeLength (blank n) + n + 1 ≤ (n+2)^5 := by
  rw [codeLength_eq]
  let G : SimpleGraph (Fin n) := ⊥
  change (enc n).size + ((enc G).size + (enc G).size + 1) + 1 + n + 1 ≤ _
  rw [size_enc_nat]
  have b := graph_size G
  nlinarith [Nat.zero_le (n^3), Nat.zero_le (n^4), Nat.zero_le (n^5)]

def fast (I : GraphPair) := I.1 ^ Nat.log 2 (max 2 I.2.1.maxDegree)

theorem blank_fast (n : ℕ) : fast (blank n) = n := by
  have aux (I : GraphPair) (e : I.2.1 = ⊥) : fast I = I.1 := by
    have z : I.2.1.maxDegree = 0 := SimpleGraph.maxDegree_eq_zero_iff.mpr e
    unfold fast
    rw [z, show Nat.log 2 (max 2 0) = 1 by decide, pow_one]
  exact aux (blank n) rfl

/-- For any proposed polynomial exponent, give an explicit pair of
    edgeless graphs for which that exponent is insufficient. -/
theorem beats (c : ℕ) :
    let n := 2^(10*c+2)
    (codeLength (blank n) + fast (blank n) + 1)^c < n ^ Nat.log 2 n := by
  intro n
  have big : 2 ≤ n := by
    exact le_trans (by decide : 2 ≤ 2^2) (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have log : Nat.log 2 n = 10*c+2 := Nat.log_pow (by decide : 1 < 2) _
  rw [blank_fast, log]
  calc
    _ ≤ ((n+2)^5)^c := Nat.pow_le_pow_left (input_bound n) _
    _ ≤ ((n^2)^5)^c := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) _) _
    _ = n^(10*c) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ < _ := Nat.pow_lt_pow_right (by omega) (by omega)

/-- Apply the machine construction to any total padded graph tester,
    including the one in the proof of Corollary 1.2. -/
theorem fails_fast {f : GraphPair → Bool}
    (h : PTime (paddedBy fun I : GraphPair => I.1 ^ Nat.log 2 I.1) f) :
    ∃ U : TuringMachine, (∀ I, ∃ s, U.Outputs (encode I) (encode (f I)) s) ∧
      (∀ c : ℕ, let I := blank (2^(10*c+2))
        ∀ y, ¬ U.Outputs (encode I) y ((codeLength I + fast I + 1)^c)) ∧
      (∀ y, ¬ U.Outputs (encode (blank 1024)) y (2^102)) := by
  obtain ⟨U,work⟩ := paid_run (n := fun I : GraphPair => I.1) PTime.self.sigmaFst h
  refine ⟨U, fun I => (work I).1, ?_, ?_⟩
  · intro c I y out
    have lb := (work I).2 y _ out
    have ub : (codeLength I + fast I + 1)^c < I.1 ^ Nat.log 2 I.1 := beats c
    omega
  · intro y out
    have lb := (work (blank 1024)).2 y _ out
    have large (s m : ℕ) (e : m = 1024) : ¬ 2 * (s + 2 * m ^ Nat.log 2 m + 2) < 2^102 := by
      subst m
      have value : Nat.log 2 1024 = 10 := Nat.log_pow (by decide : 1 < 2) 10
      rw [value]
      omega
    exact large (enc (blank 1024)).size (blank 1024).1 rfl lb

/-- No generators and two identical strings of empty letters. -/
def fixed (n : ℕ) : StringInput := ⟨n, [], fun _ => [], fun _ => []⟩

theorem only_one (n : ℕ) :
    (fixed n).isomorphisms = {1} ∧ InGamma 2 (generated (fixed n).generators) := by
  have group : generated (fixed n).generators = ⊥ := by
    unfold generated
    have e : {g | g ∈ (fixed n).generators} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun g => List.not_mem_nil (a := g))
    rw [e, Subgroup.closure_empty]
  constructor
  · ext g
    change (g ∈ generated (fixed n).generators ∧ ∀ p, (fixed n).y (g p) = (fixed n).x p) ↔ g = 1
    rw [group, Subgroup.mem_bot]
    exact and_iff_left (fun _ => rfl)
  · refine ⟨0, fun _ => ⊤, rfl, ?_, fun i hi => False.elim (by omega)⟩
    apply le_antisymm _ bot_le
    intro g _
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    exact Subgroup.mem_bot.mp (group ▸ g.property : g.val ∈ (⊥ : Subgroup (Equiv.Perm (Fin (fixed n).n))))

theorem string_size (n : ℕ) :
    codeLength (fixed n) + n + 1 ≤ (n+2)^5 := by
  let f : Fin n → List Bool := fun _ => []
  have b := table f 1 (fun _ => le_rfl)
  rw [codeLength_eq]
  change (enc n).size + (1 + ((enc f).size + (enc f).size + 1) + 1) + 1 + n + 1 ≤ _
  rw [size_enc_nat]
  nlinarith [Nat.zero_le (n^3), Nat.zero_le (n^4), Nat.zero_le (n^5)]

theorem fails_strings {f : ∀ I : StringInput, Description I.n}
    (h : PTime (paddedBy fun I : StringInput => I.n ^ Nat.log 2 I.n) f) :
    ∃ U : TuringMachine, (∀ I, ∃ s, U.Outputs (encode I) (encode (f I)) s) ∧
      ∀ c : ℕ, let n := 2^(10*c+2)
        ∀ y, ¬ U.Outputs (encode (fixed n)) y ((codeLength (fixed n) + n + 1)^c) := by
  have hn : PTime enc StringInput.n := PTree.self.fst
  obtain ⟨U,work⟩ := paid_run hn h
  refine ⟨U, fun I => (work I).1, ?_⟩
  intro c n y out
  have lb := (work (fixed n)).2 y _ out
  have big : 2 ≤ n := le_trans (by decide : 2 ≤ 2^2) (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have log : Nat.log 2 n = 10*c+2 := Nat.log_pow (by decide : 1 < 2) _
  have upper : (codeLength (fixed n) + n + 1)^c < n ^ Nat.log 2 n := by
    rw [log]
    calc
      _ ≤ ((n+2)^5)^c := Nat.pow_le_pow_left (string_size n) _
      _ ≤ ((n^2)^5)^c := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) _) _
      _ = n^(10*c) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ < _ := Nat.pow_lt_pow_right (by omega) (by omega)
  change 2 * ((enc (fixed n)).size + 2 * n ^ Nat.log 2 n + 2) < _ at lb
  omega

#print axioms only_one
#print axioms string_size
#print axioms fails_strings

#print axioms input_bound
#print axioms blank_fast
#print axioms beats
#print axioms fails_fast
end
end PaddingAudit
