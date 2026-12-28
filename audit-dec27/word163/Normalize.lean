import SatTimeSpace.Definitions.Classes
import SatTimeSpace.Definitions.Formulas

namespace SatTimeSpace.WidthAudit
open ProofSystems (Clause CNF)
open RAM

/- A read can reach at most one labelled block. We overcount non-reads as
   touching block zero. The label need not be injective (the two halves). -/
def query (P : List Instruction) (label : ℕ → ℕ) (C : Config) : ℕ :=
  match P[C.pc]? with
  | some (.read _ a) => label (C.get a)
  | _ => 0

def trace (P : List Instruction) (label : ℕ → ℕ) (x : List Bool) : ℕ → List ℕ
  | 0 => []
  | t + 1 => query P label (run P x 0 t) :: trace P label x t

theorem unvisited (P : List Instruction) (label : ℕ → ℕ) (x : List Bool)
    {K R : ℕ} (short : K < R) : ∃ j < R, j ∉ trace P label x K := by
  have len : (trace P label x K).length = K := by
    clear short
    induction K with
    | zero => rfl
    | succ t ih => simp only [trace, List.length_cons, ih]
  apply Classical.byContradiction
  intro bad
  have bad : ∀ i < R, i ∈ trace P label x K := fun i hi =>
    Classical.byContradiction fun h => bad ⟨i, hi, h⟩
  have sub : List.range R ⊆ trace P label x K := fun _ mem => bad _ (List.mem_range.mp mem)
  have h := List.nodup_range.length_le_of_subset sub
  rw [List.length_range, len] at h
  exact (Nat.not_lt_of_ge h) short

theorem same_run {P : List Instruction} {label : ℕ → ℕ} {x y : List Bool}
    {K j : ℕ} (fresh : j ∉ trace P label x K) (len : x.length = y.length)
    (same : ∀ p, label p ≠ j → x[p]? = y[p]?) :
    ∀ t ≤ K, run P x 0 t = run P y 0 t := by
  induction K with
  | zero =>
    intro t ht
    have : t = 0 := by omega
    subst t
    rfl
  | succ k ih =>
    rw [trace, List.mem_cons, not_or] at fresh
    intro t ht
    by_cases early : t ≤ k
    · exact ih fresh.2 t early
    have : t = k + 1 := by omega
    subst t
    have prev := ih fresh.2 k (Nat.le_refl k)
    have miss := fresh.1
    simp only [run, ← prev]
    unfold query at miss
    cases e : P[(run P x 0 k).pc]? with
    | none => rfl
    | some i =>
      cases i with
      | read dst a =>
        simp only [e] at miss
        simp only [Instruction.exec, same _ (Ne.symm miss)]
      | length dst => simp only [Instruction.exec, len]
      | _ => rfl

theorem transfer {P : List Instruction} {x y : List Bool} {K t v : ℕ}
    (same : ∀ u ≤ K, run P x 0 u = run P y 0 u)
    (ht : t ≤ K) (hx : RAM.Returns P x 0 v t) : RAM.Returns P y 0 v t := by
  obtain ⟨halt, out, space⟩ := hx
  refine ⟨?_, ?_, fun u hu => ?_⟩
  · rwa [← same t ht]
  · rwa [← same t ht]
  · rw [← same u (Nat.le_trans hu ht)]
    exact space u hu

/- All counts use the actual fixed-width syntax. -/
def taut : Clause ℕ := [(0,true), (0,false), (0,true)]
def fill (k : ℕ) : CNF ℕ := List.replicate k taut
def pad (n r j : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  fill (j * 2^n) ++ φ ++ fill ((2^r - (j+1)) * 2^n)

theorem fill_mem {C : Clause ℕ} {k : ℕ} (h : C ∈ fill k) : C = taut :=
  (List.mem_replicate.mp h).2

theorem fill_size (n : ℕ) : IsFixedSize n (fill (2 ^ n)) := by
  refine ⟨List.length_replicate, fun C h => ?_⟩
  rw [fill_mem h]
  simp [taut, Nat.pow_pos (a := 2) (by decide)]

theorem padded_size {n r j : ℕ} {φ : CNF ℕ}
    (hj : j < 2 ^ r) (h : IsFixedSize n φ) : IsFixedSize (n+r) (pad n r j φ) := by
  have dims : j + 1 + (2^r - (j+1)) = 2^r := by omega
  constructor
  · simp only [pad, fill, List.length_append, List.length_replicate, h.1]
    have e := congrArg (fun a => a * 2^n) dims
    simp only [Nat.add_mul, Nat.one_mul] at e
    rw [e, Nat.pow_add, Nat.mul_comm]
  · intro C mem
    have filler : taut.length = 3 ∧ ∀ l ∈ taut, l.1 < 2 ^ (n+r) := by
      simp [taut, Nat.pow_pos (a := 2) (by decide)]
    simp only [pad, List.mem_append] at mem
    rcases mem with (h₁ | h₂) | h₃
    · exact (fill_mem h₁).symm ▸ filler
    · exact ⟨(h.2 _ h₂).1, fun l h₄ => Nat.lt_of_lt_of_le ((h.2 _ h₂).2 l h₄)
        (Nat.pow_le_pow_right (by decide) (by omega))⟩
    · exact (fill_mem h₃).symm ▸ filler

theorem padded_sat (n r j : ℕ) (φ : CNF ℕ) :
    (pad n r j φ).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨a, fun C hc => h C (by simp [pad, hc])⟩
  · rintro ⟨a, h⟩
    refine ⟨a, fun C mem => ?_⟩
    have ht : taut.Holds a := by
      cases ha : a 0 <;> simp [ProofSystems.Clause.Holds, taut, ha]
    simp only [pad, List.mem_append] at mem
    rcases mem with (h₁ | h₂) | h₃
    · exact (fill_mem h₁).symm ▸ ht
    · exact h _ h₂
    · exact (fill_mem h₃).symm ▸ ht

theorem padded_filler {n r j : ℕ} (hj : j < 2 ^ r) :
    pad n r j (fill (2^n)) = fill (2^(n+r)) := by
  apply (List.eq_replicate_of_mem (a := taut) (l := pad n r j (fill (2^n))) ?_).trans
  · rw [(padded_size hj (fill_size n)).1]; rfl
  · intro C h
    simp only [pad, List.mem_append] at h
    rcases h with (h₁ | h₂) | h₃
    · exact fill_mem h₁
    · exact fill_mem h₂
    · exact fill_mem h₃

def unitBits (w : ℕ) := 3 * (w+1)
def block (n r : ℕ) := 2^n * unitBits (n+r)
def half (n r : ℕ) := 2^(n+r) * unitBits (n+r)
def packed (n r j : ℕ) (φ ψ : CNF ℕ) :=
  fixedWidth (n+r) (pad n r j φ) ++ fixedWidth (n+r) (pad n r j ψ)
def dummy (n r : ℕ) :=
  let d := fixedWidth (n+r) (fill (2^(n+r)))
  d ++ d
def region (n r i : ℕ) :=
  (if i < half n r then i else i - half n r) / block n r

theorem bitLength (w : ℕ) (φ : CNF ℕ) (h : ∀ C ∈ φ, C.length = 3) :
    (fixedWidth w φ).length = φ.length * unitBits w := by
  have litLen : ∀ ls : List (ℕ × Bool),
      (ls.flatMap (fun l => l.2 :: binary w l.1)).length = ls.length * (w+1) := by
    intro ls
    induction ls with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
      simp only [binary, List.length_map, List.length_reverse, List.length_range]
      omega
  have clen : φ.flatten.length = φ.length * 3 := by
    induction φ with
    | nil => rfl
    | cons hd tl ih =>
      have e := h hd (by simp)
      have ih' := ih fun C m => h C (by simp [m])
      simp only [List.flatten_cons, List.length_append, List.length_cons, e, ih']
      omega
  unfold fixedWidth
  rw [litLen, clen, Nat.mul_assoc]
  rfl

theorem half_size {n r j : ℕ} {φ : CNF ℕ} (hj : j < 2^r) (h : IsFixedSize n φ) :
    (fixedWidth (n+r) (pad n r j φ)).length = half n r := by
  have g := padded_size hj h
  rw [bitLength _ _ (fun C m => (g.2 C m).1), g.1]
  rfl

theorem half_away {n r j : ℕ} {φ ψ : CNF ℕ}
    (hφ : IsFixedSize n φ) (hψ : IsFixedSize n ψ)
    (p : ℕ) (away : p / block n r ≠ j) :
    (fixedWidth (n+r) (pad n r j φ))[p]? = (fixedWidth (n+r) (pad n r j ψ))[p]? := by
  let A := fixedWidth (n+r) (fill (j * 2^n))
  let B := fixedWidth (n+r) φ
  let C := fixedWidth (n+r) ψ
  let D := fixedWidth (n+r) (fill ((2^r - (j+1)) * 2^n))
  have lenA : A.length = j * block n r := by
    unfold A
    rw [bitLength _ _ (fun L m => by rw [fill_mem m]; rfl)]
    simp only [fill, List.length_replicate, Nat.mul_assoc, block]
  have lenB : B.length = block n r := by
    unfold B
    rw [bitLength _ _ (fun L m => (hφ.2 L m).1), hφ.1]
    rfl
  have lenC : C.length = block n r := by
    unfold C
    rw [bitLength _ _ (fun L m => (hψ.2 L m).1), hψ.1]
    rfl
  simp only [fixedWidth, pad, List.flatten_append, List.flatMap_append]
  change (A ++ B ++ D)[p]? = (A ++ C ++ D)[p]?
  by_cases hp : p < A.length
  · rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hp,
        List.getElem?_append_left hp]
  · have hi : (j+1) * block n r ≤ p := Nat.le_of_not_gt fun bad =>
      away (Nat.div_eq_of_lt_le (by omega) bad)
    rw [Nat.add_mul, Nat.one_mul] at hi
    rw [List.getElem?_append_right (l₁ := A ++ B) (by rw [List.length_append]; omega),
      List.getElem?_append_right (l₁ := A ++ C) (by rw [List.length_append]; omega)]
    rw [List.length_append, List.length_append, lenB, lenC]

theorem hidden {n r K j : ℕ} {P : List Instruction} {φ ψ : CNF ℕ}
    (hj : j < 2^r) (fresh : j ∉ trace P (region n r) (dummy n r) K)
    (hφ : IsFixedSize n φ) (hψ : IsFixedSize n ψ) :
    ∀ t ≤ K, run P (dummy n r) 0 t = run P (packed n r j φ ψ) 0 t := by
  let D := fill (2^n)
  have hd : dummy n r = packed n r j D D := by
    simp only [packed, D, padded_filler hj, dummy]
  apply same_run fresh
  · rw [hd]
    simp only [packed, List.length_append, half_size hj hφ, half_size hj hψ,
        half_size hj (show IsFixedSize n D from fill_size n)]
  · intro p miss
    rw [hd]
    unfold packed
    have hD := half_size hj (show IsFixedSize n D from fill_size n)
    have hF := half_size hj hφ
    by_cases hp : p < half n r
    · rw [List.getElem?_append_left (hD.symm ▸ hp), List.getElem?_append_left (hF.symm ▸ hp)]
      apply half_away (fill_size n) hφ
      simpa [region, hp] using miss
    · rw [List.getElem?_append_right (hD.symm ▸ Nat.le_of_not_gt hp),
          List.getElem?_append_right (hF.symm ▸ Nat.le_of_not_gt hp), hD, hF]
      apply half_away (fill_size n) hψ
      simpa [region, hp] using miss

def Pair (n : ℕ) (φ ψ : CNF ℕ) (b : Bool) : Prop :=
  IsFixedSize n φ ∧ IsFixedSize n ψ ∧
  (b = true ↔ φ.Satisfiable) ∧ (b = false ↔ ψ.Satisfiable)

theorem witness {n : ℕ} (hn : 1 ≤ n) : ∃ φ ψ, Pair n φ ψ true := by
  let pos : Clause ℕ := [(0,true),(0,true),(0,true)]
  let neg : Clause ℕ := [(0,false),(0,false),(0,false)]
  let F := pos :: neg :: fill (2^n-2)
  have hn' : 2 ≤ 2^n := Nat.pow_le_pow_right (n := 2) (by decide) hn
  have g : IsFixedSize n F := by
    constructor
    · simp only [F, fill, List.length_cons, List.length_replicate]
      omega
    · intro C h
      simp only [F, List.mem_cons] at h
      rcases h with rfl | rfl | h
      · simp [pos, Nat.pow_pos (a := 2) (by decide)]
      · simp [neg, Nat.pow_pos (a := 2) (by decide)]
      · rw [fill_mem h]
        simp [taut, Nat.pow_pos (a := 2) (by decide)]
  refine ⟨fill (2^n), F, fill_size n, g, ⟨fun _ => ⟨fun _ => true, ?_⟩, fun _ => rfl⟩,
    ⟨(fun h => by cases h), ?_⟩⟩
  · intro C m
    rw [fill_mem m]
    simp [ProofSystems.Clause.Holds, taut]
  · rintro ⟨a,h⟩
    have yes := h pos (by simp [F])
    have no := h neg (by simp [F])
    simp [pos, neg, ProofSystems.Clause.Holds] at yes no
    exact yes.symm.trans no

theorem padded_pair {n r j : ℕ} {φ ψ : CNF ℕ} {b : Bool}
    (hj : j < 2^r) (h : Pair n φ ψ b) :
    xSAT₀ (packed n r j φ ψ) b ∧ (packed n r j φ ψ).length = half n r + half n r := by
  exact ⟨⟨n+r, _, _, padded_size hj h.1, padded_size hj h.2.1, rfl,
    h.2.2.1.trans (padded_sat _ _ _ _).symm, h.2.2.2.trans (padded_sat _ _ _ _).symm⟩,
    by rw [packed, List.length_append, half_size hj h.1, half_size hj h.2.1]⟩

/-- The output length is constant on all promised pairs after padding.
The same program actually returns it on every padded pair, including the dummy.
The existential choice of j uses only the trace on the dummy up to K. -/
theorem normalize {B : Problem} (h : ReducesLocally xSAT₀ B) :
    ∃ (f : List Bool → List Bool) (P Q : List Instruction) (cost : ℕ → ℕ) (n₀ : ℕ),
    Shared.PolylogBounded cost ∧
    ∀ (n r K : ℕ), 1 ≤ n → n₀ ≤ half n r + half n r →
      cost (half n r + half n r) ≤ K → K < 2^r →
      ∃ j < 2^r, j ∉ trace P (region n r) (dummy n r) K ∧
      ∃ N : ℕ, let L := half n r + half n r
               RAM.Returns P (dummy n r) 0 N (cost L) ∧
               L ≤ N * cost L ∧ N ≤ L * cost L ∧
               (∀ φ ψ, IsFixedSize n φ → IsFixedSize n ψ →
                 RAM.Returns P (packed n r j φ ψ) 0 N (cost L)) ∧
               (∀ φ ψ b, Pair n φ ψ b →
                  let x := packed n r j φ ψ
                  B (f x) b ∧ (f x).length = N ∧
                  ∀ i (hi : i < (f x).length), RAM.Returns Q x i (f x)[i].toNat (cost L)) := by
  obtain ⟨f, P, Q, cost, n₀, poly, good⟩ := h
  refine ⟨f, P, Q, cost, n₀, poly, ?_⟩
  intro n r K hn h₀ hc hK
  obtain ⟨j, hj, miss⟩ := unvisited P (region n r) (dummy n r) hK
  obtain ⟨φ, ψ, hpair⟩ := witness hn
  obtain ⟨p, len⟩ := padded_pair hj hpair
  have g := good _ _ p (by omega)
  rw [len] at g
  obtain ⟨_, low, high, hlen, _⟩ := g
  have a := hidden hj miss hpair.1 hpair.2.1
  have returned := transfer (fun u hu => (a u hu).symm) hc hlen
  refine ⟨j, hj, miss, (f (packed n r j φ ψ)).length, returned, low, high,
    (fun _ _ hv hw => transfer (hidden hj miss hv hw) hc returned), ?_⟩
  intro v w b pair
  obtain ⟨p', len'⟩ := padded_pair hj pair
  have g' := good _ _ p' (by omega)
  rw [len'] at g'
  have t := transfer (hidden hj miss pair.1 pair.2.1) hc returned
  exact ⟨g'.1, g'.2.2.2.1.2.1.symm.trans t.2.1, g'.2.2.2.2⟩

#print axioms unvisited
#print axioms same_run
#print axioms transfer
#print axioms padded_size
#print axioms padded_sat
#print axioms padded_filler
#print axioms bitLength
#print axioms half_away
#print axioms hidden
#print axioms witness
#print axioms padded_pair
#print axioms normalize

end SatTimeSpace.WidthAudit
