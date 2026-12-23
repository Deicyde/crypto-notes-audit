import SizeDepth.LowerBound.Reduction

/-!
# Padding a closed formula by a single unused existential binder

The word operation needs only the original length and a bound B on that
length. The numeral 2^r is printed as r constant two-bit blocks and a fixed
ending. The old word is copied verbatim except for the first bit.
-/

noncomputable section

namespace SizeDepth.FreshPad
open Complexity ProofSystems

abbrev V := Binary Nat
abbrev Prefix := List (Bool × V)

def count (B m : Nat) : Nat := (4*B + 11 - m - 8) / 2

def blocks (r : Nat) : List Bool := (List.range r).flatMap fun _ => [true,false]

def bits (B : Nat) (w : List Bool) : List Bool :=
  [true,true,true,false] ++ blocks (count B w.length) ++
    [true,true,false,false,false] ++ w.drop 1

def name (r : Nat) : V := ⟨2^r⟩

def pad (φ : QuantifiedFormula) (B : Nat) : QuantifiedFormula :=
  ((false, name (count B (encode φ).length)) :: φ.1, φ.2)

theorem blocks_succ (r : Nat) : blocks (r + 1) = true :: false :: blocks r := by
  simp only [blocks, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    List.cons_append, List.nil_append]

theorem blocks_length (r : Nat) : (blocks r).length = 2*r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [blocks_succ, List.length_cons, List.length_cons, ih]; omega

theorem digits (r : Nat) :
    (List.range ((2^r : Nat).log2 + 1)).map (2^r : Nat).testBit =
      List.replicate r false ++ [true] := by
  have low : (List.range r).map (2^r : Nat).testBit = (List.range r).map (fun _ => false) := by
    apply List.map_congr_left
    intro i hi
    exact Nat.testBit_two_pow_of_ne (Nat.ne_of_lt (List.mem_range.mp hi)).symm
  rw [Nat.log2_two_pow, List.range_succ, List.map_append, low, List.map_const', List.length_range]
  simp only [List.map_cons, List.map_nil, Nat.testBit_two_pow_self]

theorem encode_name (r : Nat) :
    encode (name r) = blocks r ++ [true,true,false,false,false] := by
  change encode ((List.range ((2^r : Nat).log2 + 1)).map (2^r : Nat).testBit) = _
  rw [digits]
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, blocks_succ]
    change true :: false :: encode (List.replicate r false ++ [true]) = _
    rw [ih]
    rfl

theorem name_length (r : Nat) : (encode (name r)).length = 2*r + 5 := by
  rw [encode_name, List.length_append, blocks_length]
  rfl

theorem encode_pad (φ : QuantifiedFormula) (B : Nat) :
    encode (pad φ B) = bits B (encode φ) := by
  let r := count B (encode φ).length
  change true :: ((true :: ((true :: false :: encode (name r)) ++ encode φ.1)) ++ encode φ.2) =
    [true,true,true,false] ++ blocks r ++ [true,true,false,false,false] ++ (encode φ.1 ++ encode φ.2)
  rw [encode_name]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

theorem odd_tree (t : Tree) : t.word.length % 2 = 1 := by
  induction t with
  | nil => rfl
  | node a b ia ib =>
    simp only [Tree.word, List.length_cons, List.length_append]
    omega

theorem bits_length (B : Nat) (w : List Bool) (large : w.length ≤ B) (odd : w.length % 2 = 1) :
    (bits B w).length = 4*B + 11 := by
  simp only [bits, List.length_append, List.length_drop, blocks_length, count,
    List.length_cons, List.length_nil]
  omega

theorem pad_length (φ : QuantifiedFormula) (B : Nat) (large : (encode φ).length ≤ B) :
    (encode (pad φ B)).length = 4*B + 11 := by
  rw [encode_pad]
  exact bits_length B _ large (odd_tree _)

theorem binder_lt (q : Prefix) (v : V) (h : v ∈ q.map Prod.snd) :
    (encode v).length < (encode q).length := by
  induction q with
  | nil => simp at h
  | cons p q ih =>
    change (encode v).length < (true :: ((true :: (encode p.1 ++ encode p.2)) ++ encode q)).length
    simp only [List.length_cons, List.length_append]
    rcases List.mem_cons.mp h with eq|tail
    · rw [eq]; omega
    · have := ih tail
      omega

theorem fresh (φ : QuantifiedFormula) (B : Nat) (large : (encode φ).length ≤ B) :
    name (count B (encode φ).length) ∉ φ.1.map Prod.snd := by
  intro h
  have lt := binder_lt φ.1 _ h
  have pref : (encode φ.1).length < (encode φ).length := by
    change (encode φ.1).length < (true :: (encode φ.1 ++ encode φ.2)).length
    rw [List.length_cons, List.length_append]
    omega
  rw [name_length] at lt
  unfold count at lt
  omega

theorem pad_closed (φ : QuantifiedFormula) (h : φ.IsClosed) (B : Nat)
    (large : (encode φ).length ≤ B) : (pad φ B).IsClosed := by
  refine ⟨List.nodup_cons.mpr ⟨fresh φ B large, h.1⟩, ?_⟩
  exact fun C hc l hl => List.mem_cons_of_mem _ (h.2 C hc l hl)

theorem holds_congr (m : CNF V) (q : Prefix) (a b : V → Bool)
    (same : ∀ C ∈ m, ∀ l ∈ C, a l.1 = b l.1) :
    QuantifiedFormula.Holds m q a ↔ QuantifiedFormula.Holds m q b := by
  induction q generalizing a b with
  | nil =>
    change m.Holds a ↔ m.Holds b
    constructor
    · intro h C hc
      obtain ⟨l, hl, hv⟩ := h C hc
      exact ⟨l, hl, (same C hc l hl).symm.trans hv⟩
    · intro h C hc
      obtain ⟨l, hl, hv⟩ := h C hc
      exact ⟨l, hl, (same C hc l hl).trans hv⟩
  | cons p q ih =>
    obtain ⟨u,v⟩ := p
    have step (t : Bool) : QuantifiedFormula.Holds m q (Function.update a v t) ↔
        QuantifiedFormula.Holds m q (Function.update b v t) := by
      apply ih
      intro C hc l hl
      by_cases eq : l.1 = v
      · rw [eq, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne eq, Function.update_of_ne eq]
        exact same C hc l hl
    cases u <;> simp only [QuantifiedFormula.Holds, step]

theorem pad_holds (φ : QuantifiedFormula) (h : φ.IsClosed) (B : Nat)
    (large : (encode φ).length ≤ B) (a : V → Bool) :
    QuantifiedFormula.Holds (pad φ B).2 (pad φ B).1 a ↔
      QuantifiedFormula.Holds φ.2 φ.1 a := by
  let v := name (count B (encode φ).length)
  have absent : v ∉ φ.1.map Prod.snd := fresh φ B large
  have unused (t : Bool) :
      QuantifiedFormula.Holds φ.2 φ.1 (Function.update a v t) ↔ QuantifiedFormula.Holds φ.2 φ.1 a := by
    apply holds_congr
    intro C hc l hl
    have ne : l.1 ≠ v := by
      intro eq
      exact absent (eq ▸ h.2 C hc l hl)
    exact Function.update_of_ne ne _ _
  change (∃ t, QuantifiedFormula.Holds φ.2 φ.1 (Function.update a v t)) ↔ _
  exact ⟨fun ⟨t, ht⟩ => (unused t).mp ht, fun ht => ⟨false, (unused false).mpr ht⟩⟩

theorem enc_iff {φ : QuantifiedFormula} (h : φ.IsClosed) :
    encode φ ∈ QBF ↔ QuantifiedFormula.Holds φ.2 φ.1 (fun _ => false) := by
  constructor
  · rintro ⟨ψ,⟨_,truth⟩,eq⟩
    obtain rfl : ψ = φ := enc_injective (Tree.word_injective eq)
    exact truth
  · exact fun yes => ⟨φ,⟨h,yes⟩,rfl⟩

theorem exact_padding (φ : QuantifiedFormula) (h : φ.IsClosed) (B : Nat)
    (large : (encode φ).length ≤ B) :
    (pad φ B).IsClosed ∧ (encode (pad φ B)).length = 4*B + 11 ∧
      (encode (pad φ B) ∈ QBF ↔ encode φ ∈ QBF) := by
  have closed := pad_closed φ h B large
  exact ⟨closed, pad_length φ B large,
    (enc_iff closed).trans ((pad_holds φ h B large _).trans (enc_iff h).symm)⟩

#print axioms encode_pad
#print axioms exact_padding

end SizeDepth.FreshPad

end
