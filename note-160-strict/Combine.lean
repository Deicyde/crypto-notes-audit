import Piece

/-!
# Combining independent narrow pieces in one quantified formula

Even names preserve the original variables. Odd names encode a piece index
and an index local to that piece. All new existential quantifiers follow
the original prefix, so their witnesses may depend on the entire play.
-/

noncomputable section
namespace SizeDepth.Strict
open Complexity ProofSystems Reduction

private def original (v : Binary ℕ) : Binary ℕ := ⟨2 * v.val⟩

private def fresh (N k : Binary ℕ) (i : ℕ) : Binary ℕ :=
  ⟨2 * (N.val * i + k.val) + 1⟩

def basePrefix (q : List (Bool × Binary ℕ)) : List (Bool × Binary ℕ) :=
  q.map fun p => (p.1, original p.2)

def auxPrefix (N k : Binary ℕ) (F : CNF (Binary ℕ)) : List (Bool × Binary ℕ) :=
  (List.range (count F)).map fun i => (false, fresh N k i)

def body (N k : Binary ℕ) (F : CNF (Binary ℕ)) : CNF (Binary ℕ) :=
  (piece F).map fun C => C.map fun l => (Sum.elim original (fresh N k) l.1, l.2)

theorem base_append (p q : List (Bool × Binary ℕ)) :
    basePrefix (p ++ q) = basePrefix p ++ basePrefix q := List.map_append

theorem base_empty : basePrefix [] = [] := rfl

theorem base_time : PolyTime basePrefix := by
  unfold basePrefix original
  polytime

theorem aux_time : PolyTime (fun v : Binary ℕ × Binary ℕ × CNF (Binary ℕ) =>
    auxPrefix v.1 v.2.1 v.2.2) := by
  unfold auxPrefix fresh
  polytime [count_time]

theorem body_time : PolyTime (fun v : Binary ℕ × Binary ℕ × CNF (Binary ℕ) =>
    body v.1 v.2.1 v.2.2) := by
  unfold body original fresh
  polytime [piece_time]

private theorem original_inj : Function.Injective original := by
  intro u v h
  apply Binary.ext
  have e := congrArg Binary.val h
  simp only [original] at e
  omega

private theorem original_ne_fresh (v N k : Binary ℕ) (i : ℕ) : original v ≠ fresh N k i := by
  intro h
  have e := congrArg Binary.val h
  simp only [original, fresh] at e
  omega

private def unpack (N : ℕ) (v : Binary ℕ) : ℕ × ℕ :=
  ((v.val / 2) % N, (v.val / 2) / N)

private theorem unpack_fresh {N k : ℕ} (hk : k < N) (i : ℕ) :
    unpack N (fresh ⟨N⟩ ⟨k⟩ i) = (k,i) := by
  have step : (fresh ⟨N⟩ ⟨k⟩ i).val / 2 = N * i + k := by
    simp only [fresh]
    omega
  unfold unpack
  rw [step, Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.mul_add_div (Nat.zero_lt_of_lt hk),
    Nat.div_eq_of_lt hk, Nat.add_zero]

private theorem fresh_inj {N k j i t : ℕ} (hk : k < N) (hj : j < N)
    (eq : fresh ⟨N⟩ ⟨k⟩ i = fresh ⟨N⟩ ⟨j⟩ t) : k = j ∧ i = t := by
  have e := congrArg (unpack N) eq
  rw [unpack_fresh hk,unpack_fresh hj] at e
  exact Prod.mk.inj e

/-- The entire existential suffix is a single block of Boolean choices. -/
private def extra (N : ℕ) (F : ℕ → CNF (Binary ℕ)) : List (Binary ℕ) :=
  (List.range N).flatMap fun k => (List.range (count (F k))).map (fresh ⟨N⟩ ⟨k⟩)

private theorem aux_block (N : ℕ) (F : ℕ → CNF (Binary ℕ)) :
    (List.range N).flatMap (fun k => auxPrefix ⟨N⟩ ⟨k⟩ (F k)) =
      (extra N F).map (false, ·) := by
  simp only [extra,auxPrefix,List.map_flatMap,List.map_map,Function.comp_def]

private theorem mem_extra {N k i : ℕ} {F : ℕ → CNF (Binary ℕ)}
    (hk : k < N) (hi : i < count (F k)) : fresh ⟨N⟩ ⟨k⟩ i ∈ extra N F :=
  List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,List.mem_map_of_mem (List.mem_range.mpr hi)⟩

private theorem original_not_mem (N : ℕ) (F : ℕ → CNF (Binary ℕ)) (v : Binary ℕ) :
    original v ∉ extra N F := by
  intro h
  obtain ⟨k,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,eq⟩ := List.mem_map.mp h
  exact original_ne_fresh _ _ _ _ eq.symm

private theorem extra_nodup (N : ℕ) (F : ℕ → CNF (Binary ℕ)) :
    (extra N F).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun k hk => ?_,?_⟩
  · have bound := List.mem_range.mp hk
    exact List.nodup_range.map fun _ _ eq => (fresh_inj bound bound eq).2
  · rw [List.pairwise_iff_getElem]
    simp only [List.length_range,List.getElem_range,List.forall_mem_map]
    intro k j hk hj lt i _ t _ eq
    exact (Nat.ne_of_lt lt) (fresh_inj hk hj eq).1

theorem combine_closed (q : List (Bool × Binary ℕ)) (N : ℕ) (F : ℕ → CNF (Binary ℕ))
    (h : QuantifiedFormula.IsClosed (q,(List.range N).flatMap F)) :
    QuantifiedFormula.IsClosed
      (basePrefix q ++ (List.range N).flatMap (fun k => auxPrefix ⟨N⟩ ⟨k⟩ (F k)),
       (List.range N).flatMap (fun k => body ⟨N⟩ ⟨k⟩ (F k))) := by
  have names : (basePrefix q).map Prod.snd = (q.map Prod.snd).map original := by
    simp only [basePrefix,List.map_map,Function.comp_def]
  have suffix (vs : List (Binary ℕ)) : (vs.map (false, ·)).map Prod.snd = vs := by
    rw [List.map_map]
    exact List.map_id vs
  rw [aux_block]
  simp only [QuantifiedFormula.IsClosed,List.map_append,suffix,names]
  constructor
  · refine List.nodup_append.mpr ⟨?_,extra_nodup N F,?_⟩
    · exact h.1.map original_inj
    · intro v hv w hw eq
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hv
      exact original_not_mem N F p (eq.symm ▸ hw)
  · simp only [List.forall_mem_flatMap,body,List.forall_mem_map]
    intro k hk C hC l hl
    have bound := piece_closed (F k) C hC l hl
    apply List.mem_append.mpr
    cases e : l.1 with
    | inl u =>
      rw [e] at bound
      obtain ⟨D,hD,b,hb⟩ := bound
      have seen := h.2 D (List.mem_flatMap.mpr ⟨k,hk,hD⟩) (u,b) hb
      exact .inl (List.mem_map_of_mem seen)
    | inr i =>
      rw [e] at bound
      exact .inr (mem_extra (List.mem_range.mp hk) bound)

theorem combine_width (N : ℕ) (F : ℕ → CNF (Binary ℕ)) :
    ∀ C ∈ (List.range N).flatMap (fun k => body ⟨N⟩ ⟨k⟩ (F k)), C.length ≤ 3 := by
  simp only [List.forall_mem_flatMap,body,List.forall_mem_map,List.length_map]
  exact fun k _ => piece_width (F k)

private theorem body_holds (N k : Binary ℕ) (F : CNF (Binary ℕ))
    (r a : Binary ℕ → Bool) (b : ℕ → Bool)
    (ha : ∀ v, r (original v) = a v) (hb : ∀ i < count F, r (fresh N k i) = b i) :
    (body N k F).Holds r ↔ (piece F).Holds (Sum.elim a b) := by
  simp only [body,CNF.Holds,List.forall_mem_map]
  refine forall₂_congr fun C hC => ?_
  have agree (l) (hl : l ∈ C) :
      r (Sum.elim original (fresh N k) l.1) = Sum.elim a b l.1 := by
    have bound := piece_closed F C hC l hl
    cases e : l.1 with
    | inl v => exact ha v
    | inr i => rw [e] at bound; exact hb i bound
  constructor
  · rintro ⟨l,hl,ok⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    exact ⟨u,hu,(agree u hu).symm.trans ok⟩
  · rintro ⟨l,hl,ok⟩
    exact ⟨_,List.mem_map_of_mem hl,(agree l hl).trans ok⟩

/-- The suffix existentially binds every local witness, with no sharing across
pieces. A global witness is assembled by decoding each requested odd name. -/
private theorem suffix_holds (N : ℕ) (F : ℕ → CNF (Binary ℕ)) (a : Binary ℕ → Bool) :
    Quantified (CNF.Holds ((List.range N).flatMap fun k => body ⟨N⟩ ⟨k⟩ (F k)))
      ((List.range N).flatMap fun k => auxPrefix ⟨N⟩ ⟨k⟩ (F k)) a ↔
      CNF.Holds ((List.range N).flatMap F) (a ∘ original) := by
  have flat (M : ℕ → CNF (Binary ℕ)) (r : Binary ℕ → Bool) :
      CNF.Holds ((List.range N).flatMap M) r ↔ ∀ k < N, (M k).Holds r := by
    simp only [CNF.Holds,List.forall_mem_flatMap,List.mem_range]
  rw [aux_block,quantified_block,Quant]
  simp only [flat]
  constructor
  · rintro ⟨z,hz⟩ k hk
    refine (piece_holds (F k) _).mpr ⟨fun i => z (fresh ⟨N⟩ ⟨k⟩ i),?_⟩
    refine (body_holds _ _ _ _ _ _ ?_ ?_).mp (hz k hk)
    · intro v
      exact if_neg (original_not_mem N F v)
    · intro i hi
      exact if_pos (mem_extra hk hi)
  · intro h
    have bits (k : ℕ) : ∃ b : ℕ → Bool, k < N →
        (piece (F k)).Holds (Sum.elim (a ∘ original) b) := by
      by_cases hk : k < N
      · obtain ⟨b,hb⟩ := (piece_holds _ _).mp (h k hk)
        exact ⟨b,fun _ => hb⟩
      · exact ⟨fun _ => false,fun lt => (hk lt).elim⟩
    choose b hb using bits
    refine ⟨fun v => b (unpack N v).1 (unpack N v).2,fun k hk => ?_⟩
    refine (body_holds _ _ _ _ _ _ ?_ ?_).mpr (hb k hk)
    · intro v
      exact if_neg (original_not_mem N F v)
    · intro i hi
      simp only [if_pos (mem_extra hk hi),unpack_fresh hk]

private theorem update_original (a : Binary ℕ → Bool) (v : Binary ℕ) (b : Bool) :
    Function.update a (original v) b ∘ original = Function.update (a ∘ original) v b := by
  funext u
  simp only [Function.comp_apply,Function.update_apply,original_inj.eq_iff]

/-- The conversion preserves every original play, even with free variables. -/
theorem combine_holds (q : List (Bool × Binary ℕ)) (N : ℕ) (F : ℕ → CNF (Binary ℕ))
    (a : Binary ℕ → Bool) :
    QuantifiedFormula.Holds ((List.range N).flatMap fun k => body ⟨N⟩ ⟨k⟩ (F k))
      (basePrefix q ++ (List.range N).flatMap fun k => auxPrefix ⟨N⟩ ⟨k⟩ (F k)) a ↔
    QuantifiedFormula.Holds ((List.range N).flatMap F) q (fun v => a ⟨2*v.val⟩) := by
  change _ ↔ QuantifiedFormula.Holds _ q (a ∘ original)
  induction q generalizing a with
  | nil => exact (holds_iff_quantified _ _ _).trans (suffix_holds N F a)
  | cons p q ih =>
    have step (p : Bool × Binary ℕ) :
        basePrefix (p :: q) = (p.1,original p.2) :: basePrefix q := rfl
    rcases p with ⟨_ | _,v⟩ <;>
      simp only [step,List.cons_append,QuantifiedFormula.Holds,ih,update_original]

/-- The new prefix and matrix can be streamed separately in the same piece order. -/
theorem combine (q : List (Bool × Binary ℕ)) (N : ℕ) (F : ℕ → CNF (Binary ℕ))
    (h : QuantifiedFormula.IsClosed (q,(List.range N).flatMap F)) :
    let q' := basePrefix q ++ (List.range N).flatMap (fun k => auxPrefix ⟨N⟩ ⟨k⟩ (F k))
    let m' := (List.range N).flatMap (fun k => body ⟨N⟩ ⟨k⟩ (F k))
    QuantifiedFormula.IsClosed (q',m') ∧ (∀ C ∈ m', C.length ≤ 3) ∧
      (encode (q',m') ∈ QBF ↔ encode (q,(List.range N).flatMap F) ∈ QBF) := by
  have hc := combine_closed q N F h
  refine ⟨hc, combine_width N F, ?_⟩
  rw [QBF,encode_injective.mem_set_image,encode_injective.mem_set_image]
  exact and_congr (iff_of_true hc h) (combine_holds q N F (fun _ => false))

#print axioms base_append
#print axioms base_empty
#print axioms base_time
#print axioms aux_time
#print axioms body_time
#print axioms combine_closed
#print axioms combine_width
#print axioms combine_holds
#print axioms combine

end SizeDepth.Strict
