import SizeDepth.LowerBound.Instance

/-!
# Strict alternation without a variable search

Send each original variable v to 2v, and reserve 2v+1 as its unused partner.
Every old quantifier becomes a universal followed by an existential. The
live variable occupies the position matching its original quantifier.
Renaming preserves the matrix's clause lengths, including empty clauses.
-/

namespace SizeDepth.Strict
open Complexity ProofSystems Reduction

def liveName (v : Binary ℕ) : Binary ℕ := ⟨2*v.val⟩

def idleName (v : Binary ℕ) : Binary ℕ := ⟨2*v.val+1⟩

def altBlock (p : Bool × Binary ℕ) : List (Bool × Binary ℕ) :=
  [(true, if p.1 then liveName p.2 else idleName p.2),
   (false, if p.1 then idleName p.2 else liveName p.2)]

def alternate (q : List (Bool × Binary ℕ)) : List (Bool × Binary ℕ) :=
  q.flatMap altBlock

def evenMatrix (m : CNF (Binary ℕ)) : CNF (Binary ℕ) :=
  m.map fun C => C.map fun l => (liveName l.1, l.2)

/-- If nonempty, the prefix starts with ∀. Any adjacent quantifiers differ. -/
def startsUniversal (q : List (Bool × Binary ℕ)) : Prop :=
  (∀ p ∈ q.head?, p.1 = true) ∧ q.IsChain (fun p r => p.1 ≠ r.1)

theorem alt_empty : alternate [] = [] := rfl
theorem even_empty : evenMatrix [] = [] := rfl

theorem alt_append (p q : List (Bool × Binary ℕ)) :
    alternate (p ++ q) = alternate p ++ alternate q := List.flatMap_append

theorem even_append (m n : CNF (Binary ℕ)) :
    evenMatrix (m ++ n) = evenMatrix m ++ evenMatrix n := List.map_append

theorem alt_cons (p : Bool × Binary ℕ) (q : List (Bool × Binary ℕ)) :
    alternate (p :: q) =
      (true, if p.1 then liveName p.2 else idleName p.2) ::
      (false, if p.1 then idleName p.2 else liveName p.2) :: alternate q := rfl

theorem alt_length (q : List (Bool × Binary ℕ)) : (alternate q).length = 2*q.length := by
  induction q with
  | nil => rfl
  | cons p q ih =>
    rw [alt_cons,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

theorem alt_strict (q : List (Bool × Binary ℕ)) : startsUniversal (alternate q) := by
  induction q with
  | nil => exact ⟨by simp [alt_empty],List.isChain_nil⟩
  | cons p q ih =>
    rw [alt_cons]
    refine ⟨by simp,List.isChain_cons_cons.mpr ⟨(by decide : true ≠ false),List.isChain_cons.mpr ⟨?_,ih.2⟩⟩⟩
    intro y hy
    rw [ih.1 y hy]
    exact (by decide : false ≠ true)

/-- An initial existential padding variable restores an ∃-first prefix.
Its freshness is separate from this statement about the sequence of turns. -/
theorem alt_prepend (u : Binary ℕ) (q : List (Bool × Binary ℕ)) :
    ((false,u) :: alternate q).IsChain (fun p r => p.1 ≠ r.1) := by
  obtain ⟨head,chain⟩ := alt_strict q
  refine List.isChain_cons.mpr ⟨?_,chain⟩
  intro p hp
  rw [head p hp]
  exact (by decide : false ≠ true)

theorem alt_time : PolyTime alternate := by
  unfold alternate altBlock idleName liveName
  polytime

theorem even_time : PolyTime evenMatrix := by
  unfold evenMatrix liveName
  polytime

theorem even_width {m : CNF (Binary ℕ)} (h : ∀ C ∈ m, C.length ≤ 3) :
    ∀ C ∈ evenMatrix m, C.length ≤ 3 := by
  simpa only [evenMatrix, List.forall_mem_map, List.length_map] using h

theorem even_lengths (m : CNF (Binary ℕ)) :
    (evenMatrix m).map List.length = m.map List.length := by
  simp [evenMatrix,Function.comp_def]

private theorem block_names (p : Bool × Binary ℕ) (x : Binary ℕ) :
    x ∈ (altBlock p).map Prod.snd ↔ x = liveName p.2 ∨ x = idleName p.2 := by
  rcases p with ⟨_ | _, v⟩ <;> simp [altBlock,or_comm]

private theorem block_distinct (p : Bool × Binary ℕ) : ((altBlock p).map Prod.snd).Nodup := by
  rcases p with ⟨_ | _, v⟩ <;> simp [altBlock,liveName,idleName] <;> omega

theorem alt_distinct {q : List (Bool × Binary ℕ)} (h : (q.map Prod.snd).Nodup) :
    ((alternate q).map Prod.snd).Nodup := by
  rw [alternate,List.map_flatMap]
  refine List.pairwise_flatMap.mpr ⟨fun p _ => block_distinct p,(List.pairwise_map.mp h).imp ?_⟩
  intro p r ne x hx y hy eq
  subst y
  apply ne
  apply Binary.ext
  rcases (block_names _ _).mp hx with h₁ | h₁ <;> rcases (block_names _ _).mp hy with h₂ | h₂ <;>
    have eq := congrArg Binary.val (h₁.symm.trans h₂) <;> simp only [liveName,idleName] at eq <;> omega

theorem alt_closed {q : List (Bool × Binary ℕ)} {m : CNF (Binary ℕ)}
    (h : QuantifiedFormula.IsClosed (q,m)) :
    QuantifiedFormula.IsClosed (alternate q, evenMatrix m) := by
  refine ⟨alt_distinct h.1,?_⟩
  simp only [evenMatrix,List.forall_mem_map,alternate,List.map_flatMap]
  intro C hC l hl
  obtain ⟨p,hp,same⟩ := List.mem_map.mp (h.2 C hC l hl)
  exact List.mem_flatMap.mpr ⟨p,hp,(block_names _ _).mpr (.inl (congrArg liveName same.symm))⟩

private theorem pull_live (a : Binary ℕ → Bool) (v : Binary ℕ) (b : Bool) :
    Function.update a (liveName v) b ∘ liveName = Function.update (a ∘ liveName) v b := by
  have inj : Function.Injective liveName := by
    intro x y h
    exact Binary.ext (by have h' := congrArg Binary.val h; simp only [liveName] at h'; omega)
  funext u
  simp only [Function.comp_apply,Function.update_apply,inj.eq_iff]

private theorem pull_idle (a : Binary ℕ → Bool) (v : Binary ℕ) (b : Bool) :
    Function.update a (idleName v) b ∘ liveName = a ∘ liveName := by
  funext u
  have apart : liveName u ≠ idleName v := by
    intro eq
    have h := congrArg Binary.val eq
    simp only [liveName,idleName] at h
    omega
  simp only [Function.comp_apply,Function.update_apply,apart,↓reduceIte]

private theorem matrix_pull (m : CNF (Binary ℕ)) (a : Binary ℕ → Bool) :
    (evenMatrix m).Holds a ↔ m.Holds (a ∘ liveName) := by
  simp only [evenMatrix,CNF.Holds,List.forall_mem_map]
  refine forall₂_congr fun C _ => ?_
  constructor
  · rintro ⟨l,mem,holds⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    exact ⟨u,hu,holds⟩
  · rintro ⟨u,hu,holds⟩
    exact ⟨_,List.mem_map_of_mem hu,holds⟩

/-- Game semantics, including for arbitrary assignments of free variables.
A dummy move changes no live bit. This also deals with the case where a
universal move precedes a live existential move. -/
theorem alt_holds (q : List (Bool × Binary ℕ)) (m : CNF (Binary ℕ)) (a : Binary ℕ → Bool) :
    QuantifiedFormula.Holds (evenMatrix m) (alternate q) a ↔
      QuantifiedFormula.Holds m q (a ∘ liveName) := by
  induction q generalizing a with
  | nil => exact matrix_pull m a
  | cons p q ih =>
    rcases p with ⟨_ | _,v⟩ <;>
      simp only [alt_cons,Bool.false_eq_true,↓reduceIte,QuantifiedFormula.Holds,ih,pull_live,pull_idle] <;>
      simp

theorem alt_correct {q : List (Bool × Binary ℕ)} {m : CNF (Binary ℕ)}
    (h : QuantifiedFormula.IsClosed (q,m)) :
    encode (alternate q, evenMatrix m) ∈ QBF ↔ encode (q,m) ∈ QBF := by
  rw [QBF,encode_injective.mem_set_image,encode_injective.mem_set_image]
  exact and_congr (iff_of_true (alt_closed h) h) (alt_holds q m (fun _ => false))

#print axioms alt_strict
#print axioms alt_prepend
#print axioms alt_length
#print axioms alt_empty
#print axioms even_empty
#print axioms alt_append
#print axioms even_append
#print axioms alt_time
#print axioms even_time
#print axioms even_width
#print axioms even_lengths
#print axioms alt_closed
#print axioms alt_holds
#print axioms alt_correct

end SizeDepth.Strict
