import Std

/- Finite predicates for the answer verification argument. A witness is one
   index per part. An output row is one yes/no question or one edge. -/
namespace Audit187

variable {Row Part Index Bit : Type}

abbrev Tuple (Part Index : Type) := Part → Index
abbrev Box (Part Index : Type) := Part → Index → Prop

def InBox (U : Box Part Index) (w : Tuple Part Index) := ∀ i, U i (w i)

def Isolates (W : Tuple Part Index → Prop) (U : Box Part Index)
    (w : Tuple Part Index) :=
  W w ∧ InBox U w ∧ ∀ v, W v → InBox U v → v = w

/-- Retaining just one value on each projection isolates a single tuple.
    When processing i, the projection uses only the earlier restrictions. -/
theorem isolate_from_projections (W : Tuple Part Index → Prop) (U : Box Part Index)
    (earlier : Part → Part → Prop) (exists_w : ∃ w, W w ∧ InBox U w)
    (single : ∀ i, ∀ w v, W w → W v →
      (∀ j, earlier j i → U j (w j)) → (∀ j, earlier j i → U j (v j)) →
      U i (w i) → U i (v i) → w i = v i) : ∃ w, Isolates W U w := by
  obtain ⟨w, hw, hit⟩ := exists_w
  refine ⟨w, hw, hit, fun v hv ok => ?_⟩
  funext i
  exact single i v w hv hw (fun j _ => ok j) (fun j _ => hit j) (ok i) (hit i)

/-- A size-preserving substitution needs exactly the prescribed image in
    each part. The image can repeat entries to make every list full length. -/
theorem padding (W : Tuple Part Index → Prop) (U : Box Part Index)
    (f : Part → Index → Index) (image : ∀ i a, U i a ↔ ∃ k, f i k = a) :
    (∃ v : Tuple Part Index, W (fun i => f i (v i))) ↔ ∃ w, W w ∧ InBox U w := by
  constructor
  · rintro ⟨v, ok⟩
    exact ⟨_,ok,fun i => (image i _).mpr ⟨v i,rfl⟩⟩
  · rintro ⟨w,ok,hit⟩
    let v := fun i => Classical.choose ((image i _).mp (hit i))
    have eq : (fun i => f i (v i)) = w := funext fun i =>
      Classical.choose_spec ((image i _).mp (hit i))
    exact ⟨v, eq.symm ▸ ok⟩

def Question (W : Tuple Part Index → Prop) (U : Box Part Index)
    (code : Index → Bit → Bool) (i : Part) (b : Bit) :=
  ∃ w, W w ∧ InBox U w ∧ code (w i) b = true

def Reads (W : Tuple Part Index → Prop) (U : Box Part Index)
    (code : Index → Bit → Bool) (answers : Part → Bit → Bool) :=
  ∀ i b, answers i b = true ↔ Question W U code i b

/-- Reconstruction under the isolation promise, even with arbitrary
    behavior of the decoder on strings outside the valid range. -/
theorem recover {W : Tuple Part Index → Prop} {U : Box Part Index} {w : Tuple Part Index}
    {code : Index → Bit → Bool} {answers : Part → Bit → Bool}
    (decode : (Bit → Bool) → Index) (inverse : ∀ a, decode (code a) = a)
    (iso : Isolates W U w) (read : Reads W U code answers) :
    (fun i => decode (answers i)) = w := by
  have same (i) : answers i = code (w i) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    rw [read]
    constructor
    · rintro ⟨v,hv,hit,val⟩
      rw [iso.2.2 v hv hit] at val
      exact val
    · intro val
      exact ⟨w, iso.1, iso.2.1, val⟩
  funext i
  rw [same, inverse]

/-- Accept a row only with a verified witness. Everything other than
    one successful extraction for that row may be wrong. -/
def Flag {Attempt : Type} (W : Row → Tuple Part Index → Prop)
    (candidate : Attempt → Row → Tuple Part Index) (r : Row) :=
  ∃ a, W r (candidate a r)

theorem no_false_positive {Attempt : Type} (W : Row → Tuple Part Index → Prop)
    (candidate : Attempt → Row → Tuple Part Index) (r : Row) :
    Flag W candidate r → ∃ w, W r w := by
  rintro ⟨a, h⟩
  exact ⟨_, h⟩

theorem aggregate {Attempt : Type} (W : Row → Tuple Part Index → Prop)
    (U : Attempt → Box Part Index) (code : Index → Bit → Bool)
    (decode : (Bit → Bool) → Index) (inverse : ∀ a, decode (code a) = a)
    (answers : Attempt → Row → Part → Bit → Bool)
    (one : ∀ r, (∃ w, W r w) → ∃ a w, Isolates (W r) (U a) w ∧
      Reads (W r) (U a) code (answers a r)) :
    ∀ r, Flag W (fun a r i => decode (answers a r i)) r ↔ ∃ w, W r w := by
  intro r
  refine ⟨no_false_positive W _ r, fun h => ?_⟩
  obtain ⟨a,w,iso,read⟩ := one r h
  refine ⟨a, ?_⟩
  change W r (fun i => decode (answers a r i))
  rw [recover decode inverse iso read]
  exact iso.1

/-- The two bit positions separating a triple of indices give distinct
    ordered pairs, even if the first position initially separates only two. -/
theorem distinguish (a b c : Bit → Bool) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ i j, (a i,a j) ≠ (b i,b j) ∧ (a i,a j) ≠ (c i,c j) ∧ (b i,b j) ≠ (c i,c j) := by
  have different {f g : Bit → Bool} (ne : f ≠ g) : ∃ i, f i ≠ g i := by
    exact Classical.byContradiction fun no => ne (funext fun i =>
      Classical.byContradiction fun hi => no ⟨i,hi⟩)
  obtain ⟨i,h⟩ := different ab
  by_cases e : a i = c i
  · obtain ⟨j,g⟩ := different ac
    exact ⟨i,j,by grind⟩
  · obtain ⟨j,g⟩ := different bc
    exact ⟨i,j,by grind⟩

#print axioms isolate_from_projections
#print axioms padding
#print axioms recover
#print axioms no_false_positive
#print axioms aggregate
#print axioms distinguish
end Audit187
