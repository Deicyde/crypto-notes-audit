import SizeDepth.Exponents
import Shared.Complexity.Timed.Diagonal
import SlotsMachine

namespace SizeDepth.GuessedPacking
open Complexity Shared

abbrev TapeWord := List Bool

/-- Use the actual diagonal computation, with a time limit of n³ + n. -/
noncomputable def U (x : TapeWord) : TapeWord :=
  ((TuringMachine.ofString x).result x (x.length * x.length ^ 2 + x.length)).getD []

theorem U_polytime : PolyTime U := by
  unfold U
  exact PTime.polyTime (by ptime)

/-- Every sufficiently long extension of one fixed prefix works. -/
theorem prefix_agreement {f : TapeWord → TapeWord}
    (fast : InTime (fun x => x) f fun x => x.length ^ 2) :
    ∃ d : TapeWord, ∃ c : ℕ, ∀ x : TapeWord, c ≤ x.length → (∃ z, x = d ++ z) →
      U x = f x := by
  obtain ⟨M, c, out⟩ := fast
  obtain ⟨d, pre⟩ := M.exists_description
  refine ⟨d, c, fun x large head => ?_⟩
  have same : TuringMachine.ofString x = M := by
    obtain ⟨z, rfl⟩ := head
    exact pre z
  have halts := (out x).mono (Nat.add_le_add (Nat.mul_le_mul_right (x.length ^ 2) large) large)
  simp only [U, same, TuringMachine.result_eq_some.2 halts, Option.getD_some]

/-- Encode the fields in the order seen by the backwards reader. -/
def payload (bit : Bool) : List ℕ → TapeWord
  | [] => []
  | k :: ks => List.replicate k bit ++ (!bit) :: payload bit ks

def guess (bit : Bool) (i : ℕ) (x : TapeWord) : ℕ := (SlotsMachine.chunk bit i x.reverse).length

theorem read_payload (bit : Bool) (i : ℕ) (ks : List ℕ) (tail : TapeWord)
    (hi : i < ks.length) : (SlotsMachine.chunk bit i (payload bit ks ++ tail)).length = ks[i] := by
  induction ks generalizing i with
  | nil => simp at hi
  | cons k ks ih =>
    rw [payload, List.append_assoc, List.cons_append]
    cases i with
    | zero => rw [SlotsMachine.selected, List.length_replicate]; rfl
    | succ i =>
      rw [SlotsMachine.skip]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

/-- The length of a slot, including its one-bit delimiter, is o(n). -/
def Small (f : Nat → Nat) : Prop :=
  ∀ C : Nat, ∃ n₀, ∀ n ≥ n₀, C * f n ≤ n

theorem small_plus (f g : Nat → Nat) (hf : Small f) (hg : Small g) :
    Small (fun n => f n + g n) := by
  intro C
  obtain ⟨a,ha⟩ := hf (2*C)
  obtain ⟨b,hb⟩ := hg (2*C)
  refine ⟨a+b,fun n hn => ?_⟩
  have x := ha n (by omega)
  have y := hb n (by omega)
  rw [Nat.mul_assoc] at x y
  rw [Nat.mul_add]
  omega

def HasSlots (x : TapeWord) (ks : List Nat) : Prop :=
  ∀ i, ∀ h : i < ks.length, guess false i x = ks[i]

theorem payload_size (ks : List Nat) :
    (payload false ks).length = ks.sum + ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [payload, List.length_append, List.length_replicate, List.length_cons, List.sum_cons, ih]
    omega

theorem splice (d : TapeWord) (ks : List Nat) (n : Nat) (fit : d.length + (ks.sum + ks.length) ≤ n) :
    ∃ x : TapeWord, x.length = n ∧ (∃ z, x = d ++ z) ∧ HasSlots x ks := by
  let pad := List.replicate (n - d.length - (payload false ks).length) false
  let x := d ++ (pad ++ (payload false ks).reverse)
  refine ⟨x,?_,⟨_,rfl⟩,?_⟩
  · simp only [x, pad, List.length_append, List.length_replicate, List.length_reverse, payload_size]
    omega
  · intro i hi
    have e : x.reverse = payload false ks ++ (pad.reverse ++ d.reverse) := by
      simp [x]
    unfold guess
    rw [e]
    exact read_payload false i ks _ hi

/-- A stage need agree only on words carrying the right value in its own
slot. The values may depend on the length in an uncomputable way. -/
def Stage (i : Nat) (Y Z : Lang) : Prop :=
  ∃ k : Nat → Nat, Small (fun n => k n + 1) ∧
    ∃ n₀, ∀ x : TapeWord, n₀ ≤ x.length → guess false i x = k x.length → (x ∈ Z ↔ x ∈ Y)

def Tracks (i : Nat) (D Y : Lang) : Prop :=
  ∃ ks : Nat → List Nat, (∀ n, (ks n).length = i) ∧
    Small (fun n => (ks n).sum + (ks n).length) ∧
    ∃ n₀, ∀ x : TapeWord, n₀ ≤ x.length → HasSlots x (ks x.length) → (x ∈ Y ↔ x ∈ D)

theorem extend {i : Nat} {D Y Z : Lang} (before : Tracks i D Y)
    (one : Stage i Y Z) : Tracks (i+1) D Z := by
  obtain ⟨ks,len,small,a,base⟩ := before
  obtain ⟨k,short,b,step⟩ := one
  refine ⟨fun n => ks n ++ [k n], fun n => by simp [len], ?_, a+b, fun x large slots => ?_⟩
  · have h := small_plus _ _ small short
    intro C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,fun n hn => ?_⟩
    have e : (ks n ++ [k n]).sum + (ks n ++ [k n]).length =
        (ks n).sum + (ks n).length + (k n + 1) := by
      simp [List.sum_append]; omega
    dsimp only
    rw [e]
    exact hN n hn
  · have hi : i < (ks x.length ++ [k x.length]).length := by simp [len]
    have last := slots i hi
    rw [List.getElem_append_right (by rw [len] <;> exact Nat.le_refl _)] at last
    simp only [len, Nat.sub_self, List.getElem_cons_zero] at last
    refine (step x (by omega) last).trans (base x (by omega) ?_)
    intro j hj
    have eq := slots j (by simp only [List.length_append]; omega)
    rwa [List.getElem_append_left hj] at eq

#print axioms prefix_agreement
#print axioms splice
end SizeDepth.GuessedPacking

/-!
# A pair of suffix fields per round

The original single-field argument already handles an arbitrary list of
fields. We only need to track two at once through a single time improvement.
The intermediate set used to join two fields is never evaluated by a
machine. In particular it need not be decidable.
-/

namespace SizeDepth.GuessedPacking.Pair
open Complexity Shared

def Stage (i : Nat) (Y Z : Lang) : Prop :=
  ∃ w k : Nat → Nat, Small (fun n => w n + 1) ∧ Small (fun n => k n + 1) ∧
    ∃ n₀, ∀ x : TapeWord, n₀ ≤ x.length →
      guess false (2*i) x = w x.length → guess false (2*i+1) x = k x.length →
      (x ∈ Z ↔ x ∈ Y)

theorem append_pair {i : Nat} {D Y Z : Lang}
    (before : Tracks (2*i) D Y) (one : Stage i Y Z) :
    Tracks (2*(i+1)) D Z := by
  obtain ⟨w,k,sw,sk,n₀,agreement⟩ := one
  -- With the width right, X agrees with Y by definition. With the
  -- packing right, X agrees with Z in either case.
  let X : Lang := {x | if guess false (2*i) x = w x.length then x ∈ Y else x ∈ Z}
  have a : GuessedPacking.Stage (2*i) Y X := by
    refine ⟨w,sw,0,fun x _ hit => ?_⟩
    change (if guess false (2*i) x = w x.length then x ∈ Y else x ∈ Z) ↔ x ∈ Y
    rw [ite_eq_left hit]
  have b : GuessedPacking.Stage (2*i+1) X Z := by
    refine ⟨k,sk,n₀,fun x large hit => ?_⟩
    change x ∈ Z ↔ (if guess false (2*i) x = w x.length then x ∈ Y else x ∈ Z)
    split
    · exact agreement x large (by assumption) hit
    · exact Iff.rfl
  rw [show 2*(i+1) = 2*i+1+1 by omega]
  exact extend (extend before a) b

/-- Each faster machine has the promised running time everywhere. Only
agreement is restricted to the inputs matching both layout fields. -/
def OneStage (c : ℝ) : Prop :=
  ∀ (i : ℕ) (a b : ℝ), 1 < a → 1 ≤ b → b < a → 3 / 4 * c * a < b →
    ∀ Y ∈ ATIME (power a), ∃ Z ∈ ATIME (power b), Stage i Y Z

/-- The final machine is fixed before the reference language D is selected.
This lets us defer the first two field values until we know the length of
that machine's final reduction. No ATIME assumption is made on D. -/
theorem collapse {ε : ℝ} (pos : 0 < ε) (advance : OneStage (4 / 3 - ε))
    (j i : ℕ) (Y : Lang) (hY : Y ∈ ATIME (power ((1 + ε / 4) ^ j))) :
    ∃ Z ∈ ATIME (power 1), ∃ m, ∀ D, Tracks (2*i) D Y → Tracks m D Z := by
  induction j generalizing i Y with
  | zero => exact ⟨Y, by simpa using hY, 2*i, fun _ s => s⟩
  | succ j ih =>
    have one : 1 ≤ (1 + ε / 4) ^ j := one_le_pow₀ (by linarith)
    have p : 0 < (1 + ε / 4) ^ j := zero_lt_one.trans_le one
    have drop : (1 + ε / 4) ^ j < (1 + ε / 4) ^ (j + 1) := by
      rw [pow_succ]
      exact lt_mul_of_one_lt_right p (by linarith)
    have gain : 3 / 4 * (4 / 3 - ε) * (1 + ε / 4) < 1 := by nlinarith
    have strict : 3 / 4 * (4 / 3 - ε) * (1 + ε / 4) ^ (j + 1) < (1 + ε / 4) ^ j := by
      rw [pow_succ]
      linarith [mul_lt_mul_of_pos_right gain p]
    obtain ⟨Z,hZ,t⟩ := advance i _ _ (one.trans_lt drop) one drop strict Y hY
    obtain ⟨V,hV,m,lift⟩ := ih (i+1) Z hZ
    exact ⟨V,hV,m,fun D s => lift D (append_pair s t)⟩

theorem empty_tracks (D : Lang) : Tracks (2*0) D D := by
  refine ⟨fun _ => [], fun _ => rfl, ?_, 0, fun _ _ _ => Iff.rfl⟩
  intro C
  exact ⟨0, fun n _ => by simp⟩

/-- Any list of sublinear total size is compatible with any fixed
machine-description prefix at all sufficiently large input lengths. -/
theorem contradict_prefix {D Z : Lang} {m : ℕ}
    (track : Tracks m D Z) (d : TapeWord) (c : ℕ)
    (opposite : ∀ x : TapeWord, c ≤ x.length → (∃ z, x = d ++ z) → (x ∈ D ↔ x ∉ Z)) :
    False := by
  obtain ⟨ks,_,small,A,same⟩ := track
  obtain ⟨b,slack⟩ := small 2
  let n := A + b + c + 2 * d.length
  have fit : d.length + ((ks n).sum + (ks n).length) ≤ n := by
    have h := slack n (by unfold n; omega)
    dsimp only at h
    unfold n at *
    omega
  obtain ⟨x,len,head,slots⟩ := splice d (ks n) n fit
  have neq := opposite x (by rw [len]; unfold n; omega) head
  have eq := same x (by rw [len]; unfold n; omega) (by rw [len]; exact slots)
  have no : x ∉ Z := fun z => neq.mp (eq.mp z) z
  exact no (eq.mpr (neq.mpr no))

#print axioms append_pair
#print axioms collapse
#print axioms contradict_prefix
end SizeDepth.GuessedPacking.Pair
