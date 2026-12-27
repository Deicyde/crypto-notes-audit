import Blocks
set_option autoImplicit false

/-! An exact test for a marker support on k rows, even if there are
more markers than rows. At k ≥ 3, a full balanced k-row test may miss
a failure on 2k−2 rows. -/

namespace Blocks.Lower

variable {X : Type} {k t : Nat}

def Separate (B : Family X k) := ∀ i j v, B i v → B j v → i = j

def Fits (B : Family X k) (q : Nat) :=
  ∀ i, ∃ row : List X, row.length ≤ q ∧ ∀ v, B i v → v ∈ row

/-- Each row can hide the entire support of its own, distinct marker. -/
def Packs (B : Family X k) (p : X → Fin t) :=
  ∃ f : Fin k → Fin t, (∀ i j, f i = f j → i = j) ∧
    ∀ i v, p v = f i → B i v

private theorem twoOff {B : Family X k} (hk : 3 ≤ k)
    (sep : Separate B) (v : X) :
    ∃ i j, i ≠ j ∧ ¬B i v ∧ ¬B j v := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  let c : Fin k := ⟨2, by omega⟩
  have ab : a ≠ b := by simp [a,b]
  have ac : a ≠ c := by simp [a,c]
  have bc : b ≠ c := by simp [b,c]
  by_cases ha : B a v
  · exact ⟨b, c, bc, fun hb => ab (sep a b v ha hb), fun hc => ac (sep a c v ha hc)⟩
  by_cases hb : B b v
  · exact ⟨a, c, ac, ha, fun hc => bc (sep b c v hb hc)⟩
  exact ⟨a, b, ab, ha, hb⟩

theorem criterion (p : X → Fin t) (B : Family X k) (hk : 3 ≤ k)
    (full : ∀ j, ∃ v, p v = j) (sep : Separate B) :
    OneProduct B (Markers p) ↔ ¬Packs B p := by
  classical
  constructor
  · rintro ⟨H,locality,exactly⟩ ⟨f,_,inside⟩
    have zero : Markers p (fun _ => False) := by
      apply (exactly _).2
      intro i
      apply locality i (fun v => p v = f i)
      · intro v hv
        exact iff_false_intro (fun eq => hv (inside i v eq))
      exact (exactly _).1 ⟨f i,fun _ => Iff.rfl⟩ i
    obtain ⟨j,hj⟩ := zero
    obtain ⟨v,hv⟩ := full j
    exact (hj v).2 hv
  · intro noPack
    let H := fun (i : Fin k) (x : Point X) => ∃ j, ∀ v, ¬B i v → (x v ↔ p v = j)
    refine ⟨H, ?_, ?_⟩
    · rintro i x y agree ⟨j,hj⟩
      exact ⟨j,fun v off => (agree v off).symm.trans (hj v off)⟩
    intro x
    constructor
    · rintro ⟨j,hj⟩ i
      exact ⟨j,fun v _ => hj v⟩
    intro all
    apply Classical.byContradiction
    intro missing
    let f := fun i => Classical.choose (all i)
    have agree : ∀ i v, ¬B i v → (x v ↔ p v = f i) := fun i => Classical.choose_spec (all i)
    have inj : ∀ i j, f i = f j → i = j := by
      intro i j eq
      apply Classical.byContradiction
      intro ne
      apply missing
      refine ⟨f i, fun v => ?_⟩
      by_cases h : B i v
      · rw [eq]
        exact agree j v (fun h' => ne (sep i j v h h'))
      exact agree i v h
    have zero : ∀ v, ¬x v := by
      intro v hv
      obtain ⟨i,j,ne,off,off'⟩ := twoOff hk sep v
      exact ne (inj i j (((agree i v off).1 hv).symm.trans ((agree j v off').1 hv)))
    exact noPack ⟨f, inj, fun i v eq => Classical.byContradiction
      (fun off => zero v ((agree i v off).2 eq))⟩

private theorem contained {m : Nat} {Y : Type} (f : Fin m → Y)
    (inj : ∀ i j, f i = f j → i = j) (row : List Y)
    (inside : ∀ i, f i ∈ row) : m ≤ row.length := by
  have nd : ((List.finRange m).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_finRange m).imp (fun {a b} h eq => h (inj a b eq))
  have sub : (List.finRange m).map f ⊆ row := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact inside i
  simpa using nd.length_le_of_subset sub

/-- Split each of k−1 consecutive intervals of 2k positions into
one singleton and one group of 2k−1 positions. -/
def partition (hk : 3 ≤ k) (x : Fin ((k-1)*(2*k))) : Fin (2*k-2) :=
  ⟨(if x.val % (2*k) = 0 then 0 else k-1) + x.val / (2*k), by
    have h := (Nat.div_lt_iff_lt_mul (show 0 < 2*k by omega)).2 x.isLt
    split <;> omega⟩

private def pos (j : Fin (k-1)) (b : Fin (2*k)) : Fin ((k-1)*(2*k)) :=
  ⟨b.val + j.val*(2*k), by
    have h := Nat.mul_le_mul_right (2*k) j.isLt
    rw [Nat.succ_mul] at h
    omega⟩

private theorem atPos (hk : 3 ≤ k) (j : Fin (k-1)) (b : Fin (2*k)) :
    (partition hk (pos j b)).val = (if b.val = 0 then 0 else k-1) + j.val := by
  simp only [pos, partition, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt,
    Nat.add_mul_div_right _ _ (show 0 < 2*k by omega), Nat.div_eq_of_lt b.isLt, Nat.zero_add]

theorem full (hk : 3 ≤ k) (i : Fin (2*k-2)) : ∃ v, partition hk v = i := by
  by_cases h : i.val < k-1
  · refine ⟨pos ⟨i.val,h⟩ ⟨0,by omega⟩, Fin.ext ?_⟩
    rw [atPos]
    exact Nat.zero_add _
  · refine ⟨pos ⟨i.val-(k-1),by omega⟩ ⟨1,by omega⟩, Fin.ext ?_⟩
    rw [atPos]
    simp only [Nat.one_ne_zero, ite_false]
    omega

theorem noPacking (hk : 3 ≤ k) (B : Family (Fin ((k-1)*(2*k))) k)
    (fits : Fits B (2*k-2)) : ¬Packs B (partition hk) := by
  rintro ⟨f,inj,inside⟩
  have small : ∀ i, (f i).val < k-1 := by
    intro i
    apply Classical.byContradiction
    intro large
    let j : Fin (k-1) := ⟨(f i).val-(k-1),by omega⟩
    let g := fun s : Fin (2*k-1) => pos j ⟨s.val+1,by omega⟩
    have distinct : ∀ a b, g a = g b → a = b := by
      intro a b eq
      have same := congrArg Fin.val eq
      simp only [g,pos] at same
      exact Fin.ext (by omega)
    obtain ⟨row,short,cover⟩ := fits i
    have long : 2*k-1 ≤ row.length := by
      apply contained g distinct row
      intro s
      apply cover
      apply inside i
      apply Fin.ext
      unfold g
      rw [atPos]
      simp only [j,Nat.add_one_ne_zero, ite_false]
      omega
    omega
  let code := fun i => (⟨(f i).val,small i⟩ : Fin (k-1))
  have few := contained code (fun i j eq => inj i j (Fin.ext (congrArg (@Fin.val (k-1)) eq)))
    (List.finRange (k-1)) (fun _ => List.mem_finRange _)
  rw [List.length_finRange] at few
  omega

theorem balancedWidth (hk : 3 ≤ k) :
    (k-1)*(2*k) = k*(2*k-2) ∧ (k-1)*(2*k)/k = 2*k-2 := by
  have total : (k-1)*(2*k) = k*(2*k-2) := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_comm k 2]
  exact ⟨total, by rw [total, Nat.mul_div_cancel_left _ (show 0 < k by omega)]⟩

theorem sharpFailure (hk : 3 ≤ k) :
    (∀ B : Family (Fin ((k-1)*(2*k))) k, Separate B → Fits B (2*k-2) →
      OneProduct B (Markers (partition hk))) ∧
    ¬OneProduct (fun i v => partition hk v = i) (Markers (partition hk)) := by
  constructor
  · exact fun B sep fits => (criterion _ B hk (full hk) sep).2 (noPacking hk B fits)
  · intro ok
    have sep : Separate (fun i v => partition hk v = i) :=
      fun _ _ _ hi hj => hi.symm.trans hj
    exact (criterion _ _ (by omega) (full hk) sep).1 ok
      ⟨id,fun _ _ e => e,fun _ _ e => e⟩

#print axioms criterion
#print axioms full
#print axioms noPacking
#print axioms balancedWidth
#print axioms sharpFailure
end Blocks.Lower
