import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Piecewise

/-! A complete m-ary tree, addressed by the digits read so far. A batch
of q coordinates can be answered so that k new reads along any compatible
path require q ≥ 1 + m + ... + m^(k-1). -/
namespace Round140
open Finset Classical
variable {m h : ℕ} [NeZero m]

abbrev Path (m h : ℕ) := Fin h → Fin m
abbrev Vertex (m h : ℕ) := Fin h × Path m h
abbrev Input (m h : ℕ) := Vertex m h → Fin m

def node (k : Path m h) (i : Fin h) : Vertex m h :=
  (i, fun j => if j < i then k j else 0)

def follows (x : Input m h) (k : Path m h) := ∀ i, x (node k i) = k i

theorem node_congr {k l : Path m h} (i : Fin h) (same : ∀ j < i, k j = l j) :
    node k i = node l i := by
  unfold node
  congr 1
  funext j
  split
  · exact same j ‹_›
  · rfl

theorem prefix_path (x : Input m h) (s : ℕ) (hs : s ≤ h) :
    ∃ k : Path m h, ∀ j, j.val < s → x (node k j) = k j := by
  induction s with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ s ih =>
    obtain ⟨k,hk⟩ := ih (by omega)
    let i : Fin h := ⟨s,hs⟩
    let l := Function.update k i (x (node k i))
    have same (j : Fin h) (hj : j < i) : l j = k j := by simp [l,hj.ne]
    refine ⟨l, fun j hj => ?_⟩
    have le : j ≤ i := Nat.le_of_lt_succ hj
    rw [node_congr (k:=l) (l:=k) j (fun u hu => same u (hu.trans_le le))]
    rcases le.eq_or_lt with e|e
    · subst j
      simp [l]
    · rw [same j e]
      exact hk j e

theorem path_exists (x : Input m h) : ∃ k, follows x k := by
  obtain ⟨k,hk⟩ := prefix_path x h le_rfl
  exact ⟨k,fun j => hk j j.isLt⟩

theorem unique_path {k l : Path m h} {x : Input m h} (a : follows x k) (b : follows x l) : k = l := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih => rw [← a i,← b i,node_congr i ih]

def cost (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + m * cost m k

def below (u v : Vertex m h) : Prop := u.1 < v.1 ∧ ∀ j < u.1, v.2 j = u.2 j

open Classical in
noncomputable def down (S : Finset (Vertex m h)) (u : Vertex m h) := S.filter (below u)

noncomputable def branch (S : Finset (Vertex m h)) (u : Vertex m h) (b : Fin m) :=
  (down S u).filter (fun v => v.2 u.1 = b)

def Good (S : Finset (Vertex m h)) (y : Input m h) :=
  ∀ u, m * (branch S u (y u)).card ≤ (down S u).card

theorem good_exists (S : Finset (Vertex m h)) : ∃ y, Good S y := by
  suffices e : ∀ u, ∃ b, m * (branch S u b).card ≤ (down S u).card from
    Classical.skolem.mp e
  intro u
  let n := (down S u).card / m + 1
  have pos := NeZero.pos m
  have hlt : (down S u).card < (univ : Finset (Fin m)).card * n := by
    rw [card_univ,Fintype.card_fin,Nat.mul_comm,← Nat.div_lt_iff_lt_mul pos]
    exact Nat.lt_succ_self _
  obtain ⟨b,_,hb⟩ := exists_card_fiber_lt_of_card_lt_mul
    (f := fun v : Vertex m h => v.2 u.1) hlt
  exact ⟨b,by rw [Nat.mul_comm,← Nat.le_div_iff_mul_le pos]; exact Nat.le_of_lt_succ hb⟩

theorem covers (S : Finset (Vertex m h)) (k : Path m h) {i j : Fin h} (lt : i < j)
    (v : Vertex m h) (hv : v ∈ S) (reach : v = node k j ∨ below (node k j) v) :
    v ∈ branch S (node k i) (k i) := by
  have pre (u : Fin h) (hu : u < j) : v.2 u = k u := by
    rcases reach with rfl|h'
    · simp [node,hu]
    · rw [h'.2 u hu]
      simp [node,hu]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,?_,?_⟩, pre i lt⟩
  · rcases reach with rfl|h'
    · exact lt
    · exact lt.trans h'.1
  · intro u hu
    change u < i at hu
    rw [pre u (hu.trans lt)]
    simp [node,hu]

theorem price (S : Finset (Vertex m h)) {y : Input m h} (hy : Good S y) (k : Path m h)
    (T : Finset (Fin h)) (U : Finset (Vertex m h))
    (inside : ∀ i ∈ T, node k i ∈ U ∧ node k i ∈ S ∧ down S (node k i) ⊆ U)
    (answer : ∀ i ∈ T, y (node k i) = k i) : cost m T.card ≤ U.card := by
  induction T using Finset.strongInductionOn generalizing U
  rename_i T ih
  ·
    rcases T.eq_empty_or_nonempty with rfl|ne
    · simp [cost]
    let i := T.min' ne
    have hi : i ∈ T := min'_mem T ne
    have sub : T.erase i ⊂ T := erase_ssubset hi
    have step : cost m (T.erase i).card ≤ (branch S (node k i) (k i)).card := by
      apply ih _ sub
      · intro j hj
        obtain ⟨neq,mem⟩ := mem_erase.mp hj
        have lt : i < j := lt_of_le_of_ne (min'_le T j mem) (Ne.symm neq)
        refine ⟨covers S k lt _ (inside j mem).2.1 (Or.inl rfl),(inside j mem).2.1,?_⟩
        intro v hv
        obtain ⟨hs,hb⟩ := mem_filter.mp hv
        exact covers S k lt v hs (Or.inr hb)
      · exact fun j hj => answer j (mem_of_mem_erase hj)
    have paid := hy (node k i)
    rw [answer i hi] at paid
    have gap : (down S (node k i)).card < U.card := by
      apply card_lt_card
      refine ⟨(inside i hi).2.2,fun rev => ?_⟩
      have loop := (mem_filter.mp (rev (inside i hi).1)).2
      exact (lt_irrefl _) loop.1
    have a := (Nat.mul_le_mul_left m step).trans paid
    rw [← card_erase_add_one hi,cost]
    omega

#print axioms node_congr
#print axioms prefix_path
#print axioms path_exists
#print axioms unique_path
#print axioms good_exists
#print axioms covers
#print axioms price
end Round140
