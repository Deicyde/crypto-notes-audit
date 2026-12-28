import WordSource
import Interface
import Bounds

open Complexity.WordRAM RamLinearTime Widen
namespace Uniform165

variable {x : Input} {t u r : Nat} {y : List Nat}

/-- The physical read-only input and the padded list for exists_tester. -/
def raw (x : Input) (t : Nat) (y : List Nat) (u : Nat) :=
  [x.length, t] ++ x.entries ++ y ++ [u]

def padded (x : Input) (t : Nat) (y : List Nat) (u r : Nat) :=
  x.length :: u % 2^r :: t :: (x.entries ++ (cut r y ++
    List.replicate (2^r - (x.length + y.length + 4)) 0))

theorem raw_last (x : Input) (t : Nat) (y : List Nat) (u : Nat) :
    (raw x t y u).getD ((raw x t y u).length-1) 0 = u := by
  unfold raw
  let a := [x.length,t] ++ x.entries ++ y
  change (a ++ [u]).getD ((a ++ [u]).length-1) 0 = u
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem padded_length (room : x.length + y.length + 4 ≤ 2^r) (t u : Nat) :
    (padded x t y u r).length = 2^r - 1 := by
  simp only [padded,cut,List.length_cons,List.length_append,List.length_map,List.length_replicate]
  unfold Input.length at *
  omega

private theorem fold_max (a : List Nat) (b : Nat) (small : ∀ v ∈ a, v ≤ b) :
    a.foldr max b = b := by
  induction a with
  | nil => rfl
  | cons v a ih =>
    rw [List.foldr_cons, ih (fun j hj => small j (List.mem_cons_of_mem _ hj))]
    exact Nat.max_eq_right (small v List.mem_cons_self)

theorem padded_scale (room : x.length + y.length + 4 ≤ 2^r) (fits : t < 2^r) (u : Nat) :
    scale (padded x t y u r) = 2^r - 1 := by
  rw [scale, padded_length room, fold_max]
  intro a ha
  suffices a < 2^r by omega
  simp only [padded, List.mem_cons, List.mem_append] at ha
  rcases ha with rfl | rfl | rfl | ha | ha | ha
  · omega
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact fits
  · exact Nat.lt_trans (x.small _ ha) (by unfold Input.length at *; omega)
  · exact (cut_legal (w := r) (ys := y) rfl).2 a ha
  · have zero := (List.mem_replicate.mp ha).2
    omega

theorem padded_log (room : x.length + y.length + 4 ≤ 2^r) (fits : t < 2^r) (u : Nat) :
    (scale (padded x t y u r)).log2 + 1 = r := by
  rw [padded_scale room fits]
  have pos : r ≠ 0 := by intro h; simp [h] at room
  have nz : 2^r - 1 ≠ 0 := by omega
  have l : 2^(r-1) < 2^r := Nat.pow_lt_pow_right (by decide) (by omega)
  have a := (Nat.le_log2 nz).2 (show 2^(r-1) ≤ 2^r-1 by omega)
  have b := (Nat.log2_lt nz).2 (show 2^r-1 < 2^r by omega)
  omega

/-- Read the projected data without ever scanning or storing the padding. -/
theorem data_read (small : x.length < 2^r) (t u i : Nat) (y : List Nat) :
    (padded x t y u r).getD (i+3) 0 = (x.entries ++ y).getD i 0 % 2^r := by
  change (x.entries ++ (cut r y ++ List.replicate (2^r-(x.length+y.length+4)) 0)).getD i 0 = _
  simp only [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge i x.entries.length with inside | beyond
  · rw [List.getElem?_append_left inside, List.getElem?_append_left inside,
      List.getElem?_eq_getElem inside, Option.getD_some,
      Nat.mod_eq_of_lt (Nat.lt_trans (x.small _ (List.getElem_mem inside)) small)]
  rw [List.getElem?_append_right beyond, List.getElem?_append_right beyond, cut]
  rcases Nat.lt_or_ge (i-x.entries.length) y.length with inside | outside
  · rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map,
      List.getElem?_eq_getElem inside]
    rfl
  rw [List.getElem?_append_right (by simpa using outside), List.getElem?_eq_none outside,
    List.getElem?_replicate]
  split <;> simp

theorem library_read (small : x.length < 2^r) (t u i : Nat) (y : List Nat) :
    (padded x t y u r).getD (i+3) 0 =
      if i+3 < (raw x t y u).length then (raw x t y u).getD (i+2) 0 % 2^r else 0 := by
  rw [data_read small]
  let a := x.entries ++ y
  have h : raw x t y u = x.length :: t :: (a ++ [u]) := by simp [raw,a]
  rw [h]
  change a.getD i 0 % 2^r = if i+3 < (x.length :: t :: (a ++ [u])).length then
    (a ++ [u]).getD i 0 % 2^r else 0
  simp only [List.length_cons, List.length_append, List.length_nil, List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (show i < a.length by omega)]
  · rw [List.getElem?_eq_none (show a.length ≤ i by omega)]
    simp

theorem memory_read {N : Nat} (room : x.length + y.length + 4 ≤ 2^r) (big : 2^r ≤ N)
    (mem : Nat → Nat) (low : ∀ i < N, mem i = (x.entries ++ y).getD i 0) (t u i : Nat) :
    (padded x t y u r).getD (i+3) 0 = if i+3 < 2^r-1 then mem i % 2^r else 0 := by
  split
  · rw [data_read (by omega), low i (by omega)]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [padded_length room]; omega)]
    rfl

theorem store_high {N : Nat} (mem : Nat → Nat) (low : ∀ i < N, mem i = (x.entries ++ y).getD i 0)
    (j b : Nat) : ∀ i < N, Function.update mem (N+j) b i = (x.entries ++ y).getD i 0 := by
  intro i hi
  rw [Function.update, ite_eq_right (by omega), low i hi]

#print axioms raw_last
#print axioms padded_length
#print axioms padded_scale
#print axioms padded_log
#print axioms data_read
#print axioms library_read
#print axioms memory_read
#print axioms store_high
end Uniform165
