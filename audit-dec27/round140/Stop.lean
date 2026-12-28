import Lift

/-! The same price curve with only two output labels. Each vertex either
chooses a branch or stops the computation. -/
noncomputable section
namespace Round140
open Finset AaronsonAmbainis Classical
variable {m h : ℕ} [NeZero m]

abbrev Signal (m h : ℕ) := Vertex m h → Option (Fin m)
abbrev world (h : ℕ) (q : Law (Option (Fin m))) :=
  box (Vertex m h) (Option (Fin m)) q

def strip (d : Option (Fin m)) := d.getD 0

def path (x : Input m h) : Path m h := Classical.choose (path_exists x)

theorem follows_path (x : Input m h) : follows x (path x) := Classical.choose_spec (path_exists x)

def runs (x : Signal m h) (k : Path m h) :=
  ∀ i, x (node k i) = some (k i)

def alive (x : Signal m h) := ∃ k, runs x k

theorem run_path {x : Signal m h} {k : Path m h} (hk : runs x k) :
    follows (strip ∘ x) k := by
  intro i
  simp [hk i, strip]

theorem stable_path {x z : Input m h} {k : Path m h} (hk : follows x k)
    (same : ∀ i, z (node k i) = x (node k i)) : follows z k :=
  fun i => (same i).trans (hk i)

theorem same_alive {x z : Signal m h} {k : Path m h} (hk : follows (strip ∘ x) k)
    (same : ∀ i, z (node k i) = x (node k i)) : alive z ↔ alive x := by
  have hz : follows (strip ∘ z) k := stable_path hk (fun i => congrArg strip (same i))
  constructor
  · rintro ⟨l,hl⟩
    have he := unique_path (run_path hl) hz
    subst l
    exact ⟨k,fun i => (same i).symm.trans (hl i)⟩
  · rintro ⟨l,hl⟩
    have he := unique_path (run_path hl) hk
    subst l
    exact ⟨k,fun i => (same i).trans (hl i)⟩

variable (q : Law (Option (Fin m)))

open Classical in
def left : Bool → world h q → ℝ
  | true => fun _ => 1
  | false => fun x => if alive x then 0 else 1

open Classical in
def weight (k : Path m h) (x : world h q) : ℝ := if runs x k then 1 else 0

def right : Bool → world h q → ℝ
  | true => fun x => ∑ k : Path m h, weight q k x
  | false => fun _ => 1

theorem sums (x : world h q) : right q true x = if alive x then 1 else 0 := by
  simp only [right]
  split
  · rename_i a
    obtain ⟨k,hk⟩ := a
    rw [sum_eq_single k]
    · simp [weight,hk]
    · intro l _ hne
      exact ite_eq_right fun hl => hne (unique_path (run_path hl) (run_path hk))
    · simp
  · rename_i a
    exact sum_eq_zero fun k _ => ite_eq_right fun hk => a ⟨k,hk⟩

theorem stop_certificates {A : ℕ} (ha : h ≤ A) (b : Bool) :
    SupportIsUnionOfSubcubes (Ω:=world h q) A (left q b) := by
  intro x hx
  let k := path (strip ∘ x)
  refine ⟨univ.image (node k),card_image_le.trans (by simpa using ha),fun z same => ?_⟩
  have e : alive z ↔ alive x :=
    same_alive (follows_path _) (fun i => same _ (mem_image_of_mem (node k) (mem_univ i)))
  cases b <;> simpa only [left,e] using hx

theorem stop_degrees {B : ℕ} (hb : h ≤ B) (b : Bool) :
    DegreeAtMost (Ω:=world h q) B (right q b) := by
  cases b with
  | false => exact .reads ∅ (Nat.zero_le _) (fun _ _ _ => rfl)
  | true =>
    suffices all : ∀ S : Finset (Path m h), DegreeAtMost (Ω:=world h q) B
        (fun x => ∑ k ∈ S, weight q k x) from all univ
    intro S
    induction S using Finset.induction_on with
    | empty => exact .reads ∅ (Nat.zero_le _) (fun _ _ _ => by simp)
    | @insert k S hne ih =>
      simp only [sum_insert hne]
      refine .add (.reads (univ.image (node k)) (card_image_le.trans (by simpa using hb)) ?_) ih
      intro x y same
      have eq : runs x k ↔ runs y k := by
        apply forall_congr'
        intro i
        have e : x (node k i) = y (node k i) := same _ (mem_image_of_mem (node k) (mem_univ i))
        rw [e]
      simp only [weight,eq]

theorem stop_disjoint : HaveDisjointSupports (Ω:=world h q) (left q) (right q) := by
  intro i j lt x
  cases i <;> cases j <;> try exact (lt_irrefl _ lt).elim
  · simp only [left,sums]
    split <;> simp
  · exact ((by decide : ¬ (true < false)) lt).elim

open Classical in
def verdict (x : Signal m h) : Bool := if alive x then true else false

theorem stop_separates (t : QueryTree (world h q) Bool) :
    t.Separates (left q) (right q) ↔ ∀ x, t.eval x = verdict x := by
  constructor
  · intro sep x
    have hx : x ∈ t.leaf x := fun _ _ => rfl
    unfold verdict
    split
    · rename_i a
      exact sep x true ⟨x,hx,one_ne_zero⟩ ⟨x,hx,by simp [sums,a]⟩
    · rename_i a
      exact sep x false ⟨x,hx,by simp [left,a]⟩ ⟨x,hx,one_ne_zero⟩
  · rintro good x k ⟨y,hy,ay⟩ ⟨z,hz,bz⟩
    cases k with
    | false =>
      rw [same_eval t x y hy,good]
      by_cases a : alive y <;> simp_all [left,verdict]
    | true =>
      rw [same_eval t x z hz,good]
      by_cases a : alive z <;> simp_all [sums,verdict]

#print axioms follows_path
#print axioms run_path
#print axioms stable_path
#print axioms same_alive
#print axioms sums
#print axioms stop_certificates
#print axioms stop_degrees
#print axioms stop_disjoint
#print axioms stop_separates
end Round140
end
