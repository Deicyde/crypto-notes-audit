import Bare
import Depth
import Shared.ProofSystems.Frege.Depth

/-! Match the lower bound using Shoenfield's five original core rules.
The basic clause syntax, flatness predicate and list of false literals
come from the previous comparison in v1-audit/171/Depth.lean. -/
namespace Bare171
open ProofSystems ProofSystems.Frege Formula Audit171

def Two (Φ : CNF Nat) (B : Form) :=
  ∃ l, Derivation (Shoenfield.core.Infers (hyp Φ)) l ∧ B ∈ l ∧ ∀ Z ∈ l, Z.alternations ≤ 2

variable {Φ : CNF Nat} {D E H : Form}

theorem flat_depth (h : Flat D) : D.depth ≤ 1 := by
  suffices D.depth ≤ 1 ∧ (D.isOr = false → D.depth = 0) from this.1
  induction h with
  | zero => exact ⟨by decide,fun _ => rfl⟩
  | atom l => rcases l with ⟨_,_|_⟩ <;> exact ⟨Nat.zero_le _,fun _ => rfl⟩
  | join a b ia ib =>
    refine ⟨Nat.max_le.mpr ⟨?_,?_⟩,fun h => by contradiction⟩
    · split
      · exact ia.1
      · rename_i h
        rw [ia.2 (by simpa using h)]
        exact Nat.le_refl _
    · split
      · exact ib.1
      · rename_i h
        rw [ib.2 (by simpa using h)]
        exact Nat.le_refl _

theorem Two.one (h : Two Φ D) (i : Shoenfield.core.Infers (hyp Φ) [D] E) (f : Flat E) :
    Two Φ E := by
  obtain ⟨l,de,mem,all⟩ := h
  exact ⟨_,de.cons i (by simpa using mem),List.mem_cons_self,
    List.forall_mem_cons.mpr ⟨Nat.le_trans f.bound (by decide),all⟩⟩

theorem Two.expand (h : Two Φ D) (e : Flat E) (d : Flat D) : Two Φ (E ⋎ D) :=
  h.one (.rule (r := Shoenfield.core[1]) (sub D E bot) (List.getElem_mem _)) (.join e d)

theorem Two.assoc (h : Two Φ (D ⋎ E ⋎ H)) (d : Flat D) (e : Flat E) (f : Flat H) :
    Two Φ ((D ⋎ E) ⋎ H) :=
  h.one (.rule (r := Shoenfield.core[3]) (sub D E H) (List.getElem_mem _)) (.join (.join d e) f)

theorem Two.contract (h : Two Φ (D ⋎ D)) (d : Flat D) : Two Φ D :=
  h.one (.rule (r := Shoenfield.core[2]) (sub D bot bot) (List.getElem_mem _)) d

theorem Two.cut (h : Two Φ (D ⋎ E)) (g : Two Φ (D.not ⋎ H)) (e : Flat E) (f : Flat H) :
    Two Φ (E ⋎ H) := by
  obtain ⟨l,dl,ml,al⟩ := h
  obtain ⟨k,dk,mk,ak⟩ := g
  have i : Shoenfield.core.Infers (hyp Φ) [D ⋎ E,D.not ⋎ H] (E ⋎ H) :=
    .rule (r := Shoenfield.core[4]) (sub D E H) (List.getElem_mem _)
  exact ⟨_,(dl.append dk).cons i (by simp [ml,mk]),List.mem_cons_self,
    List.forall_mem_cons.mpr ⟨Nat.le_trans (Flat.join e f).bound (by decide),
      List.forall_mem_append.mpr ⟨al,ak⟩⟩⟩

/-- Only this use of excluded middle can require two layers. -/
theorem em_two (d : Flat D) : Two Φ (D.not ⋎ D) := by
  have axm : Shoenfield.core.Infers (hyp Φ) [] (D.not ⋎ D) :=
    .rule (r := Shoenfield.core[0]) (sub D bot bot) (List.getElem_mem _)
  have dep := flat_depth d
  have low : (D.not ⋎ D).alternations ≤ 2 := by
    apply Nat.le_trans (alternations_le_depth _)
    apply Nat.le_trans (depth_or_le _ _)
    exact Nat.succ_le_succ (Nat.max_le.mpr ⟨dep,dep⟩)
  exact ⟨_,.cons .nil axm (by simp),List.mem_cons_self,by simpa using low⟩

theorem Two.comm (h : Two Φ (D ⋎ E)) (d : Flat D) (e : Flat E) : Two Φ (E ⋎ D) :=
  h.cut (em_two d) e d

theorem Two.turn (h : Two Φ ((D ⋎ E) ⋎ H)) (d : Flat D) (e : Flat E) (f : Flat H) :
    Two Φ (E ⋎ (H ⋎ D)) :=
  (((h.comm (.join d e) f).assoc f d e).comm (.join f d) e)

def acc (l : List L) (z : Form) := l.foldl (fun u x => u ⋎ lit x) z

theorem flat_acc (l : List L) (z : Form) (f : Flat z) : Flat (acc l z) := by
  induction l generalizing z with
  | nil => exact f
  | cons x _ ih => exact ih _ (.join f (.atom x))

/-- Scan a subsequence. Append the scanned literals on the right of
the accumulator so that the core's one-way associativity suffices. -/
theorem two_scan {s t : List L} (h : s.Sublist t) (z : Form) (f : Flat z)
    (a : Two Φ (shift s z)) : Two Φ (acc t z) := by
  induction h generalizing z with
  | slnil => exact a
  | @cons s t x _ ih =>
    apply ih _ (.join f (.atom x))
    cases s with
    | nil => exact (a.expand (.atom x) f).comm (.atom x) f
    | cons y r =>
      have g := form_flat (y::r)
      have hz : Two Φ (form (y::r) ⋎ z) := a
      exact ((hz.expand (.atom x) (.join g f)).assoc (.atom x) g f).turn (.atom x) g f
  | @cons_cons s t x _ ih =>
    apply ih _ (.join f (.atom x))
    cases s with
    | nil => exact Two.comm (D := lit x) a (.atom x) f
    | cons y r => exact Two.turn a (.atom x) (form_flat (y::r)) f

theorem two_leaf {c t : List L} (h : c ∈ Φ) (subc : c ⊆ t) : Two Φ (acc t bot) := by
  let s := t.filter (fun l => decide (l ∈ c))
  have mem (l : L) : l ∈ s ↔ l ∈ c := by
    simp only [s,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨subc m,m⟩⟩
  apply two_scan (s:=s) List.filter_sublist _ .zero
  have copy : (form s).IsClause c := by
    cases eq : s with
    | nil =>
      left
      refine ⟨?_,rfl⟩
      cases c with
      | nil => rfl
      | cons x xs => exact False.elim (by have := (mem x).mpr List.mem_cons_self; simp [eq] at this)
    | cons x xs =>
      right
      intro Z
      rw [disj, ←eq]
      simp only [List.mem_map,mem,lit]
  have start : Two Φ (form s) :=
    ⟨[form s],.cons .nil (.hypothesis ⟨_,h,copy⟩) (by simp),List.mem_cons_self,
     List.forall_mem_singleton.mpr (Nat.le_trans (form_flat s).bound (by decide))⟩
  cases eq : s with
  | nil => rw [eq] at start; exact start
  | cons x xs =>
    rw [eq] at start
    exact (start.expand .zero (form_flat _)).comm .zero (form_flat _)

theorem two_eliminate (n : Nat) (h : ∀ x, Two Φ (acc (blockers n x) bot)) : Two Φ bot := by
  induction n with
  | zero => exact h (fun _ => false)
  | succ n ih =>
    apply ih
    intro x
    have f := flat_acc (blockers n x) bot .zero
    have both (b : Bool) : Two Φ (lit (n,b) ⋎ acc (blockers n x) bot) := by
      let y : Nat → Bool := fun i => if i = n then !b else x i
      have eq : blockers (n+1) y = blockers n x ++ [(n,b)] := by
        have first : blockers n y = blockers n x := by
          apply List.map_congr_left
          intro i m
          simp [y, Nat.ne_of_lt (List.mem_range.mp m)]
        unfold blockers at first ⊢
        rw [List.range_succ,List.map_append,first]
        simp [y]
      have q := h y
      rw [eq] at q
      unfold acc at q
      rw [List.foldl_append] at q
      exact Two.comm q f (.atom _)
    exact Two.contract (Two.cut (D := .var n) (both true) (both false) f f) f

theorem depth_two (basis : List Connective) (n : Nat) (bound : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < n)
    (unsat : ¬ Φ.Satisfiable) :
    ∃ lines, (shoenfield basis).Refutation Φ lines ∧ ∀ Z ∈ lines, Z.alternations ≤ 2 := by
  have base : Two Φ bot := by
    apply two_eliminate n
    intro x
    have bad : ∃ c ∈ Φ, ¬ Clause.Holds c x := by
      apply Classical.byContradiction
      intro h
      exact unsat ⟨x,fun c mc => Classical.byContradiction (fun y => h ⟨c,mc,y⟩)⟩
    obtain ⟨c,mc,fail⟩ := bad
    apply two_leaf mc
    intro l ml
    refine List.mem_map.mpr ⟨l.1,List.mem_range.mpr (bound c mc l ml),?_⟩
    have ne : x l.1 ≠ l.2 := fun eq => fail ⟨l,ml,eq⟩
    rcases l with ⟨i,b⟩
    cases hx : x i <;> cases b <;> simp_all
  obtain ⟨l,de,m,f⟩ := base
  exact ⟨l,⟨Audit171.extend (G := shoenfield basis) (List.subset_append_left _ _) de,m⟩,f⟩

#print axioms em_two
#print axioms Two.turn
#print axioms two_scan
#print axioms two_leaf
#print axioms two_eliminate
#print axioms depth_two
end Bare171
