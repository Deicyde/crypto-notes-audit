import Std
import Shared.ProofSystems.FregeDepth

/-!
A varying rule with very short individual premises.
The finite set of subformulas occurring in the chosen clauses can be given
distinct names. The proof takes the naming map and its left inverse explicitly.
-/
namespace Narrow171
open ProofSystems ProofSystems.Frege

abbrev Fn := Formula Nat

inductive Tree where
  | pos (v : Nat)
  | neg (v : Nat)
  | fork (l r : Tree)

namespace Tree

def term : Tree → Fn
  | pos v => .var v
  | neg v => .not (.var v)
  | fork l r => .or l.term r.term

variable (name : Fn → Nat)

def slot (t : Tree) : Fn := .var (name t.term)

def gates : Tree → List Fn
  | pos _ => []
  | neg v => [.imp ((neg v).slot name) (.not ((pos v).slot name))]
  | fork l r => .imp ((fork l r).slot name) (.or (l.slot name) (r.slot name)) ::
      (l.gates ++ r.gates)

def ask (t : Tree) := t.slot name :: t.gates name

theorem short (t : Tree) : ∀ A ∈ t.ask name, A.size ≤ 5 := by
  have h : ∀ A ∈ t.gates name, A.size ≤ 5 := by
    induction t with
    | pos => simp [gates]
    | neg => simp [gates, slot, Formula.size]
    | fork l r il ir =>
      intro A mem
      rw [gates, List.mem_cons, List.mem_append] at mem
      rcases mem with rfl | hl | hr
      · simp [slot, Formula.size]
      · exact il _ hl
      · exact ir _ hr
  intro A ha
  rcases List.mem_cons.mp ha with rfl | g
  · simp [slot, Formula.size]
  · exact h _ g

theorem force (t : Tree) (z : Nat → Bool)
    (h : ∀ A ∈ t.ask name, A.eval z = true) :
    t.term.eval (fun v => z (name (.var v))) = true := by
  induction t with
  | pos => exact h _ List.mem_cons_self
  | neg v =>
    have r : z (name (neg v).term) = true := h _ List.mem_cons_self
    have g := h _ (List.mem_cons_of_mem _ (show _ ∈ gates name (neg v) from List.mem_cons_self))
    simp only [slot, Formula.eval, r, Bool.not_true, Bool.false_or] at g
    exact g
  | fork l r il ir =>
    have yes : z (name (fork l r).term) = true := h _ List.mem_cons_self
    have g := h _ (List.mem_cons_of_mem _ (show _ ∈ gates name (fork l r) from List.mem_cons_self))
    simp only [slot, Formula.eval, yes, Bool.not_true, Bool.false_or, Bool.or_eq_true] at g
    rw [term, Formula.eval, Bool.or_eq_true]
    rcases g with a | a
    · left
      apply il
      intro A mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact a
      · exact h _ (by simp [ask, gates, mem])
    · right
      apply ir
      intro A mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact a
      · exact h _ (by simp [ask, gates, mem])

def premises (ts : List Tree) := ts.flatMap (ask name)

def impossible (ts : List Tree) : Prop :=
  ∀ x : Nat → Bool, ¬ (∀ t ∈ ts, t.term.eval x = true)

def rule (ts : List Tree) (bad : impossible ts) : Rule where
  premises := premises name ts
  conclusion := .const false
  sound := by
    intro z h
    exact (bad (fun v => z (name (.var v))) fun t mem =>
      force name t z fun A ha => h A (List.mem_flatMap.mpr ⟨t, mem, ha⟩)).elim

theorem narrow {ts : List Tree} (bad : impossible ts) :
    ∀ A ∈ (rule name ts bad).premises, A.size ≤ 5 := by
  intro A ha
  obtain ⟨t, _, mem⟩ := List.mem_flatMap.mp ha
  exact short name t A mem

variable (σ : Nat → Fn) (decode : ∀ A, σ (name A) = A)
include decode

theorem identity (t : Tree) :
    ∀ A ∈ t.gates name, ∃ u : Tree, A.subst σ = .imp u.term u.term := by
  induction t with
  | pos => simp [gates]
  | neg v =>
    intro A ha
    rw [gates, List.mem_singleton] at ha
    subst A
    exact ⟨neg v, by simp only [Formula.subst, slot, decode]; rfl⟩
  | fork l r il ir =>
    intro A mem
    rw [gates, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | hl | hr
    · exact ⟨fork l r, by simp only [Formula.subst, slot, decode]; rfl⟩
    · exact il _ hl
    · exact ir _ hr

theorem transferred {ts : List Tree} (bad : impossible ts) :
    ∀ B ∈ (rule name ts bad).premises.map (Formula.subst σ),
      (∃ t ∈ ts, B = t.term) ∨ (∃ u : Tree, B = .imp u.term u.term) := by
  intro B mem
  obtain ⟨A, ha, rfl⟩ := List.mem_map.mp mem
  obtain ⟨t, ht, mem⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp mem with rfl | g
  · exact .inl ⟨t, ht, decode _⟩
  · exact .inr (identity name σ decode t _ g)

#print axioms short
#print axioms force
#print axioms narrow
#print axioms identity
#print axioms transferred
end Tree
end Narrow171

namespace Narrow171.Tree
open ProofSystems ProofSystems.Frege

def ax : Rule where
  premises := []
  conclusion := .imp (.var 0) (.var 0)
  sound := by
    intro x _
    simp only [Formula.eval]
    cases x 0 <;> rfl

theorem depth (t : Tree) :
    (if (t.term.pushNot true).isOr then (t.term.pushNot true).depth else (t.term.pushNot true).depth + 1) ≤ 1 ∧
    (if (t.term.pushNot false).isAnd then (t.term.pushNot false).depth else (t.term.pushNot false).depth + 1) ≤ 1 := by
  induction t with
  | pos => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | neg => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | fork l r il ir =>
    exact ⟨Nat.max_le.mpr ⟨il.1, ir.1⟩, Nat.max_le.mpr ⟨il.2, ir.2⟩⟩

theorem shallow (t : Tree) :
    t.term.alternations ≤ 1 ∧ (Formula.imp t.term t.term).alternations ≤ 2 := by
  obtain ⟨h, g⟩ := t.depth
  have p : (t.term.pushNot true).depth ≤ 1 := by split at h <;> omega
  have q : (t.term.pushNot false).depth ≤ 1 := by split at g <;> omega
  refine ⟨p, ?_⟩
  change max (if (t.term.pushNot false).isOr then (t.term.pushNot false).depth else (t.term.pushNot false).depth + 1)
      (if (t.term.pushNot true).isOr then (t.term.pushNot true).depth else (t.term.pushNot true).depth + 1) ≤ 2
  exact Nat.max_le.mpr ⟨by split <;> omega, by omega⟩

def leaves : Tree → Nat
  | pos _ | neg _ => 1
  | fork l r => l.leaves + r.leaves

theorem count (name : Fn → Nat) (t : Tree) :
    t.term.size + 1 ≤ 3 * t.leaves ∧ (t.gates name).length + 1 ≤ 2 * t.leaves := by
  induction t with
  | pos | neg => simp [term, gates, leaves, Formula.size]
  | fork l r il ir =>
    simp only [term, gates, leaves, Formula.size, List.length_cons, List.length_append]
    omega

variable (name : Fn → Nat) (σ : Nat → Fn) (decode : ∀ A, σ (name A) = A)
include decode

theorem cost (t : Tree) : ∀ A ∈ t.gates name, (A.subst σ).size ≤ 2 * t.term.size + 1 := by
  induction t with
  | pos => simp [gates]
  | neg v =>
    intro A ha
    rw [gates, List.mem_singleton] at ha
    subst A
    simp [slot, Formula.subst, decode, term, Formula.size]
  | fork l r il ir =>
    intro A mem
    rw [gates, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | hl | hr
    · simp only [slot, Formula.subst, decode, term, Formula.size]
      omega
    · have := il _ hl
      simp only [term, Formula.size]
      omega
    · have := ir _ hr
      simp only [term, Formula.size]
      omega

theorem bounded {ts : List Tree} (bad : impossible ts) (k : Nat)
    (width : ∀ t ∈ ts, t.leaves ≤ k) :
    proofSize ((rule name ts bad).premises.map (Formula.subst σ)) ≤ ts.length * (2*k*(6*k)) := by
  have per (t : Tree) (ht : t ∈ ts) :
      proofSize ((t.ask name).map (Formula.subst σ)) ≤ 2*k*(6*k) := by
    obtain ⟨v, u⟩ := count name t
    have w := width t ht
    have size : ∀ A ∈ t.ask name, (A.subst σ).size ≤ 6*k := by
      intro A ha
      rcases List.mem_cons.mp ha with rfl | g
      · simp only [slot, Formula.subst, decode]
        omega
      · have := cost name σ decode t A g
        omega
    have sum (l : List Fn) (bound : ∀ A ∈ l, (A.subst σ).size ≤ 6*k) :
        proofSize (l.map (Formula.subst σ)) ≤ l.length * (6*k) := by
      induction l with
      | nil => simp [proofSize]
      | cons a l ih =>
        have := ih (fun A h => bound A (List.mem_cons_of_mem _ h))
        have := bound a List.mem_cons_self
        simp only [proofSize, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
        omega
    apply Nat.le_trans (sum (t.ask name) size)
    apply Nat.mul_le_mul_right
    simp only [ask, List.length_cons]
    omega
  change proofSize ((premises name ts).map (Formula.subst σ)) ≤ _
  clear width bad
  induction ts with
  | nil => simp [proofSize, premises]
  | cons t ts ih =>
    have := ih (fun u mem => per u (List.mem_cons_of_mem _ mem))
    have := per t List.mem_cons_self
    simp only [proofSize, premises, List.flatMap_cons, List.map_append, List.sum_append,
      List.length_cons, Nat.succ_mul] at *
    omega

theorem derivation {Φ : CNF Nat} {ts : List Tree} (bad : impossible ts)
    (copies : ∀ t ∈ ts, ∃ C ∈ Φ, t.term.IsClause C)
    (F : System) (ha : ax ∈ F) (hr : rule name ts bad ∈ F)
    (k : Nat) (width : ∀ t ∈ ts, t.leaves ≤ k) :
    ∃ lines, F.Refutation Φ lines ∧ (∀ A ∈ lines, A.alternations ≤ 2) ∧
      proofSize lines ≤ 1 + ts.length * (2*k*(6*k)) := by
  let L := (rule name ts bad).premises.map (Formula.subst σ)
  let rel := F.Infers fun A => ∃ C ∈ Φ, A.IsClause C
  have justified (B : Fn) (mem : B ∈ L) : rel [] B ∧ B.alternations ≤ 2 := by
    rcases transferred name σ decode bad B mem with ⟨t, ht, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨.hypothesis (copies t ht), Nat.le_trans t.shallow.1 (by decide)⟩
    · exact ⟨.rule (fun _ => t.term) ha, t.shallow.2⟩
  have earlier (xs : List Fn) (sub : xs ⊆ L) : Derivation rel xs := by
    induction xs with
    | nil => exact .nil
    | cons A l ih =>
      exact .cons (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
        (justified A (sub List.mem_cons_self)).1 (List.nil_subset _)
  refine ⟨.const false :: L, ⟨.cons (earlier L (List.Subset.refl _)) (.rule σ hr)
    (List.Subset.refl _), List.mem_cons_self⟩, ?_, ?_⟩
  · intro A mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.zero_le _
    · exact (justified A mem).2
  · exact Nat.add_le_add_left (bounded name σ decode bad k width) 1

#print axioms depth
#print axioms shallow
#print axioms count
#print axioms cost
#print axioms bounded
#print axioms derivation
end Narrow171.Tree
