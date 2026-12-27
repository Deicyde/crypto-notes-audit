/- This proof body follows unmodified upstream definitions. See replay.py. -/
namespace Spine
open ProofSystems ProofSystems.Frege Superquadratic
abbrev Form := Formula Nat
variable {F : System} {A B D : Form} {m : Nat} {lines : List Form}

/-- A different evaluator. An occurrence of D always reads false. -/
def read (D : Form) (x : Nat → Bool) : Form → Bool
  | .var v => if .var v = D then false else x v
  | .const c => if .const c = D then false else c
  | .not a => if .not a = D then false else !(read D x a)
  | .and a b => if .and a b = D then false else read D x a && read D x b
  | .or a b => if .or a b = D then false else read D x a || read D x b
  | .imp a b => if .imp a b = D then false else !(read D x a) || read D x b

theorem read_self (x) : read D x D = false := by cases D <;> simp [read]

theorem read_fresh {x y : Nat → Bool} (eq : ∀ v ∈ A.vars, x v = y v) :
    read D x A = read D y A := by
  induction A <;> simp_all [Formula.vars,read]

theorem read_small (x) (h : A.size < D.size) : read D x A = A.eval x := by
  have ne {C : Form} (lt : C.size < D.size) : C ≠ D := by rintro rfl; omega
  induction A with
  | var | const => rw [read, ite_eq_right (ne h)]; rfl
  | not a ih =>
    rw [read, ite_eq_right (ne h), ih (by simp only [Formula.size] at h; omega)]; rfl
  | and a b ia ib | or a b ia ib | imp a b ia ib =>
    rw [read, ite_eq_right (ne h)]
    simp only [Formula.size] at h
    rw [ia (by omega), ib (by omega)]; rfl

/-- The first m levels, counting repeated occurrences. -/
def top : Nat → Form → List Form
  | 0, _ => []
  | k+1, A => A :: match A with
    | .var _ | .const _ => []
    | .not a => top k a
    | .and a b | .or a b | .imp a b => top k a ++ top k b

theorem read_subst (x) (σ : Nat → Form) (size : A.size ≤ m)
    (outside : D ∉ top m (A.subst σ)) :
    read D x (A.subst σ) = A.eval fun v => read D x (σ v) := by
  induction A generalizing m with
  | var => rfl
  | const c =>
    cases m with
    | zero => have := (Formula.const (V := Nat) c).size_pos; omega
    | succ m =>
      simp only [Formula.subst, top, List.mem_cons, List.not_mem_nil, or_false] at outside
      rw [Formula.subst, read, ite_eq_right (Ne.symm outside)]; rfl
  | not a ia =>
    simp only [Formula.size] at size
    cases m with
    | zero => omega
    | succ m =>
      simp only [Formula.subst, top, List.mem_cons, not_or] at outside
      rw [Formula.subst, read, ite_eq_right (Ne.symm outside.1), ia (by omega) outside.2]; rfl
  | and a b ia ib | or a b ia ib | imp a b ia ib =>
    simp only [Formula.size] at size
    cases m with
    | zero => omega
    | succ m =>
      simp only [Formula.subst, top, List.mem_cons, List.mem_append, not_or] at outside
      rw [Formula.subst, read, ite_eq_right (Ne.symm outside.1), ia (by omega) outside.2.1, ib (by omega) outside.2.2]
      rfl

/-- Bound the size of each schematic premise and conclusion, and include
the nine-symbol extension template. Independent of the proof. -/
def Fits (F : System) (m : Nat) : Prop :=
  9 ≤ m ∧ ∀ r ∈ F, ∀ P ∈ r.conclusion :: r.premises, P.size ≤ m

theorem read_name (x) (h : 9 ≤ m) (v : Nat) (large : 1 < D.size)
    (outside : D ∉ top m (iff (.var v) B)) (value : x v = read D x B) :
    read D x (iff (.var v) B) = true := by
  let σ : Nat → Form := fun i => if i = 0 then .var v else B
  have nv : Formula.var v ≠ D := by intro e; rw [← e] at large; exact Nat.lt_irrefl _ large
  have eq := read_subst (A := iff (.var 0) (.var 1)) x σ h outside
  change read D x (iff (.var v) B) = _ at eq
  rw [eq]
  change ((!read D x (.var v) || read D x B) && (!read D x B || read D x (.var v))) = true
  rw [read, ite_eq_right nv, value]
  cases read D x B <;> rfl

theorem read_model (fit : Fits F m) (large : 1 < D.size) (deriv : ExtendedDerivation F A lines)
    (outside : ∀ L ∈ lines, D ∉ top m L) (x : Nat → Bool) :
    ∃ y, read D y A = read D x A ∧ ∀ L ∈ lines, read D y L = true := by
  induction deriv with
  | nil => exact ⟨x,rfl,by simp⟩
  | @infer earlier premises line _ infers subset ih =>
    obtain ⟨y,same,ok⟩ := ih (fun L mem => outside L (.tail _ mem))
    refine ⟨y,same,List.forall_mem_cons.mpr ⟨?_,ok⟩⟩
    cases infers with
    | hypothesis none => exact none.elim
    | @rule r σ hr =>
      rw [read_subst y σ (fit.2 r hr _ (.head _)) (outside _ (.head _))]
      apply r.sound
      intro C hc
      have mem := subset (List.mem_map_of_mem (f := Formula.subst σ) hc)
      rw [← read_subst y σ (fit.2 r hr _ (.tail _ hc)) (outside _ (.tail _ mem))]
      exact ok _ mem
  | @name earlier v B _ fresh ih =>
    obtain ⟨y,same,ok⟩ := ih (fun L mem => outside L (.tail _ mem))
    let z := fun i => if i = v then read D y B else y i
    have keep (C) (mem : C ∈ A :: B :: earlier) : read D z C = read D y C := by
      apply read_fresh
      intro i hi
      exact ite_eq_right fun (e : i = v) => fresh C mem (e ▸ hi)
    refine ⟨z,(keep A (by simp)).trans same, List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · refine read_name z fit.1 v large (outside _ (.head _)) ?_
      rw [keep B (by simp)]; simp [z]
    · exact fun C hc => (keep _ (by simp [hc])).trans (ok _ hc)

theorem exposed (fit : Fits F m) (large : 1 < D.size) (proof : ExtendedProof F A lines)
    (x) (fails : read D x A = false) : D ∈ lines.flatMap (top m) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨y,same,ok⟩ := read_model fit large proof.1
    (fun L mem occurrence => h (List.mem_flatMap.mpr ⟨L,mem,occurrence⟩)) x
  exact Bool.false_ne_true (fails.symm.trans (same.symm.trans (ok A proof.2)))

#print axioms exposed

theorem mass_append (l r : List Form) :
    proofSize (l ++ r) = proofSize l + proofSize r := by simp [proofSize]

theorem mass_cons (l : List Form) (A) : proofSize (A :: l) = A.size + proofSize l := by
  simp [proofSize]

theorem mass_top (A : Form) : proofSize (top m A) ≤ m * A.size := by
  induction m generalizing A with
  | zero => simp [top,proofSize]
  | succ m ih =>
    cases A with
    | var | const => simp [top,proofSize,Formula.size]
    | not a =>
      have := ih a
      rw [top]
      simp only [mass_cons, Formula.size,Nat.succ_mul,Nat.mul_add,Nat.mul_one]
      omega
    | and a b | or a b | imp a b =>
      have := ih a
      have := ih b
      rw [top]
      simp only [mass_cons,mass_append,Formula.size,Nat.succ_mul,Nat.mul_add,Nat.mul_one]
      omega

theorem mass_all (lines : List Form) : proofSize (lines.flatMap (top m)) ≤ m * proofSize lines := by
  induction lines with
  | nil => simp [proofSize]
  | cons a l ih =>
    rw [List.flatMap_cons,mass_append,mass_cons,Nat.mul_add]
    exact Nat.add_le_add (mass_top _) ih

theorem mass_mono {l r : List Form} (nd : l.Nodup) (sub : l ⊆ r) : proofSize l ≤ proofSize r := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (sub (.head _))
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    have rest : l ⊆ s ++ t := by
      intro b hb
      have mem := sub (.tail a hb)
      have ne : b ≠ a := fun e => notin (e ▸ hb)
      simpa [ne] using mem
    have := ih nd rest
    rw [mass_append] at this
    rw [mass_cons,mass_append,mass_cons]
    omega

/-- A right-associated prefix, followed by any nonempty formula. -/
def chain (z : Form) : List Form → Form
  | [] => z
  | a :: l => .or a (chain z l)

def spine (z : Form) : List Form → List Form
  | [] => []
  | a :: l => chain z (a :: l) :: spine z l

theorem chain_size (z : Form) (l : List Form) : z.size ≤ (chain z l).size := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => rw [chain,Formula.size]; omega

theorem spine_sizes {l : List Form} (h : D ∈ spine B l) :
    B.size < D.size ∧ D.size ≤ (chain B l).size := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have := chain_size B l
    rw [spine] at h
    rcases List.mem_cons.mp h with rfl | mem
    · rw [chain,Formula.size]; omega
    · obtain ⟨_,_⟩ := ih mem
      rw [chain,Formula.size]; omega

theorem spine_distinct (z : Form) (l : List Form) : (spine z l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [spine,List.nodup_cons]
    refine ⟨fun h => ?_,ih⟩
    have := (spine_sizes h).2
    rw [chain,Formula.size] at this
    omega

theorem spine_mass (z : Form) (l : List Form) :
    l.length * z.size ≤ proofSize (spine z l) := by
  induction l with
  | nil => simp [spine,proofSize]
  | cons a l ih =>
    have := chain_size z (a :: l)
    rw [spine,mass_cons,List.length_cons,Nat.succ_mul]
    omega

theorem spine_fails {l : List Form} (x : Nat → Bool)
    (bad : ∀ C ∈ l, C.size ≤ B.size ∧ C.eval x = false) (mem : D ∈ spine B l) :
    read D x (chain B l) = false := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [spine] at mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact read_self _
    · have small := Nat.lt_of_le_of_lt (bad a (.head _)).1 (spine_sizes h).1
      have below := ih (fun C hc => bad C (.tail _ hc)) h
      rw [chain,read,read_small x small,(bad a (.head _)).2,below]
      simp

/-- Even with the extension rule, a long false prefix with a long
remaining tail has a quadratic symbol cost. -/
theorem cost (fit : Fits F m) (l : List Form) (x : Nat → Bool)
    (bad : ∀ C ∈ l, C.size ≤ B.size ∧ C.eval x = false)
    (proof : ExtendedProof F (chain B l) lines) :
    l.length * B.size ≤ m * proofSize lines := by
  have sub : spine B l ⊆ lines.flatMap (top m) := by
    intro D h
    exact exposed fit (Nat.lt_of_le_of_lt B.size_pos (spine_sizes h).1)
      proof x (spine_fails x bad h)
  exact Nat.le_trans (spine_mass B l) (Nat.le_trans (mass_mono (spine_distinct B l) sub) (mass_all _))

#print axioms read_subst
#print axioms read_model
#print axioms mass_all
#print axioms spine_distinct
#print axioms spine_fails
#print axioms cost
end Spine

namespace Spine
open ProofSystems ProofSystems.Frege Superquadratic
variable {F : System} {A B D : Form} {m k : Nat} {lines : List Form}

def Short (a : Form) : Prop := a.disjuncts = [a] ∧ a.size ≤ 8 ∧
    (a.eval (fun _ => false) = false ∨ a.eval (fun _ => true) = false)

theorem term_data (a : Form) (h : ∀ b ∈ conjuncts a, ∃ l, b = .literal l) :
    a.disjuncts = [a] ∧ a.size + 1 ≤ 3 * (conjuncts a).length ∧
    (a.eval (fun _ => false) = false ∨ a.eval (fun _ => true) = false) := by
  have single (b : Form) (eq : conjuncts b = [b]) (hb : ∀ c ∈ conjuncts b, ∃ l, c = .literal l) :
      b.disjuncts = [b] ∧ b.size + 1 ≤ 3 * (conjuncts b).length ∧
      (b.eval (fun _ => false) = false ∨ b.eval (fun _ => true) = false) := by
    rw [eq] at hb ⊢
    obtain ⟨⟨v,sign⟩,e⟩ := hb b (.head _)
    rw [e]
    cases sign <;> simp [Formula.literal,Formula.disjuncts,Formula.size,Formula.eval]
  induction a with
  | and a b ia ib =>
    simp only [conjuncts,List.forall_mem_append] at h
    obtain ⟨_,ha,fa⟩ := ia h.1
    obtain ⟨_,hb,_⟩ := ib h.2
    refine ⟨rfl,?_,?_⟩
    · simp only [Formula.size,conjuncts,List.length_append]; omega
    · rcases fa with eq|eq
      · left; simp [Formula.eval,eq]
      · right; simp [Formula.eval,eq]
  | _ => exact single _ rfl h

theorem short_of_dnf (h : Is3DNF A) (a) (mem : a ∈ A.disjuncts) : Short a := by
  obtain ⟨le,ok⟩ := h _ (List.mem_map_of_mem (f := conjuncts) mem)
  obtain ⟨same,size,miss⟩ := term_data a ok
  exact ⟨same,by omega,miss⟩

theorem dnf_size (h : ∀ a ∈ A.disjuncts, Short a) :
    A.size + 1 ≤ 9 * A.disjuncts.length := by
  have single (a : Form) (eq : a.disjuncts = [a]) (h : ∀ b ∈ a.disjuncts, Short b) :
      a.size + 1 ≤ 9 * a.disjuncts.length := by
    rw [eq] at h ⊢
    have := (h _ (.head _)).2.1
    simp only [List.length_singleton]; omega
  induction A with
  | or a b ia ib =>
    simp only [Formula.disjuncts,List.forall_mem_append] at h
    have := ia h.1
    have := ib h.2
    simp only [Formula.size,Formula.disjuncts,List.length_append]; omega
  | _ => exact single _ rfl h

theorem false_first (l : List Form) (ok : ∀ a ∈ l, Short a) (many : 2*k ≤ l.length) :
    ∃ (x : Nat → Bool) (p q : List Form), (p ++ q).Perm l ∧ k ≤ p.length ∧
      ∀ a ∈ p, a.eval x = false := by
  let f (a : Form) := a.eval fun _ => false
  have perm := List.filter_append_perm f l
  have len := perm.length_eq
  rw [List.length_append] at len
  by_cases yes : k ≤ (l.filter f).length
  · refine ⟨fun _ => true,_,_,perm,yes,fun a mem => ?_⟩
    obtain ⟨mem,eq⟩ := List.mem_filter.mp mem
    exact (ok _ mem).2.2.resolve_left (by unfold f at eq; simp [eq])
  · refine ⟨fun _ => false,_,_,List.Perm.trans List.perm_append_comm perm,by omega,fun a mem => ?_⟩
    have eq := (List.mem_filter.mp mem).2
    change (!f a) = true at eq
    change f a = false
    cases e : f a <;> simp_all only [Bool.not_true, Bool.false_eq_true, Bool.not_false]

theorem disjuncts_chain (l : List Form) (ok : ∀ a ∈ l, Short a) :
    (chain B l).disjuncts = l ++ B.disjuncts := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [chain,Formula.disjuncts,(ok a (.head _)).1,ih (fun x hx => ok x (.tail _ hx))]
    rfl

theorem chain_length (B : Form) (l : List Form) : l.length + 1 ≤ (chain B l).size := by
  induction l with
  | nil => exact B.size_pos
  | cons a l ih => rw [chain,Formula.size,List.length_cons]; omega

/-- The very same terms can be put in one order, chosen before F,
with a quadratic symbol bound even for extended proofs. -/
theorem rearrange (dnf : Is3DNF A) (eight : 8 ≤ k) (many : 2*k ≤ A.disjuncts.length) :
    ∃ B, (terms B).Perm (terms A) ∧ ∀ (F : System) (m : Nat), Fits F m →
      ∀ lines, ExtendedProof F B lines → k*k ≤ m * proofSize lines := by
  have short := short_of_dnf dnf
  obtain ⟨x,p,q,perm,hp,bad⟩ := false_first A.disjuncts short many
  let u := p.take k
  have len : u.length = k := List.length_take_of_le hp
  have rearranged : (u ++ (p.drop k ++ q)).Perm A.disjuncts := by
    unfold u
    rw [← List.append_assoc,List.take_append_drop]
    exact perm
  generalize h : p.drop k ++ q = t at rearranged
  have total := rearranged.length_eq
  rw [List.length_append,len] at total
  cases t with
  | nil => simp at total; omega
  | cons b t =>
    have sb : Short b := short _ (rearranged.subset (by simp))
    have st (a) (ha : a ∈ t) : Short a := short _ (rearranged.subset (by simp [ha]))
    have su (a) (ha : a ∈ u) : Short a := short _ (rearranged.subset (by simp [ha]))
    have lb : k ≤ (chain b t).size := by
      have := chain_length b t
      rw [List.length_cons] at total
      omega
    refine ⟨chain (chain b t) u,?_,fun F m fit lines proof => ?_⟩
    · apply List.Perm.map
      rw [disjuncts_chain u su,disjuncts_chain t st,sb.1]
      exact List.Perm.trans (List.Perm.append_left _ List.perm_append_comm) rearranged
    · have ok (a) (mem : a ∈ u) : a.size ≤ (chain b t).size ∧ a.eval x = false :=
        ⟨Nat.le_trans (su _ mem).2.1 (Nat.le_trans eight lb),bad _ (List.mem_of_mem_take mem)⟩
      have bound := cost fit u x ok proof
      rw [len] at bound
      exact Nat.le_trans (Nat.mul_le_mul_left _ lb) bound

theorem has_budget (F : System) : ∃ m, Fits F m := by
  induction F with
  | nil => exact ⟨9, Nat.le_refl _, by simp⟩
  | cons r F ih =>
    obtain ⟨m,large,smaller⟩ := ih
    refine ⟨m + proofSize (r.conclusion :: r.premises),by omega,fun t ht P hp => ?_⟩
    rcases List.mem_cons.mp ht with rfl|mem
    · have h := mass_mono (l := [P]) (r := t.conclusion :: t.premises) (by simp)
        (fun a ha => (List.mem_singleton.mp ha).symm ▸ hp)
      simp only [mass_cons] at h ⊢
      omega
    · have := smaller t mem P hp
      omega

/-- In particular, one permutation and parenthesization forces
quadratically many symbols in every fixed extended system. -/
theorem quadratic (dnf : Is3DNF A) (large : 144 ≤ A.size) :
    ∃ B, (terms B).Perm (terms A) ∧ ∀ (F : System) (m : Nat), Fits F m →
      ∀ lines, ExtendedProof F B lines →
        A.size * A.size ≤ 361 * (m * proofSize lines) := by
  let k := A.disjuncts.length / 2
  have t := dnf_size (short_of_dnf dnf)
  have eight : 8 ≤ k := by unfold k; omega
  have lim : A.size ≤ 19*k := by unfold k; omega
  obtain ⟨B,perm,lower⟩ := rearrange dnf eight (by unfold k; omega)
  refine ⟨B,perm,fun F m fit lines proof => ?_⟩
  have le := Nat.mul_le_mul lim lim
  rw [Nat.mul_mul_mul_comm 19 k 19 k] at le
  exact Nat.le_trans le (Nat.mul_le_mul_left 361 (lower F m fit lines proof))

#print axioms quadratic
#print axioms has_budget
#print axioms short_of_dnf
#print axioms dnf_size
#print axioms false_first
#print axioms rearrange
end Spine
