import AdaptiveRows

/-!
# Two bounds using a swap of one row

An outer address exposed earlier is hit with probability at most 1/4.
The separate hypothesis on the current trace gives probability at most
1/2 for the current query list. The spare row is independent of the
unchanged state in the count. No independence of successive tests is used.
-/

namespace Maximum
open FiniteUnion Amplify Classical

variable {α β : Type} {R t : Nat}

theorem capacity (L : List α) (choices : α → List β) (m k : Nat)
    (limited : ∀ a, m*(choices a).length ≤ k) : m*(pairs L choices).length ≤ L.length*k := by
  induction L with
  | nil => simp [pairs]
  | cons a L ih =>
    unfold pairs at *
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      Nat.mul_add m, Nat.succ_mul L.length, Nat.add_comm]
    exact Nat.add_le_add ih (limited a)

namespace Experiment
variable (E : Experiment α R t) (fallback : Fin R)

def pool (L : List α) (i : Nat) := L.filter fun a => (E.run fallback a i).passed

def eligible (K : List (Bits t)) (i : Nat) (event : α → Bool) (a : α) :=
  K.filter fun x => event (E.update fallback i a x)

theorem swap_in (L : List α) (K : List (Bits t)) (hL : ∀ a, a ∈ L) (hK : ∀ x, x ∈ K)
    (i : Nat) (room : (i+1)*(t+1) ≤ R) (event : α → Bool) :
    (pairs ((E.pool fallback L i).filter event) (fun _ => K)).map (E.swap fallback i) ⊆
      pairs (E.pool fallback L i) (E.eligible fallback K i event) := by
  intro p hp
  obtain ⟨⟨a,x⟩,h,rfl⟩ := List.mem_map.mp hp
  obtain ⟨prev,now⟩ := List.mem_filter.mp ((pairs_mem _ _ _).mp h).1
  have ok : (E.run fallback a i).passed = true := (List.mem_filter.mp prev).2
  apply (pairs_mem _ _ _).mpr
  constructor
  · exact List.mem_filter.mpr ⟨hL _, (congrArg History.passed (E.prior fallback i room a x)).trans ok⟩
  · apply List.mem_filter.mpr
    refine ⟨hK _,?_⟩
    have recover := congrArg Prod.fst (E.involution fallback i room (a,x))
    exact (congrArg event recover).trans now

theorem rare (L : List α) (K : List (Bits t)) (ndL : L.Nodup) (ndK : K.Nodup)
    (hL : ∀ a, a ∈ L) (hK : ∀ x, x ∈ K)
    (i : Nat) (room : (i+1)*(t+1) ≤ R) (m : Nat) (event : α → Bool)
    (rate : ∀ a, m*(E.eligible fallback K i event a).length ≤ K.length) :
    m*((E.pool fallback L i).filter event).length ≤ (E.pool fallback L i).length := by
  have nd : (E.pool fallback L i).Nodup := List.Pairwise.filter _ ndL
  have source := pairs_nodup (List.Pairwise.filter event nd) ndK
  have unique := List.Pairwise.map (S := Ne) (E.swap fallback i)
    (fun _ _ neq eq => neq (E.swap_injective fallback i room eq)) source
  have fit := List.Nodup.length_le_of_subset unique (E.swap_in fallback L K hL hK i room event)
  rw [List.length_map, pairs_length] at fit
  apply Nat.le_of_mul_le_mul_right _ (List.length_pos_of_mem (hK (fun _ => false)))
  rw [Nat.mul_assoc m]
  exact Nat.le_trans (Nat.mul_le_mul_left _ fit) (Maximum.capacity _ _ _ _ rate)

noncomputable def previous (i : Nat) (a : α) : Bool :=
  decide (E.target fallback i a ∈ (E.run fallback a i).exposed)

noncomputable def current (i : Nat) (a : α) : Bool :=
  decide (E.target fallback i a ∈ E.outer (E.select fallback i a) a)

theorem previous_rare (L : List α) (K : List (Bits t)) (ndL : L.Nodup) (ndK : K.Nodup)
    (hL : ∀ a, a ∈ L) (hK : ∀ x, x ∈ K)
    (i : Nat) (room : (i+1)*(t+1) ≤ R) (few : 4*(i*(t+1)) ≤ K.length) :
    4*((E.pool fallback L i).filter (E.previous fallback i)).length ≤
      (E.pool fallback L i).length := by
  apply E.rare fallback L K ndL ndK hL hK i room
  intro a
  have nodup : (E.eligible fallback K i (E.previous fallback i) a).Nodup :=
    List.Pairwise.filter _ ndK
  have sub : E.eligible fallback K i (E.previous fallback i) a ⊆ (E.run fallback a i).exposed := by
    intro x hx
    have seen : E.target fallback i (E.update fallback i a x) ∈
        (E.run fallback (E.update fallback i a x) i).exposed :=
      of_decide_eq_true (List.mem_filter.mp hx).2
    rwa [E.set_target fallback i room, E.prior fallback i room] at seen
  have le := Nat.le_trans (nodup.length_le_of_subset sub) (E.space fallback i a).2
  exact Nat.le_trans (Nat.mul_le_mul_left _ le) few

theorem current_rare (L : List α) (K : List (Bits t)) (ndL : L.Nodup) (ndK : K.Nodup)
    (hL : ∀ a, a ∈ L) (hK : ∀ x, x ∈ K)
    (i : Nat) (room : (i+1)*(t+1) ≤ R)
    (rate : ∀ a r, 2*(K.filter (fun y => decide (y ∈ E.outer r (E.set a r y)))).length ≤ K.length) :
    2*((E.pool fallback L i).filter (E.current fallback i)).length ≤
      (E.pool fallback L i).length := by
  apply E.rare fallback L K ndL ndK hL hK i room
  intro a
  have same : E.eligible fallback K i (E.current fallback i) a =
      K.filter (fun y => decide (y ∈ E.outer (E.select fallback i a)
        (E.set a (E.select fallback i a) y))) := by
    apply List.filter_congr
    intro y _
    unfold current
    rw [E.set_target fallback i room, E.same_pick fallback i room]
    rfl
  rw [same]
  exact rate _ _

#print axioms previous_rare
#print axioms current_rare
end Experiment
end Maximum

/-!
# Wins at an unseen target inject into losses

When a target occurs neither in earlier exposures nor in the current
query list, toggle exactly that outer bit. The earlier tests still pass.
The current row, choice and reply transcript are unchanged, while the
required answer changes.
-/

namespace Maximum
open FiniteUnion Classical

variable {α : Type} {R t : Nat}

theorem tally (L : List α) (win earlier current : α → Bool) :
    (L.filter win).length + (L.filter (fun a => !win a)).length = L.length ∧
    (L.filter win).length ≤
      (L.filter fun a => win a && !(earlier a || current a)).length +
      (L.filter earlier).length + (L.filter current).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases h : win a <;> cases p : earlier a <;> cases q : current a <;>
      simp [h,p,q] at ih ⊢ <;> omega

namespace Experiment
variable (E : Experiment α R t) (fallback : Fin R)

def toggle (i : Nat) (a : α) := E.flip a (E.target fallback i a)

noncomputable def unseenWin (i : Nat) (a : α) : Bool :=
  E.stage fallback i a && !(E.previous fallback i a || E.current fallback i a)

theorem toggle_effect (i : Nat) (a : α) (yes : E.unseenWin fallback i a = true) :
    E.run fallback (E.toggle fallback i a) i = E.run fallback a i ∧
    E.stage fallback i (E.toggle fallback i a) = false ∧
    E.toggle fallback i (E.toggle fallback i a) = a := by
  obtain ⟨won,absent⟩ := Bool.and_eq_true_iff.mp yes
  have both : E.previous fallback i a = false ∧ E.current fallback i a = false :=
    Bool.or_eq_false_iff.mp (by simpa using absent)
  have old := E.flip_unchanged fallback a i (E.target fallback i a)
    (of_decide_eq_false both.1)
  have choose : E.select fallback i (E.toggle fallback i a) = E.select fallback i a := by
    unfold select toggle
    rw [old]
  obtain ⟨_,_,same,loss⟩ := E.stable_flip a (E.select fallback i a) (E.target fallback i a)
    (of_decide_eq_false both.2)
  have target_eq : E.target fallback i (E.toggle fallback i a) = E.target fallback i a := by
    rw [target, choose]
    exact same
  refine ⟨old,?_,?_⟩
  · rw [stage,choose]
    rw [ite_eq_left (show E.row a (E.select fallback i a) = E.target fallback i a by rfl)] at loss
    exact loss.trans (by rw [← stage, won]; rfl)
  · rw [toggle,target_eq]
    exact E.twice _ _

theorem few_unseen (L : List α) (ndL : L.Nodup) (hL : ∀ a, a ∈ L) (i : Nat) :
    ((E.pool fallback L i).filter (E.unseenWin fallback i)).length ≤
      ((E.pool fallback L i).filter (fun a => !E.stage fallback i a)).length := by
  let X := (E.pool fallback L i).filter (E.unseenWin fallback i)
  have nd : X.Nodup := List.Pairwise.filter _ (List.Pairwise.filter _ ndL)
  have unique : (X.map (E.toggle fallback i)).Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ nd)
    intro a b ha hb ne e
    have aa := (E.toggle_effect fallback i a (List.mem_filter.mp ha).2).2.2
    have bb := (E.toggle_effect fallback i b (List.mem_filter.mp hb).2).2.2
    exact ne (aa.symm.trans ((congrArg (E.toggle fallback i) e).trans bb))
  have sub : X.map (E.toggle fallback i) ⊆
      (E.pool fallback L i).filter (fun a => !E.stage fallback i a) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨member,win⟩ := List.mem_filter.mp ha
    obtain ⟨past,loss,_⟩ := E.toggle_effect fallback i a win
    have prev := (List.mem_filter.mp member).2
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨hL _,(congrArg History.passed past).trans prev⟩,by simp [loss]⟩
  have le := unique.length_le_of_subset sub
  rw [List.length_map] at le
  exact le

theorem next_pool (L : List α) (i : Nat) :
    E.pool fallback L (i+1) = (E.pool fallback L i).filter (E.stage fallback i) := by
  unfold pool
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  exact Bool.and_comm _ _

theorem one_step (L : List α) (K : List (Bits t)) (ndL : L.Nodup) (ndK : K.Nodup)
    (hL : ∀ a, a ∈ L) (hK : ∀ x, x ∈ K)
    (rate : ∀ a r, 2*(K.filter (fun y => decide (y ∈ E.outer r (E.set a r y)))).length ≤ K.length)
    (i : Nat) (room : (i+1)*(t+1) ≤ R) (space : 4*(i*(t+1)) ≤ K.length) :
    8*(E.pool fallback L (i+1)).length ≤ 7*(E.pool fallback L i).length := by
  have a := E.previous_rare fallback L K ndL ndK hL hK i room space
  have b := E.current_rare fallback L K ndL ndK hL hK i room rate
  have c := E.few_unseen fallback L ndL hL i
  unfold unseenWin at c
  obtain ⟨part,count⟩ := tally (E.pool fallback L i) (E.stage fallback i)
    (E.previous fallback i) (E.current fallback i)
  rw [E.next_pool fallback L i]
  omega

end Experiment
end Maximum
#print axioms Maximum.Experiment.toggle_effect
#print axioms Maximum.Experiment.one_step

/-!
# Repetition with both fresh-row and fresh-outer-address exposure

The only per-row input is the bound on how often a circuit probes the
outer address corresponding to the varied row. Each selected test costs
at most t+1 touched rows and at most t+1 exposed outer addresses.
-/

namespace Maximum.Experiment
open FiniteUnion Classical

variable {α : Type} {R t : Nat} (E : Maximum.Experiment α R t)

theorem many (fallback : Fin R) (L : List α) (K : List (Bits t))
    (ndL : L.Nodup) (ndK : K.Nodup) (hL : ∀ a, a ∈ L) (hK : ∀ x, x ∈ K)
    (rate : ∀ a r, 2*(K.filter (fun y => decide (y ∈ E.outer r (E.set a r y)))).length ≤ K.length)
    (k : Nat) (room : k*(t+1) ≤ R) (freshF : 4*(k*(t+1)) ≤ K.length) :
    8^k * (E.pool fallback L k).length ≤ 7^k * L.length := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    exact List.length_filter_le _ _
  | succ i ih =>
    have le := Nat.mul_le_mul_right (t+1) (Nat.le_succ i)
    have prev := Nat.le_trans (Nat.mul_le_mul_left 4 le) freshF
    have step := E.one_step fallback L K ndL ndK hL hK rate i room prev
    have prior := ih (Nat.le_trans le room) prev
    calc
      _ = 8^i * (8*(E.pool fallback L (i+1)).length) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ 8^i * (7*(E.pool fallback L i).length) := Nat.mul_le_mul_left _ step
      _ = 7 * (8^i*(E.pool fallback L i).length) := by ac_rfl
      _ ≤ 7 * (7^i*L.length) := Nat.mul_le_mul_left _ prior
      _ = 7^(i+1)*L.length := by rw [Nat.pow_succ]; ac_rfl

theorem amplify (L : List α) (K : List (Bits t))
    (ndL : L.Nodup) (ndK : K.Nodup) (hL : ∀ a, a ∈ L) (hK : ∀ x, x ∈ K)
    (rate : ∀ a r, 2*(K.filter (fun y => decide (y ∈ E.outer r (E.set a r y)))).length ≤ K.length)
    (k : Nat) (room : k*(t+1) ≤ R) (freshF : 4*(k*(t+1)) ≤ K.length) :
    8^k * (L.filter (fun a => (List.finRange R).all (fun r => E.win r a))).length ≤
      7^k * L.length := by
  by_cases pos : 0 < R
  · let fallback : Fin R := ⟨0,pos⟩
    apply Nat.le_trans _ (E.many fallback L K ndL ndK hL hK rate k room freshF)
    apply Nat.mul_le_mul_left
    apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ ndL)
    intro a ha
    obtain ⟨mem,all⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨mem,
      E.passed fallback a k (fun r => List.all_eq_true.mp all r (List.mem_finRange _))⟩
  · have le := Nat.le_trans (Nat.le_mul_of_pos_right k (Nat.succ_pos t)) room
    have zero : k = 0 := by omega
    simp only [zero,Nat.pow_zero,Nat.one_mul]
    exact List.length_filter_le _ _

theorem rescale {w l u : Nat} (h : 8^(6*u)*w ≤ 7^(6*u)*l) : 2^u*w ≤ l := by
  have scale : 7^(6*u)*2^u ≤ 8^(6*u) := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 7) (n := 6*u) (by decide))
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right w scale) h

end Maximum.Experiment
#print axioms Maximum.Experiment.amplify
#print axioms Maximum.Experiment.rescale

/-! The concrete number of fresh trials fits both address spaces
at every input length n ≥ 128. -/
namespace PaperCircuit.Maximum

theorem ratio14 (n : Nat) (hn : 128 ≤ n) : (n+1)^14 ≤ 2*n^14 := by
  have h := Nat.pow_le_pow_left (by omega : 128*(n+1) ≤ 129*n) 14
  rw [Nat.mul_pow, Nat.mul_pow] at h
  apply Nat.le_of_mul_le_mul_left (c := 128^14) _ (by decide)
  apply Nat.le_trans h
  rw [← Nat.mul_assoc _ 2]
  exact Nat.mul_le_mul_right _ (by decide)

theorem room14 (n : Nat) (hn : 128 ≤ n) : 150*n^14 ≤ 2^n := by
  induction hn with
  | refl => decide
  | @step n lo ih =>
    have growth := ratio14 n lo
    change 150*(n+1)^14 ≤ 2^(n+1)
    rw [Nat.pow_succ 2 n]
    omega

theorem square_room (n : Nat) (hn : 128 ≤ n) :
    n+n ≤ n^2-1 ∧ n^2 < 2^n := by
  have lo : 3*n ≤ n^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have small : n^2 ≤ n^14 := Nat.pow_le_pow_right (by omega) (by decide)
  have huge := room14 n hn
  omega

theorem parameters (n : Nat) (hn : 128 ≤ n) :
    let s := n^2
    let t := s-1
    let T := s*(s+1)-1
    let k := 6*(3*T^3+n)
    8 ≤ T ∧ n+2 ≤ T ∧ T < (s+1)*(t+1) ∧ k*(t+1) ≤ 2^n ∧ 4*(k*(t+1)) ≤ 2^t := by
  let s := n^2
  let t := s-1
  let T := s*(s+1)-1
  let k := 6*(3*T^3+n)
  have plenty : n+n ≤ s-1 := (square_room n hn).1
  have size : t+1 = s := Nat.sub_add_cancel (by omega)
  have sufficient : s-1 ≤ T := Nat.sub_le_sub_right (Nat.le_mul_of_pos_right s (Nat.succ_pos s)) 1
  have strict : T < (s+1)*(t+1) := by
    rw [size, Nat.mul_comm]
    have pos := Nat.le_mul_of_pos_right s (Nat.succ_pos s)
    unfold T
    omega
  have coarse : T ≤ 2*n^4 := by
    apply Nat.le_trans (Nat.sub_le _ _)
    apply Nat.le_trans (Nat.mul_le_mul_left s (by omega : s+1 ≤ 2*s))
    rw [← Nat.mul_assoc, Nat.mul_comm s 2, Nat.mul_assoc]
    unfold s
    rw [← Nat.pow_add]
    exact Nat.le_refl _
  have code := Nat.pow_le_pow_left coarse 3
  rw [Nat.mul_pow, ← Nat.pow_mul] at code
  change T^3 ≤ 8*n^12 at code
  have small : n ≤ n^12 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 12)
  have trials : k ≤ 150*n^12 := by unfold k; omega
  have enough : k*(t+1) ≤ 2^n := by
    rw [size]
    apply Nat.le_trans (Nat.mul_le_mul_right s trials)
    unfold s
    rw [Nat.mul_assoc, ← Nat.pow_add]
    exact room14 n hn
  have outer : 4*2^n ≤ 2^t := by
    change 2^2*2^n ≤ 2^t
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right Nat.two_pos (by unfold t; omega)
  exact ⟨by change 8 ≤ T; omega, by change n+2 ≤ T; omega,strict,enough,
    Nat.le_trans (Nat.mul_le_mul_left 4 enough) outer⟩

#print axioms square_room
#print axioms parameters
end PaperCircuit.Maximum

/-! Two disjoint families of oracle questions. Each target input first
selects an inner row. Its replies give the address of the outer question. -/
namespace PaperCircuit.Maximum
open FiniteUnion ProbeBound

structure Batch (n R t s T : Nat) where
  rows : Fin R → Wires n
  inner : Site R t → List Bool
  outer : Bits t → List Bool
  inner_width : ∀ z, (inner z).length = s
  outer_width : ∀ a, (outer a).length = s
  inner_inj : Function.Injective inner
  outer_inj : Function.Injective outer
  disjoint : ∀ z a, inner z ≠ outer a

abbrev Batches :=
  ∀ n, 128 ≤ n → Batch n (2^n) (n^2-1) (n^2) (n^2*(n^2+1)-1)

variable {n R t s T : Nat}

def target (B : Batch n R t s T) (A : Oracle) (r : Fin R) : Bool :=
  A (B.outer (fun j => A (B.inner (r,j))))

end PaperCircuit.Maximum
