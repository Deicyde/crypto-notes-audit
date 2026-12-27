namespace Local
open ProofSystems ProofSystems.CuttingPlanes
variable {V : Type} [DecidableEq V] [ClauseMap V]

abbrev Line := Inequality
abbrev Path (V : Type) := List (V × Bool)

/-- Add the nonnegative literal that vanishes when v has value b. -/
def slack (v : V) (b : Bool) : Line V :=
  if b then ⟨fun u => if u = v then -1 else 0, -1⟩
  else ⟨fun u => if u = v then 1 else 0, 0⟩

def plus (x y : Line V) : Line V :=
  ⟨fun i => x.coeff i + y.coeff i, x.bound + y.bound⟩

def against : Path V → Line V
  | [] => contradiction
  | (v,b) :: t => plus (slack v b) (against t)

def Clean (p : Path V) := (p.map Prod.fst).Nodup

def Cheap (d : Nat) (x : Line V) :=
  (∀ i, -2 ≤ x.coeff i ∧ x.coeff i ≤ 2) ∧
  -(2 * (d : Int) + 1) ≤ x.bound ∧ x.bound ≤ 2 * (d : Int) + 1

def Good (Φ : CNF V) (d : Nat) (L : List (Line V)) :=
  Derivation (Infers Φ) L ∧ ∀ x ∈ L, Cheap d x

variable {Φ : CNF V} {d : Nat} {L : List (Line V)} {p : Path V}

theorem push {ps : List (Line V)} {x : Line V} (ok : Good Φ d L)
    (rule : Infers Φ ps x) (mem : ps ⊆ L) (small : Cheap d x) :
    Good Φ d (x :: L) := by
  refine ⟨.cons ok.1 rule mem, ?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact small
  · exact ok.2 _ h

omit [ClauseMap V] in
theorem absent (v : V) (h : v ∉ p.map Prod.fst) : (against p).coeff v = 0 := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨i,b⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    cases b <;> simp [against, plus, slack, h.1, ih h.2]

omit [ClauseMap V] in
theorem unit (hp : Clean p) (i : V) : -1 ≤ (against p).coeff i ∧ (against p).coeff i ≤ 1 := by
  induction p with
  | nil => simp [against, contradiction]
  | cons a l ih =>
    rcases a with ⟨v,b⟩
    simp only [Clean, List.map_cons, List.nodup_cons] at hp
    by_cases h : i = v
    · subst i
      cases b <;> simp [against, plus, slack, absent v hp.1]
    · cases b <;> simpa [against, plus, slack, h] using ih hp.2

omit [ClauseMap V] in
theorem rhs (q : Path V) : 1 - (q.length : Int) ≤ (against q).bound ∧ (against q).bound ≤ 1 := by
  induction q with
  | nil => simp [against, contradiction]
  | cons a l ih =>
    rcases a with ⟨v,b⟩
    cases b <;> simp [against, plus, slack] <;> omega

omit [ClauseMap V] in
theorem cheap (hp : Clean p) (hd : p.length ≤ d) : Cheap d (against p) := by
  constructor
  · intro i
    have := unit hp i
    omega
  · have := rhs p
    omega

omit [ClauseMap V] in
theorem swap_path {q : Path V} (perm : List.Perm p q) : against p = against q := by
  induction perm with
  | nil => rfl
  | cons a h ih => cases a; simp [against, ih]
  | swap a b l =>
    rcases a with ⟨i,s⟩
    rcases b with ⟨j,t⟩
    simp only [against, plus, Inequality.mk.injEq]
    constructor
    · funext x; omega
    · omega
  | trans h k ih jh => exact ih.trans jh

theorem pad (ok : Good Φ d L) (present : against p ∈ L) (q : Path V)
    (hc : Clean (q ++ p)) (hd : (q ++ p).length ≤ d) :
    ∃ M, Good Φ d M ∧ L ⊆ M ∧ against (q ++ p) ∈ M ∧ M.length ≤ L.length + 2 * q.length := by
  induction q with
  | nil => exact ⟨L,ok,List.Subset.refl _,present,by simp⟩
  | cons a l ih =>
    rcases a with ⟨v,b⟩
    have h := hc
    simp only [Clean,List.cons_append,List.map_cons,List.nodup_cons] at h
    have hd' : (l ++ p).length ≤ d := by simp only [List.cons_append,List.length_cons] at hd; omega
    obtain ⟨M, g, sub, mem, cost⟩ := ih h.2 hd'
    have ax : Axiom Φ (slack v b) := by
      cases b
      · exact .nonneg v
      · exact .le_one v
    have tiny : Cheap d (slack v b) := by
      unfold Cheap
      constructor
      · intro i; cases b <;> simp [slack] <;> split <;> omega
      · cases b <;> simp [slack] <;> omega
    have first := push g (.given ax) (by simp) tiny
    have both : [slack v b, against (l ++ p)] ⊆ slack v b :: M := by
      intro t ht
      simp at ht
      rcases ht with rfl | rfl <;> simp [mem]
    have next := push first (.add (slack v b) (against (l ++ p))) both (cheap hc hd)
    refine ⟨_,next,fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub hx)),.head _,?_⟩
    simp only [List.length_cons]
    omega

/-- The pivot disappears in one sum and one ordinary rounded division. -/
theorem eliminate (ok : Good Φ d L) (hp : Clean p) (hd : p.length ≤ d) (v : V)
    (lo : against ((v,false) :: p) ∈ L) (hi : against ((v,true) :: p) ∈ L) :
    ∃ M, Good Φ d M ∧ L ⊆ M ∧ against p ∈ M ∧ M.length = L.length + 2 := by
  let twice : Line V := ⟨fun i => 2 * (against p).coeff i, 2 * (against p).bound - 1⟩
  have eq : plus (against ((v,false) :: p)) (against ((v,true) :: p)) = twice := by
    simp only [against,plus,slack,twice,Inequality.mk.injEq]
    constructor
    · funext i
      by_cases h : i = v <;> simp [h] <;> omega
    · simp; omega
  have rule : Infers Φ [against ((v,false) :: p), against ((v,true) :: p)] twice := by
    rw [← eq]; exact .add _ _
  have small : Cheap d twice := by
    unfold Cheap twice
    constructor
    · intro i; have := unit hp i; dsimp; omega
    · have := rhs p; dsimp; omega
  have sum := push ok rule (by simp [lo,hi]) small
  have div : Infers Φ [twice] (against p) := by
    have h := Infers.divide (Φ := Φ) (against p).coeff (2 * (against p).bound - 1)
      (show (0 : Int) < 2 by decide)
    rw [show (2 * (against p).bound - 1 + 2 - 1) / 2 = (against p).bound by omega] at h
    exact h
  have last := push sum div (by simp) (cheap hp hd)
  exact ⟨_,last,fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx),.head _,rfl⟩

/-- A falsified clause or a previously derived exclusion. The list q
contains the assignments missing from this one line. -/
def Clash (Φ : CNF V) (L : List (Line V)) (p : Path V) : Prop :=
  ∃ x q : Path V, List.Perm (q ++ x) p ∧ (against x ∈ L ∨ Axiom Φ (against x))

theorem close_leaf (ok : Good Φ d L) (hp : Clean p) (hd : p.length ≤ d)
    (clash : Clash Φ L p) :
    ∃ M, Good Φ d M ∧ L ⊆ M ∧ against p ∈ M ∧ M.length ≤ L.length + 2*d + 1 := by
  obtain ⟨x,q,perm,known⟩ := clash
  have hc : Clean (q ++ x) := (perm.symm.map Prod.fst).nodup hp
  have le : (q ++ x).length ≤ d := by rw [perm.length_eq]; exact hd
  have source : ∃ N, Good Φ d N ∧ L ⊆ N ∧ against x ∈ N ∧ N.length ≤ L.length + 1 := by
    rcases known with mem | ax
    · exact ⟨L,ok,.refl _,mem,by omega⟩
    · have hcx : Clean x := by
        unfold Clean at *
        rw [List.map_append] at hc
        exact hc.sublist (List.sublist_append_right ..)
      have bound : x.length ≤ d := by rw [List.length_append] at le; omega
      exact ⟨_,push ok (.given ax) (by simp) (cheap hcx bound),
        fun _ h => List.mem_cons_of_mem _ h,.head _,by simp⟩
  obtain ⟨N,valid,keep,mem,one⟩ := source
  obtain ⟨M,hM,sub,done,price⟩ := pad valid mem q hc le
  rw [swap_path perm] at done
  rw [List.length_append] at le
  exact ⟨M,hM,List.Subset.trans keep sub,done,by omega⟩

/-- Every extension of a partial assignment by the remaining variables
is clean, of length at most d, and already conflicts with an available line. -/
def Covered (Φ : CNF V) (d : Nat) (L : List (Line V)) : Path V → List V → Prop
  | p, [] => Clean p ∧ p.length ≤ d ∧ Clash Φ L p
  | p, v :: vs => ∀ b, Covered Φ d L ((v,b) :: p) vs

theorem at_parent {vs : List V} (h : Covered Φ d L p vs) : Clean p ∧ p.length ≤ d := by
  induction vs generalizing p with
  | nil => exact ⟨h.1,h.2.1⟩
  | cons v vs ih =>
    obtain ⟨hc,hd⟩ := ih (h false)
    simp only [Clean,List.map_cons,List.nodup_cons] at hc
    exact ⟨hc.2,by simp only [List.length_cons] at hd; omega⟩

theorem keep_cover {vs : List V} {N : List (Line V)}
    (h : Covered Φ d L p vs) (sub : L ⊆ N) : Covered Φ d N p vs := by
  induction vs generalizing p with
  | nil =>
    obtain ⟨c,bd,x,q,perm,avail⟩ := h
    exact ⟨c,bd,x,q,perm,avail.imp (fun hx => sub hx) id⟩
  | cons v vs ih => exact fun b => ih (h b)

/-- Local elimination. The number of new lines is independent of the
total number of variables and of the length of the existing derivation. -/
theorem eliminate_all {vs : List V} (ok : Good Φ d L) (h : Covered Φ d L p vs) :
    ∃ M, Good Φ d M ∧ L ⊆ M ∧ against p ∈ M ∧
      M.length + 2 ≤ L.length + (2*d+3) * 2^vs.length := by
  induction vs generalizing p L with
  | nil =>
    obtain ⟨M,g,s,done,cost⟩ := close_leaf ok h.1 h.2.1 h.2.2
    exact ⟨M,g,s,done,by simp;omega⟩
  | cons v vs ih =>
    obtain ⟨hp,hd⟩ := at_parent h
    obtain ⟨M,a,s,x,b⟩ := ih ok (h false)
    obtain ⟨N,c,t,y,e⟩ := ih a (keep_cover (h true) s)
    obtain ⟨O,f,u,z,g⟩ := eliminate c hp hd v (t x) y
    refine ⟨O,f,List.Subset.trans s (List.Subset.trans t u),z,?_⟩
    rw [List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    omega

/-- A complete assignment agrees with the commitments along a path. -/
def Matches (p : Path V) (x : V → Bool) : Prop := ∀ a ∈ p, x a.1 = a.2

omit [ClauseMap V] in
theorem extend (hp : Clean p) : ∃ x, Matches p x := by
  induction p with
  | nil => exact ⟨fun _ => false, by simp [Matches]⟩
  | cons a p ih =>
    simp only [Clean,List.map_cons,List.nodup_cons] at hp
    obtain ⟨x,hx⟩ := ih hp.2
    refine ⟨fun i => if i = a.1 then a.2 else x i,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · simp
    · have ne : t.1 ≠ a.1 := fun e => hp.1 (List.mem_map.mpr ⟨_,h,e⟩)
      simpa [ne] using hx t h

omit [DecidableEq V] [ClauseMap V] in
theorem matches_subset {x : V → Bool} {q : Path V} (h : Matches p x) (k : Matches q x)
    (inside : q.map Prod.fst ⊆ p.map Prod.fst) : q ⊆ p := by
  rintro ⟨i,b⟩ xq
  obtain ⟨⟨j,c⟩,jp,eq⟩ := List.mem_map.mp (inside (List.mem_map.mpr ⟨_,xq,rfl⟩))
  change j = i at eq
  subst j
  have same : c = b := (h _ jp).symm.trans (k _ xq)
  exact same ▸ jp

omit [ClauseMap V] in
theorem complement {q : Path V} (hq : Clean q) (sub : q ⊆ p) :
    ∃ r, List.Perm (r ++ q) p := by
  induction q generalizing p with
  | nil => exact ⟨p,by simp⟩
  | cons a q ih =>
    have avail := List.cons_subset.mp sub
    simp only [Clean,List.map_cons,List.nodup_cons] at hq
    have rest : q ⊆ p.erase a := by
      intro b hb
      have ne : b ≠ a := by
        rintro rfl
        exact hq.1 (List.mem_map.mpr ⟨_,hb,rfl⟩)
      exact (List.mem_erase_of_ne ne).mpr (avail.2 hb)
    obtain ⟨r,perm⟩ := ih hq.2 rest
    exact ⟨r,List.perm_middle.trans ((perm.cons a).trans (List.perm_cons_erase avail.1).symm)⟩

/-- Every assignment agreeing with p already falsifies an available
clause whose variables lie in the given local set. -/
def LocalConflict (Φ : CNF V) (L : List (Line V)) (p : Path V) (vs : List V) : Prop :=
  ∀ x, Matches p x → ∃ q : Path V, Clean q ∧ Matches q x ∧
    q.map Prod.fst ⊆ vs ++ p.map Prod.fst ∧ (against q ∈ L ∨ Axiom Φ (against q))

theorem covered_of {vs : List V} (clean : (vs ++ p.map Prod.fst).Nodup)
    (le : vs.length + p.length ≤ d) (clash : LocalConflict Φ L p vs) : Covered Φ d L p vs := by
  induction vs generalizing p with
  | nil =>
    have good : Clean p := clean
    obtain ⟨x,hx⟩ := extend good
    obtain ⟨q,hq,mq,sub,known⟩ := clash x hx
    obtain ⟨r,perm⟩ := complement hq (matches_subset hx mq sub)
    exact ⟨good,by simpa using le,q,r,perm,known⟩
  | cons v vs ih =>
    intro b
    have move : List.Perm (vs ++ ((v,b)::p).map Prod.fst)
        ((v::vs) ++ p.map Prod.fst) := List.perm_middle
    refine ih (move.symm.nodup clean) (by simp only [List.length_cons] at *; omega) ?_
    intro x hx
    obtain ⟨q,hq,mq,sub,known⟩ := clash x (fun a h => hx a (List.mem_cons_of_mem _ h))
    exact ⟨q,hq,mq,List.Subset.trans sub move.symm.subset,known⟩

/-- A batch corresponds to one Boolean input word, circuit gate or final
comparison. Every target uses t fixed bits and the same remaining list. -/
structure Batch (Φ : CNF V) (d : Nat) (L : List (Line V))
    (targets : List (Path V)) (vs : List V) (t : Nat) : Prop where
  count : targets.length ≤ 2^t
  space : t + vs.length ≤ d
  local_step : ∀ p ∈ targets, p.length = t ∧ (vs ++ p.map Prod.fst).Nodup ∧ LocalConflict Φ L p vs

theorem target_list {goals : List (Path V)} {vs : List V}
    (ready : ∀ p ∈ goals, Covered Φ d L p vs) {init : List (Line V)}
    (ok : Good Φ d init) (known : L ⊆ init) :
    ∃ M, Good Φ d M ∧ goals.map against ++ L ⊆ M ∧
      M.length ≤ init.length + goals.length * ((2*d+3) * 2^vs.length) := by
  induction goals generalizing init with
  | nil => exact ⟨_,ok,known,by simp⟩
  | cons p ps ih =>
    obtain ⟨M,g,s,c⟩ := ih (fun q h => ready q (List.mem_cons_of_mem _ h)) ok known
    have old : L ⊆ M := List.Subset.trans (List.subset_append_right ..) s
    obtain ⟨N,g',keep,mem,cost⟩ := eliminate_all g (keep_cover (ready p (.head _)) old)
    refine ⟨N,g',List.cons_subset.mpr ⟨mem,List.Subset.trans s keep⟩,?_⟩
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem one_batch {targets : List (Path V)} {vs : List V} {t : Nat}
    (batch : Batch Φ d L targets vs t) {init : List (Line V)}
    (ok : Good Φ d init) (known : L ⊆ init) :
    ∃ M, Good Φ d M ∧ targets.map against ++ L ⊆ M ∧
      M.length ≤ init.length + (2*d+3) * 2^d := by
  have ready : ∀ p ∈ targets, Covered Φ d L p vs := by
    intro p hp
    obtain ⟨len,clean,clash⟩ := batch.local_step p hp
    exact covered_of clean (by rw [len,Nat.add_comm]; exact batch.space) clash
  obtain ⟨M,g,s,c⟩ := target_list ready ok known
  refine ⟨M,g,s,Nat.le_trans c (Nat.add_le_add_left ?_ _)⟩
  have count : targets.length * 2^vs.length ≤ 2^d := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ batch.count)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) batch.space
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ count

inductive Schedule (Φ : CNF V) (d : Nat) : List (Line V) → Nat → Prop
  | finish {L : List (Line V)} : contradiction ∈ L → Schedule Φ d L 0
  | gate {L : List (Line V)} {targets : List (Path V)} {vs : List V} {t n : Nat} :
      Batch Φ d L targets vs t → Schedule Φ d (targets.map against ++ L) n → Schedule Φ d L (n+1)

theorem all_batches {n : Nat} (steps : Schedule Φ d L n)
    {init : List (Line V)} (ok : Good Φ d init) (known : L ⊆ init) :
    ∃ M, Refutation Φ M ∧ (∀ x ∈ M, Cheap d x) ∧ M.length ≤ init.length + n * ((2*d+3)*2^d) := by
  induction steps generalizing init with
  | finish mem => exact ⟨_,⟨ok.1,known mem⟩,ok.2,by simp⟩
  | gate h _ ih =>
    obtain ⟨M,g,s,c⟩ := one_batch h ok known
    obtain ⟨N,v,b,cost⟩ := ih g s
    exact ⟨N,v,b,by rw [Nat.succ_mul]; omega⟩

theorem small_refutation {n : Nat} (steps : Schedule Φ d [] n) :
    ∃ M, Refutation Φ M ∧ (∀ x ∈ M, Cheap d x) ∧ M.length ≤ n * ((2*d+3)*2^d) := by
  obtain ⟨M,v,b,c⟩ := all_batches steps (init := []) ⟨.nil,by simp⟩ (List.Subset.refl _)
  exact ⟨M,v,b,by simpa using c⟩

/-- Local support counts for an input, an addition, either extremum
and the output comparison. Each count includes both copies. -/
theorem local_sizes (K : Nat) : 2*K ≤ 14*K+6 ∧
    6*K + 2*(K+1) ≤ 14*K+6 ∧
    6*K + 4*K + 4*(K+1) + 2 = 14*K+6 ∧
    6*K + 2*(K+1) ≤ 14*K+6 := by omega

theorem total_cost {K k w l n : Nat} (scale : k = 8 * (w * l))
    (wl : w ≤ 2^l) (ll : l ≤ 2^l) (bits : K ≤ k + l + 3)
    (count : n ≤ 5 * (32 * (w*l))^10) :
    n * ((2*(14*K+6)+3)*2^(14*K+6)) ≤ 2^(14*k + 36*l + 110) := by
  have wl2 : w*l ≤ 2^(2*l) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.mul_le_mul wl ll
  have many : n ≤ 2^(53 + 20*l) := by
    have a : 32 * (w*l) ≤ 2^(5+2*l) := by
      rw [Nat.pow_add]; exact Nat.mul_le_mul_left 32 wl2
    have b := Nat.mul_le_mul (show 5 ≤ 2^3 by decide) (Nat.pow_le_pow_left a 10)
    rw [← Nat.pow_mul,← Nat.pow_add,show 3 + (5 + 2*l)*10 = 53 + 20*l by omega] at b
    exact Nat.le_trans count b
  have price : 2*(14*K+6)+3 ≤ 2^(9+2*l) := by
    have low : 1 ≤ 2^(2*l) := Nat.one_le_pow _ _ (by decide)
    have mid : l ≤ 2^(2*l) := Nat.le_trans ll (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_add]
    change 2*(14*K+6)+3 ≤ 512 * 2^(2*l)
    omega
  have b := Nat.mul_le_mul many (Nat.mul_le_mul_right (2^(14*K+6)) price)
  rw [← Nat.pow_add,← Nat.pow_add] at b
  exact Nat.le_trans b (Nat.pow_le_pow_right (by decide) (by omega))

theorem explicit_refutation {K k w l n : Nat} (steps : Schedule Φ (14*K+6) [] n)
    (scale : k = 8*(w*l)) (wl : w ≤ 2^l) (ll : l ≤ 2^l) (bits : K ≤ k + l + 3)
    (count : n ≤ 5 * (32 * (w*l))^10) (big : 9 ≤ w) (lg : 4 ≤ l) :
    ∃ M, Refutation Φ M ∧ (∀ x ∈ M, Cheap (14*K+6) x) ∧ M.length ≤ 2^(15*k) := by
  obtain ⟨M,valid,small,cost⟩ := small_refutation steps
  have lower := Nat.mul_le_mul_right l big
  have last : 14*k + 36*l + 110 ≤ 15*k := by omega
  exact ⟨M,valid,small,Nat.le_trans cost (Nat.le_trans (total_cost scale wl ll bits count)
    (Nat.pow_le_pow_right (by decide) last))⟩

/-- The lower bound still applies if the allowance depends on the
number of lines itself. Here R is replaced by its certified lower bound. -/
theorem row_budget {w l v m len B : Nat} (big : 4 ≤ w) (lg : 1 ≤ l)
    (size : 180*m ≤ 2^(w-4)) (vars : v ≤ 180*m) (short : len ≤ 2^(w-3))
    (small : B ≤ (m+len)^(3*l)) :
    v*B + 1 ≤ 2^(4*(w*l)) := by
  have add : m+len ≤ 2^(w-2) := by
    rw [show w-2=w-4+1+1 by omega, Nat.pow_succ, Nat.pow_succ]
    rw [show w-3=w-4+1 by omega,Nat.pow_succ] at short
    omega
  have lim : B ≤ 2^(3*(w*l)) := by
    have h := Nat.le_trans small (Nat.pow_le_pow_left add (3*l))
    rw [← Nat.pow_mul] at h
    apply Nat.le_trans h
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le ..))
  have result := Nat.mul_le_mul (Nat.le_trans vars size) lim
  rw [← Nat.pow_add] at result
  have low := Nat.mul_le_mul_left w lg
  have high : w-4 + 3*(w*l) + 1 ≤ 4*(w*l) := by omega
  have h := Nat.pow_le_pow_right (show 0 < 2 by decide) high
  rw [Nat.pow_succ] at h
  have pos : 1 ≤ 2^(w-4 + 3*(w*l)) := Nat.one_le_pow _ _ (by decide)
  omega

#print axioms row_budget
#print axioms push
#print axioms absent
#print axioms unit
#print axioms rhs
#print axioms cheap
#print axioms swap_path
#print axioms pad
#print axioms eliminate
#print axioms close_leaf
#print axioms at_parent
#print axioms keep_cover
#print axioms eliminate_all
#print axioms extend
#print axioms matches_subset
#print axioms complement
#print axioms covered_of
#print axioms target_list
#print axioms one_batch
#print axioms all_batches
#print axioms small_refutation
#print axioms local_sizes
#print axioms total_cost
#print axioms explicit_refutation
end Local
