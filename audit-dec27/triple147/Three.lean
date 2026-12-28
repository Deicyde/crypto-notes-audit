import Split
namespace Triple147
open Axis
variable {ι : Type} {V : List ι} {k : Nat} {f g h : Gate ι}

def Common (V : List ι) (k : Nat) (f g h : Gate ι) : Prop :=
  ∃ (S : List ι) (x : Pt ι), S.Nodup ∧ S.length = k ∧ (∀ i ∈ S, i ∈ V) ∧
    ∀ y, (∀ i, i ∉ S → y i = x i) →
      (f.test y ↔ f.test x) ∧ (g.test y ↔ g.test x) ∧ (h.test y ↔ h.test x)

theorem finish {L : Layout ι} (nd : V.Nodup) (large : Large V L.part k)
    (win : Wins L f g h) : Common V k f g h := by
  obtain ⟨j,x,hf,hg,hh⟩ := win
  let full := V.filter (fun i => decide (L.part i = j))
  let S := full.take k
  have mem (i) (hi : i ∈ S) : i ∈ V ∧ L.part i = j := by
    have u : i ∈ full := List.mem_of_mem_take hi
    simpa [full] using u
  have hk : k ≤ full.length := large j
  refine ⟨S,x,(nd.filter _).take,by simp [S,Nat.min_eq_left hk],fun i hi => (mem i hi).1,?_⟩
  intro y same
  have ext : Outside L j x y := fun i hi => same i fun hs => hi (mem i hs).2
  exact ⟨hf y ext, hg y ext, hh y ext⟩

/-- Group a has unanimous signs, groups b,c,d have the first, second or third dissenting. -/
def kind (x y z : Bool) : Axis := if x = y then (if y = z then a else d) else if y = z then b else c

def groups (f g h : Gate ι) (i : ι) := kind (f.sign i) (g.sign i) (h.sign i)

def bit (v : Bool) (n : Nat) : Bool := if n % 2 = 1 then v else !v

def pairVal (j : Axis) (x y z : Bool) (n : Nat) : Bool :=
  match j with
  | a | b => bit y n
  | c | d => bit (if n < 2 then x else if n < 4 then y else z) n

def starVal (j : Axis) (x y z : Bool) (n : Nat) : Bool :=
  match j with
  | a => bit x n
  | b => bit (if n < 2 then y else x) n
  | c => bit (if n < 2 then x else y) n
  | d => bit (if n < 2 then x else z) n

def Check (v : Nat → Bool) (j : Axis) (x : Bool) (l r : Row) :=
  v (l.get j) = !x ∧ v (r.get j) = x

theorem readPair (j : Axis) (x y z : Bool)
    (ok : (j = a → kind x y z = a) ∧ (j = b → kind x y z = b)) :
    Check (pairVal j x y z) j x ⟨0,1,0,0⟩ ⟨1,0,1,1⟩ ∧
    Check (pairVal j x y z) j y ⟨0,0,2,2⟩ ⟨1,1,3,3⟩ ∧
    Check (pairVal j x y z) j z ⟨0,0,4,4⟩ ⟨1,1,5,5⟩ := by
  cases j <;> cases x <;> cases y <;> cases z <;>
    simp_all [Check,kind,pairVal,Row.get,bit]

theorem readStar (j : Axis) (x y z : Bool)
    (ok : kind x y z = a ∨ kind x y z = j) :
    Check (starVal j x y z) j x ⟨0,2,0,0⟩ ⟨1,3,1,1⟩ ∧
    Check (starVal j x y z) j y ⟨0,0,2,0⟩ ⟨1,1,3,1⟩ ∧
    Check (starVal j x y z) j z ⟨0,0,0,2⟩ ⟨1,1,1,3⟩ := by
  cases j <;> cases x <;> cases y <;> cases z <;>
    simp_all [Check,kind,starVal,Row.get,bit]

theorem two (nd : V.Nodup) (size : 4*k ≤ V.length)
    (ha : k ≤ count V (groups f g h) a) (hb : k ≤ count V (groups f g h) b) :
    Common V k f g h := by
  obtain ⟨Q,big,ok⟩ := twoParts nd _ size ha hb
  let L : Layout ι := ⟨Q,fun i => pairVal (Q i) (f.sign i) (g.sign i) (h.sign i)⟩
  have read (i : ι) := readPair (Q i) (f.sign i) (g.sign i) (h.sign i) (ok i)
  exact finish (L := L) nd big (pairFace (fun i => (read i).1) (fun i => (read i).2.1)
    (fun i => (read i).2.2))

theorem one (nd : V.Nodup) (size : 4*k ≤ V.length)
    (hb : count V (groups f g h) b < k) (hc : count V (groups f g h) c < k)
    (hd : count V (groups f g h) d < k) : Common V k f g h := by
  obtain ⟨Q,big,ok⟩ := onePart nd _ size hb hc hd
  let L : Layout ι := ⟨Q,fun i => starVal (Q i) (f.sign i) (g.sign i) (h.sign i)⟩
  have read (i : ι) := readStar (Q i) (f.sign i) (g.sign i) (h.sign i) (ok i)
  exact finish (L := L) nd big (starFace (fun i => (read i).1) (fun i => (read i).2.1)
    (fun i => (read i).2.2))

def Gate.flip (f : Gate ι) : Gate ι where
  sign := fun i => !(f.sign i)
  test := fun x => ¬f.test x
  mono := by
    intro x y xy hx hy
    apply hx
    refine f.mono y x ?_ hy
    intro i hi
    specialize xy i
    simp only [hi] at xy
    exact (show ∀ u v : Bool, (u = !v → v = !v) → u = v by decide) _ _ xy

theorem swap (e : Common V k f g h) : Common V k g f h := by
  obtain ⟨S,x,n,m,v,ok⟩ := e
  refine ⟨S,x,n,m,v,fun y hy => ?_⟩
  obtain ⟨r,s,t⟩ := ok y hy
  exact ⟨s,r,t⟩

theorem cycle (e : Common V k f g h) : Common V k g h f := by
  obtain ⟨S,x,n,m,v,ok⟩ := e
  refine ⟨S,x,n,m,v,fun y hy => ?_⟩
  obtain ⟨r,s,t⟩ := ok y hy
  exact ⟨s,t,r⟩

theorem unflip (e : Common V k f.flip g h) : Common V k f g h := by
  obtain ⟨S,x,n,m,v,ok⟩ := e
  refine ⟨S,x,n,m,v,fun y hy => ?_⟩
  obtain ⟨r,s,t⟩ := ok y hy
  have r' : ¬f.test y ↔ ¬f.test x := r
  exact ⟨by grind,s,t⟩

theorem equalCount {P Q : ι → Axis} {u v : Axis}
    (e : ∀ i, P i = u ↔ Q i = v) : count V P u = count V Q v := by
  unfold count
  congr 1
  exact List.filter_congr fun i _ => by simp [e i]

theorem primary (f g h : Gate ι) (nd : V.Nodup) (size : 4*k ≤ V.length)
    (ha : k ≤ count V (groups f g h) a) : Common V k f g h := by
  by_cases hb : k ≤ count V (groups f g h) b
  · exact two nd size ha hb
  have exch (p q r : Gate ι) (u v : Axis)
      (ok : ∀ x y z, kind x y z = u ↔ kind y x z = v) :
      count V (groups p q r) u = count V (groups q p r) v :=
    equalCount fun i => ok _ _ _
  by_cases hc : k ≤ count V (groups f g h) c
  · apply swap
    apply two nd size
    · rwa [exch _ _ _ a a (by decide)]
    · rwa [exch _ _ _ b c (by decide)]
  by_cases hd : k ≤ count V (groups f g h) d
  · apply cycle
    apply two nd size
    · rw [equalCount (P := groups h f g) (Q := groups f g h) (v := a) (fun i => (show ∀ x y z, kind z x y = a ↔ kind x y z = a by decide) (f.sign i) (g.sign i) (h.sign i))]
      exact ha
    · rw [equalCount (P := groups h f g) (Q := groups f g h) (v := d) (fun i => (show ∀ x y z, kind z x y = b ↔ kind x y z = d by decide) (f.sign i) (g.sign i) (h.sign i))]
      exact hd
  exact one nd size (by omega) (by omega) (by omega)

theorem three (f g h : Gate ι) (nd : V.Nodup) (size : 4*k ≤ V.length) : Common V k f g h := by
  have first (p q r : Gate ι) (hb : k ≤ count V (groups p q r) b) : Common V k p q r := by
    apply unflip
    apply primary _ _ _ nd size
    rw [equalCount (P := groups p.flip q r) (Q := groups p q r) (v := b) (fun i => (show ∀ x y z, kind (!x) y z = a ↔ kind x y z = b by decide) (p.sign i) (q.sign i) (r.sign i))]
    exact hb
  by_cases ha : k ≤ count V (groups f g h) a
  · exact primary _ _ _ nd size ha
  by_cases hb : k ≤ count V (groups f g h) b
  · exact first _ _ _ hb
  by_cases hc : k ≤ count V (groups f g h) c
  · apply swap
    apply first
    rw [equalCount (P := groups g f h) (Q := groups f g h) (v := c) (fun i => (show ∀ x y z, kind y x z = b ↔ kind x y z = c by decide) (f.sign i) (g.sign i) (h.sign i))]
    exact hc
  have hd := total V (groups f g h)
  apply cycle
  apply first
  rw [equalCount (P := groups h f g) (Q := groups f g h) (v := d) (fun i => (show ∀ x y z, kind z x y = b ↔ kind x y z = d by decide) (f.sign i) (g.sign i) (h.sign i))]
  omega

#print axioms finish
#print axioms readPair
#print axioms readStar
#print axioms one
#print axioms two
#print axioms primary
#print axioms three
end Triple147
