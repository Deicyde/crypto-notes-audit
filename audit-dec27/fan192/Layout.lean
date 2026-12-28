import Cycle
import Pump

open WordEquations
namespace Ring192

def x (b i : Nat) := b + 2*i
def y (b i : Nat) := b + 2*i + 1

def atPort (f : Nat → Nat) (n i : Nat) := f (i % n)
def afterPort (f : Nat → Nat) (n i : Nat) := f ((i+1) % n)
def segment (n : Nat) (u v : Nat → Nat) (i : Nat) : Pattern Bool :=
  var (u i) :: ((mark (i%n)).map letter ++ [var (v i)])

def chain (n : Nat) (u v : Nat → Nat) : Nat → Pattern Bool
  | 0 => []
  | k+1 => chain n u v k ++ segment n u v k

def gadget (b n : Nat) : WordEquation Bool :=
  ⟨chain n (atPort (x b) n) (afterPort (y b) n) n,
   chain n (afterPort (x b) n) (atPort (y b) n) n⟩

theorem noVars (w : Word) : occurrences (w.map letter) = [] := by
  induction w <;> simp [*]

theorem names (n : Nat) (u v : Nat → Nat) (k : Nat) :
    (occurrences (chain n u v k)).Perm ((List.range k).map u ++ (List.range k).map v) := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    simp only [chain,segment,occurrences_append,occurrences_var,noVars,occurrences_nil,
      List.nil_append,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    apply (ih.append_right [u k,v k]).trans
    rw [List.append_assoc,List.append_assoc]
    apply List.Perm.append_left
    exact (List.perm_cons_append_cons (u k) (List.Perm.refl ((List.range k).map v ++ [v k]))).symm

theorem here (f : Nat → Nat) (n : Nat) :
    (List.range n).map (atPort f n) = (List.range n).map f := by
  apply List.map_congr_left
  intro i hi
  unfold atPort
  rw [Nat.mod_eq_of_lt (List.mem_range.mp hi)]

theorem rotation (f : Nat → Nat) (n : Nat) :
    ((List.range n).map (afterPort f n)).Perm ((List.range n).map f) := by
  cases n with
  | zero => simp
  | succ k =>
    have h : (List.range k).map (afterPort f (k+1)) = ((List.range k).map Nat.succ).map f := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      unfold afterPort
      rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (List.mem_range.mp hi))]
      rfl
    conv => lhs; rw [List.range_succ,List.map_append,h]
    conv => rhs; rw [List.range_succ_eq_map,List.map_cons]
    rw [List.map_cons,List.map_nil,afterPort,Nat.mod_self]
    exact List.perm_append_comm

theorem unique (f : Nat → Nat) (inj : ∀ i j, f i = f j → i = j) (n : Nat) :
    ((List.range n).map f).Nodup := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    simp at hb
    subst b
    exact fun eq => (Nat.ne_of_lt (List.mem_range.mp hi)) (inj _ _ eq)

theorem strict (b n : Nat) : (gadget b n).IsStrictlyRegular := by
  have hl := names n (atPort (x b) n) (afterPort (y b) n) n
  have hr := names n (afterPort (x b) n) (atPort (y b) n) n
  rw [here] at hl hr
  have l := hl.trans ((rotation (y b) n).append_left _)
  have r := hr.trans ((rotation (x b) n).append_right _)
  refine ⟨l.nodup_iff.mpr ?_,l.trans r.symm⟩
  rw [List.nodup_append]
  refine ⟨unique _ (by unfold x; intros; omega) _,unique _ (by unfold y; intros; omega) _,?_⟩
  intro a ha c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  unfold x y
  omega

#print axioms noVars
#print axioms names
#print axioms here
#print axioms rotation
#print axioms unique
#print axioms strict
end Ring192
