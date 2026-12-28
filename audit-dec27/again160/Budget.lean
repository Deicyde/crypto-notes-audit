import Std

namespace Canonical

theorem overflow (ds : List Nat) (R : Nat) (big : R < ds.sum) :
    ∃ pre d tail, ds = pre ++ d :: tail ∧ pre.sum ≤ R ∧ R < pre.sum + d := by
  induction ds generalizing R with
  | nil => simp at big
  | cons a ds ih =>
    by_cases h : R < a
    · exact ⟨[],a,ds,rfl,by simp,by simpa using h⟩
    rw [List.sum_cons] at big
    obtain ⟨u,d,v,e,b,c⟩ := ih (R-a) (by omega)
    exact ⟨a::u,d,v,by rw [e,List.cons_append],by rw [List.sum_cons]; omega,
      by rw [List.sum_cons]; omega⟩

theorem sum_range (ds : List Nat) {l u : Nat}
    (h : ∀ d ∈ ds, l ≤ d ∧ d ≤ u ∧ d%2=0) :
    ds.length*l ≤ ds.sum ∧ ds.sum ≤ ds.length*u ∧ ds.sum%2=0 := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha := h a List.mem_cons_self
    have b := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    rw [List.length_cons, List.sum_cons, Nat.succ_mul, Nat.succ_mul]
    omega

/-- Take a maximal initial segment, then increase t of the selected costs by two. -/
theorem fill (ds : List Nat) {l h R : Nat}
    (bounds : ∀ d ∈ ds, l ≤ d ∧ d ≤ 16*h ∧ d%2=0)
    (even : R%2=0) (room : (8*h)*(16*h) ≤ R) (big : R < ds.sum) :
    ∃ pre d tail t, ds = pre ++ d :: tail ∧ pre.sum ≤ R ∧ R < pre.sum + d ∧
      t ≤ pre.length ∧ t < 8*h ∧ pre.sum + 2*t = R := by
  obtain ⟨pre,d,tail,e,lo,hi⟩ := overflow ds R big
  subst ds
  have dh := bounds d (by simp)
  have range := sum_range pre (l := l) (u := 16*h) (fun j hj => bounds j (by simp [hj]))
  have enough : 8*h ≤ pre.length := by
    by_cases bad : 8*h ≤ pre.length
    · exact bad
    have a := Nat.mul_le_mul_right (16*h) (show pre.length+1 ≤ 8*h by omega)
    rw [Nat.succ_mul] at a
    omega
  exact ⟨pre,d,tail,(R-pre.sum)/2,rfl,lo,hi,by omega,by omega,by omega⟩

theorem parameters {m N h : Nat} (space : 32*(m+1)*h ≤ N) :
    32*h ≤ N ∧ 8*m*(16*h) ≤ 4*N := by
  rw [Nat.mul_assoc, Nat.succ_mul m h] at space
  rw [Nat.mul_mul_mul_comm 8 m 16 h]
  omega

theorem exact_size (ds : List Nat) {N h L base : Nat}
    (hh : 8 ≤ h) (space : 32*h ≤ N)
    (lb : 32*(N*h)+11 ≤ L) (ub : L < 64*(N*h)+11)
    (lodd : L%2=1) (bodd : base%2=1) (bmax : base ≤ 3 + 22*(N*h) + 4*N)
    (slots : ds.length = 20*N)
    (bounds : ∀ d ∈ ds, 4*h ≤ d ∧ d ≤ 16*h ∧ d%2=0) :
    ∃ pre d tail t, ds = pre ++ d :: tail ∧ base + pre.sum ≤ L ∧ L < base + pre.sum + d ∧
      t ≤ pre.length ∧ t < 8*h ∧ base + pre.sum + 2*t = L := by
  have hn := Nat.mul_le_mul_left N hh
  have cap := (sum_range ds bounds).1
  rw [slots, Nat.mul_mul_mul_comm 20 N 4 h] at cap
  have sq := Nat.mul_le_mul_right h space
  rw [Nat.mul_assoc] at sq
  have room : (8*h)*(16*h) ≤ L-base := by
    rw [Nat.mul_mul_mul_comm 8 h 16 h]
    omega
  obtain ⟨pre,d,tail,t,e,a,b,c,f,g⟩ := fill ds
    bounds (by omega : (L-base)%2=0) room (by omega)
  exact ⟨pre,d,tail,t,e,by omega,by omega,c,f,by omega⟩

#print axioms overflow
#print axioms sum_range
#print axioms fill
#print axioms parameters
#print axioms exact_size
end Canonical
