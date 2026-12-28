import Degree
namespace Audit149

/-- One pair of input bits per step, with arbitrary joint affine tests. -/
abbrev Cube : Nat → Type
  | 0 => Unit
  | m+1 => Bool × Bool × Cube m

def aff : (m : Nat) → (Cube m → Bool) → Prop
  | 0, _ => True
  | m+1, a => ∃ c d : Bool, ∃ b : Cube m → Bool, aff m b ∧
      ∀ (x y : Bool) (z : Cube m), a (x,y,z) = (((c && x) ^^ (d && y)) ^^ b z)

def ip : (m : Nat) → Cube m → Bool
  | 0, _ => false
  | m+1, (x,y,z) => (x && y) ^^ ip m z

theorem affine_false (m : Nat) : aff m (fun _ => false) := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨false,false,_,ih,fun x y _ => by simp⟩

theorem affine_closed (m : Nat) : Closed (aff m) := by
  induction m with
  | zero => intro _ _ _ _; trivial
  | succ m ih =>
    intro b a hb ha
    obtain ⟨c,d,r,hr,rb⟩ := hb
    obtain ⟨e,f,s,hs,sa⟩ := ha
    refine ⟨c ^^ e,d ^^ f,_,ih _ _ hr hs,fun x y z => ?_⟩
    have eq : ∀ c d e f x y u v : Bool,
        ((((c && x) ^^ (d && y)) ^^ u) ^^ (((e && x) ^^ (f && y)) ^^ v)) =
        ((((c ^^ e) && x) ^^ ((d ^^ f) && y)) ^^ (u ^^ v)) := by decide +kernel
    simp only [rb,sa,eq]

theorem left (m : Nat) : aff (m+1) (fun z => z.1) :=
  ⟨true,false,_,affine_false _,fun x y _ => by simp⟩
theorem right (m : Nat) : aff (m+1) (fun z => z.2.1) :=
  ⟨false,true,_,affine_false _,fun x y _ => by simp⟩
theorem rest (m : Nat) (a : Cube m → Bool) (ha : aff m a) :
    aff (m+1) (fun z => a z.2.2) :=
  ⟨false,false,_,ha,fun x y z => by simp⟩

def mass : (m : Nat) → (Cube m → Int) → Int
  | 0, f => f ()
  | m+1, f => mass m fun z => f (false,false,z) + f (false,true,z) +
      f (true,false,z) + f (true,true,z)

variable {m : Nat}

theorem mass_sub (f g : Cube m → Int) :
    mass m (fun z => f z - g z) = mass m f - mass m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [mass]
    rw [← ih]
    apply congrArg
    funext z
    omega

theorem mass_add (f g : Cube m → Int) :
    mass m (fun z => f z + g z) = mass m f + mass m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [mass]
    rw [← ih]
    apply congrArg
    funext z
    omega

theorem mass_scale (c : Int) (f : Cube m → Int) :
    mass m (fun z => c * f z) = c * mass m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [mass]
    rw [← ih]
    simp only [Int.mul_add]

def N (m : Nat) : Int := 2^m
theorem N_succ (m : Nat) : N (m+1) = N m * 2 := Int.pow_succ ..
theorem N_pos (m : Nat) : 0 < N m := Int.pow_pos (by decide)

theorem signed_const (a : Cube m → Bool) (ha : aff m a) (c : Int) :
    ∃ k : Int, mass m (signTimes a (fun _ => c)) = N m * N m * k := by
  induction m generalizing c with
  | zero => exact ⟨_, (Int.one_mul _).symm⟩
  | succ m ih =>
    obtain ⟨d,e,b,hb,h⟩ := ha
    rw [mass]
    by_cases hn : d = false ∧ e = false
    · obtain ⟨rfl,rfl⟩ := hn
      obtain ⟨k,hk⟩ := ih b hb c
      refine ⟨k,?_⟩
      have h4 : ∀ i : Int, i+i+i+i = 4*i := by omega
      simp only [signTimes, h, Bool.false_and, Bool.false_xor, h4]
      rw [mass_scale]
      unfold signTimes at hk
      rw [hk, N_succ]
      grind
    · refine ⟨0,?_⟩
      have vanish : ∀ z : Cube m,
          signTimes a (fun _ => c) (false,false,z) + signTimes a (fun _ => c) (false,true,z) +
          signTimes a (fun _ => c) (true,false,z) + signTimes a (fun _ => c) (true,true,z) = 0 := by
        intro z
        cases d <;> cases e <;> cases k : b z <;> simp_all [signTimes] <;> omega
      have zero := mass_scale (m:=m) 0 (fun _ => 0)
      simp only [Int.zero_mul] at zero
      simpa only [vanish, Int.mul_zero] using zero

/-- For each affine sign the signed mass has denominator at most 2^w
    after division by the cardinality. -/
theorem scaled_mass {f : Cube m → Int} {w : Nat} (p : Degree (aff m) w f) :
    ∀ a, aff m a → ∃ k : Int, N w * mass m (signTimes a f) = N m * N m * k := by
  induction p with
  | const w c =>
    intro a ha
    obtain ⟨k,h⟩ := signed_const a ha c
    exact ⟨N w * k, by rw [h]; grind⟩
  | @add w f g _ _ ih jh =>
    intro a ha
    obtain ⟨i,hi⟩ := ih a ha
    obtain ⟨j,hj⟩ := jh a ha
    have eq : signTimes a (fun z => f z + g z) =
        fun z => signTimes a f z + signTimes a g z := by
      funext z
      cases h : a z <;> simp [signTimes,h] <;> omega
    exact ⟨i+j,by rw [eq,mass_add,Int.mul_add,hi,hj,Int.mul_add]⟩
  | @sub w f g _ _ ih jh =>
    intro a ha
    obtain ⟨i,hi⟩ := ih a ha
    obtain ⟨j,hj⟩ := jh a ha
    have eq : signTimes a (fun z => f z - g z) =
        fun z => signTimes a f z - signTimes a g z := by
      funext z
      cases h : a z <;> simp [signTimes,h] <;> omega
    exact ⟨i-j,by rw [eq,mass_sub,Int.mul_sub,hi,hj,Int.mul_sub]⟩
  | @atom w v f b hb lt _ ih =>
    intro a ha
    obtain ⟨i,hi⟩ := ih a ha
    obtain ⟨j,hj⟩ := ih _ (affine_closed m a b ha hb)
    have eq : (fun z => 2 * signTimes a (fun u => if b u then f u else 0) z) =
        fun z => signTimes a f z - signTimes (fun u => a u ^^ b u) f z := by
      funext z
      cases h : a z <;> cases e : b z <;> simp [signTimes,h,e] <;> omega
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le lt
    have n : N w = N s * (N v * 2) := by
      rw [hs,Nat.add_comm]
      unfold N
      rw [Int.pow_add,Int.pow_succ]
    refine ⟨N s * (i-j),?_⟩
    rw [n,Int.mul_assoc,Int.mul_assoc,← mass_scale,eq,mass_sub,Int.mul_sub,hi,hj]
    grind

theorem mass_sign (m : Nat) : mass m (signTimes (ip m) (fun _ => 1)) = N m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [mass]
    have eq : (fun z : Cube m =>
        signTimes (ip (m+1)) (fun _ => 1) (false,false,z) +
        signTimes (ip (m+1)) (fun _ => 1) (false,true,z) +
        signTimes (ip (m+1)) (fun _ => 1) (true,false,z) +
        signTimes (ip (m+1)) (fun _ => 1) (true,true,z)) =
        fun z => 2 * signTimes (ip m) (fun _ => 1) z := by
      funext z
      cases h : ip m z <;> simp [ip,signTimes,h]
    rw [eq,mass_scale,ih,N_succ,Int.mul_comm]

theorem mass_const (m : Nat) : mass m (fun _ => 1) = N m * N m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [mass]
    have eq : (fun _ : Cube m => (1:Int) + 1 + 1 + 1) = fun _ => (4:Int) * 1 := rfl
    rw [eq,mass_scale,ih,N_succ]
    grind

theorem bit_lower (m : Nat) : ¬ Degree (aff (m+1)) (m+1) (bit (ip (m+1))) := by
  intro p
  let n := m+1
  obtain ⟨k,h⟩ := scaled_mass p _ (affine_false _)
  have eq : signTimes (ip n) (fun _ => 1) = fun z => 1 - 2 * bit (ip n) z := by
    funext z
    cases e : ip n z <;> simp [bit,signTimes,e]
  have hsign := mass_sign n
  rw [eq,mass_sub,mass_scale,mass_const] at hsign
  change N n * mass n (bit (ip n)) = N n * N n * k at h
  have hN := Int.ne_of_gt (N_pos n)
  have hk : mass n (bit (ip n)) = N n * k := by
    apply Int.eq_of_mul_eq_mul_left hN
    rw [← Int.mul_assoc]
    exact h
  rw [hk] at hsign
  have bad : (1 : Int) = N n - 2*k := by
    apply Int.eq_of_mul_eq_mul_left hN
    grind
  unfold n at bad
  rw [N_succ] at bad
  omega

theorem sign_lower (m : Nat) :
    ¬ Degree (aff (m+1)) m (signTimes (ip (m+1)) (fun _ => 1)) := by
  intro p
  obtain ⟨k,h⟩ := scaled_mass p _ (affine_false _)
  change N m * mass (m+1) (signTimes (ip (m+1)) (fun _ => 1)) = N (m+1) * N (m+1) * k at h
  rw [mass_sign] at h
  have bad : N m = N (m+1) * k := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (N_pos (m+1)))
    rw [← Int.mul_assoc, ← h, Int.mul_comm]
  rw [N_succ,Int.mul_assoc] at bad
  have h1 : (1 : Int) = 2*k := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (N_pos m))
    rw [Int.mul_one]
    exact bad
  omega

def pair (m : Nat) (z : Cube (m+1)) : Bool := z.1 && z.2.1

theorem twice_pair {w : Nat} (pos : 0 < w) {f : Cube (m+1) → Int} (p : Degree (aff (m+1)) w f) :
    Degree (aff (m+1)) (w+1) (fun z => if pair m z then 2*f z else 0) := by
  have eq : (fun z => if pair m z then 2*f z else 0) =
      fun z => if z.1 then f z - signTimes (fun t => t.2.1) f z else 0 := by
    funext z
    cases h : z.1 <;> cases k : z.2.1 <;> simp [pair,signTimes,h,k] <;> omega
  rw [eq]
  exact .atom (left m) (Nat.lt_succ_self _)
    (.sub p (sign_degree (affine_closed _) pos (right m) p))

theorem bit_upper (m : Nat) : Degree (aff m) (m+1) (bit (ip m)) := by
  induction m with
  | zero => exact .const _ 0
  | succ m ih =>
    let t := fun z : Cube (m+1) => bit (ip m) z.2.2
    have p : Degree (aff (m+1)) (m+1) t := pullback (fun z : Cube (m+1) => z.2.2) (rest m) ih
    have q : Degree (aff (m+1)) (m+1+1) (bit (pair m)) := by
      have eq : bit (pair m) = fun z => if z.1 then (if z.2.1 then 1 else 0) else 0 := by
        funext z
        cases h : z.1 <;> simp [bit,pair,h]
      rw [eq]
      exact .atom (left m) (show 1 < m+1+1 by omega) (.atom (right m) (Nat.lt_succ_self 0) (.const 0 1))
    have eq : bit (ip (m+1)) =
        fun z => t z + bit (pair m) z - (if pair m z then 2*t z else 0) := by
      funext z
      obtain ⟨x,y,u⟩ := z
      cases h : ip m u <;> cases x <;> cases y <;> simp [ip,bit,pair,t,h]
    rw [eq]
    exact .sub (.add (p.raise (by omega)) q) (twice_pair (by omega) p)

theorem sign_upper (m : Nat) : Degree (aff m) m (signTimes (ip m) (fun _ => 1)) := by
  induction m with
  | zero => exact .const 0 1
  | succ m ih =>
    cases m with
    | zero =>
      let l : List (Cube 1 → Bool) := [fun z => z.1, fun z => z.2.1]
      have ok : ∀ a ∈ l, aff 1 a := by
        intro a ha
        simp only [l,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl | rfl
        · exact left 0
        · exact right 0
      have eq : signTimes (ip 1) (fun _ => 1) =
          fun z => 1 - (if joint l z then (2 : Int)^(l.length-1) else 0) := by
        funext z
        obtain ⟨x,y,u⟩ := z
        cases x <;> cases y <;> rfl
      rw [eq]
      exact .sub (.const _ 1) (packed (affine_closed 1) (Nat.lt_succ_self 0) l ok)
    | succ k =>
      let t := fun z : Cube (k+1+1) => signTimes (ip (k+1)) (fun _ => 1) z.2.2
      have p : Degree (aff (k+1+1)) (k+1) t := pullback (fun z : Cube (k+1+1) => z.2.2) (rest (k+1)) ih
      have eq : signTimes (ip (k+1+1)) (fun _ => 1) =
          fun z => t z - (if pair (k+1) z then 2*t z else 0) := by
        funext z
        obtain ⟨x,y,u⟩ := z
        change (if ((x && y) ^^ ip (k+1) u) then (-1:Int) else 1) =
          (if ip (k+1) u then (-1:Int) else 1) -
          (if x && y then 2 * (if ip (k+1) u then (-1:Int) else 1) else 0)
        cases ip (k+1) u <;> cases x <;> cases y <;> rfl
      rw [eq]
      exact .sub (p.raise (by omega)) (twice_pair (by omega) p)

theorem exact_bit (m w : Nat) :
    Degree (aff m) w (bit (ip m)) ↔ m = 0 ∨ m+1 ≤ w := by
  cases m with
  | zero => exact ⟨fun _ => .inl rfl, fun _ => .const _ 0⟩
  | succ m =>
    constructor
    · intro p
      by_cases h : w ≤ m+1
      · exact (bit_lower m (p.raise h)).elim
      · omega
    · intro ge
      exact (bit_upper _).raise (by omega)

theorem exact_sign (m w : Nat) :
    Degree (aff m) w (signTimes (ip m) (fun _ => 1)) ↔ m ≤ w := by
  constructor
  · intro p
    cases m with
    | zero => omega
    | succ m =>
      by_cases h : w ≤ m
      · exact (sign_lower m (p.raise h)).elim
      · omega
  · exact (sign_upper m).raise

#print axioms affine_closed
#print axioms signed_const
#print axioms scaled_mass
#print axioms mass_sign
#print axioms bit_lower
#print axioms sign_lower
#print axioms twice_pair
#print axioms bit_upper
#print axioms sign_upper
#print axioms exact_bit
#print axioms exact_sign
end Audit149
