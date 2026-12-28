import Sparse

/-!
Change a sparse existential-first word into a universal-first word of
the very same length. Both new variables are unused and the suffix of
the word is copied verbatim. All encodings and semantics are the original
ones. Sparse and the padding lemmas are from the earlier audit.
-/

noncomputable section
namespace SizeDepth.Strict.Turn
open Complexity Shared GuessedPacking GuessedPacking.Domain FreshPad

def Universal (x : TapeWord) : Prop :=
  ∃ Φ : QuantifiedFormula, Φ.IsClosed ∧ (∀ C ∈ Φ.2, C.length ≤ 3) ∧
    (∃ v q, Φ.1 = (true,v) :: q) ∧ Φ.1.IsChain (fun p r => p.1 ≠ r.1) ∧ encode Φ = x

def slot (L : ℕ) := (L - 11) / 4 / 2

def oldHead (u : ℕ) : TapeWord :=
  [true,true,true,false,true,false] ++ blocks u ++ [true,false,true,false,true,false,true,false]

def newHead (u : ℕ) : TapeWord :=
  [true,true,true,true,false,false] ++ blocks u ++ [true,true,false,false,false,true,true,false]

def turn (x : TapeWord) : TapeWord :=
  let h := newHead (slot x.length)
  h ++ x.drop h.length

def undo (y : TapeWord) : TapeWord :=
  let h := oldHead (slot y.length)
  h ++ y.drop h.length

def distance : TapeWord → TapeWord → ℕ
  | a :: x, b :: y => (if a = b then 0 else 1) + distance x y
  | _, _ => 0

theorem skip (l x y : TapeWord) : distance (l ++ x) (l ++ y) = distance x y := by
  induction l <;> simp [distance, *]

theorem equal_length (u : ℕ) : (oldHead u).length = (newHead u).length := by
  simp [oldHead,newHead]

theorem six (u : ℕ) (rest : TapeWord) :
    distance (oldHead u ++ rest) (newHead u ++ rest) = 6 := by
  have self : distance rest rest = 0 := by simpa [distance] using skip rest [] []
  simp [oldHead,newHead,distance,List.append_assoc,skip,self]

def joined (Φ : QuantifiedFormula) (u v : ℕ) : QuantifiedFormula :=
  ((true,name u) :: (false,name v) :: Φ.1, Φ.2)

def suffix (Φ : QuantifiedFormula) (v : ℕ) : TapeWord :=
  blocks v ++ [true,true,false,false,false] ++ (encode Φ).drop 1

theorem printed (Φ : QuantifiedFormula) (u v : ℕ) :
    encode (joined Φ u v) = newHead u ++ suffix Φ v := by
  change true :: ((true :: ((true :: true :: false :: false :: encode (name u)) ++
    (true :: ((true :: false :: encode (name v)) ++ encode Φ.1)))) ++ encode Φ.2) =
    newHead u ++ (blocks v ++ [true,true,false,false,false] ++ (encode Φ.1 ++ encode Φ.2))
  rw [encode_name, encode_name]
  simp only [newHead,List.cons_append,List.nil_append,List.append_assoc]

theorem original (Φ : QuantifiedFormula) (B u v : ℕ)
    (r : FreshPad.count B (encode Φ).length = 1 + (u + (4 + v))) :
    encode (pad Φ B) = oldHead u ++ suffix Φ v := by
  rw [encode_pad]
  unfold bits
  rw [r, blocks_add, blocks_add, blocks_add]
  rw [show blocks 1 = [true,false] by rfl,
      show blocks 4 = [true,false,true,false,true,false,true,false] by rfl]
  simp only [oldHead,suffix,List.append_assoc,List.cons_append,List.nil_append]

theorem unused (Φ : QuantifiedFormula) {u : ℕ} (hu : (encode Φ).length ≤ u) :
    name u ∉ Φ.1.map Prod.snd := by
  intro hm
  have lt := binder_lt Φ.1 _ hm
  have pref : (encode Φ.1).length < (encode Φ).length := by
    change (encode Φ.1).length < (true :: (encode Φ.1 ++ encode Φ.2)).length
    rw [List.length_cons,List.length_append]
    omega
  rw [name_length] at lt
  omega

theorem closed_true (Φ : QuantifiedFormula) (hc : Φ.IsClosed) {u v : ℕ}
    (hu : (encode Φ).length ≤ u) (lt : u < v) :
    (joined Φ u v).IsClosed ∧ (encode (joined Φ u v) ∈ QBF ↔ encode Φ ∈ QBF) := by
  have disjoint : name u ≠ name v := by
    intro eq
    have h := congrArg (fun z => (encode z).length) eq
    rw [name_length,name_length] at h
    omega
  have au := unused Φ hu
  have av := unused Φ (hu.trans lt.le)
  have closed : (joined Φ u v).IsClosed := by
    refine ⟨List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨av,hc.1⟩⟩,?_⟩
    · exact fun hm => (List.mem_cons.mp hm).elim disjoint au
    · exact fun C hC l hl => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hc.2 C hC l hl))
  refine ⟨closed, ?_⟩
  rw [enc_iff closed, enc_iff hc]
  let a : V → Bool := fun _ => false
  have step (b c : Bool) : QuantifiedFormula.Holds Φ.2 Φ.1
      (Function.update (Function.update a (name u) b) (name v) c) ↔
      QuantifiedFormula.Holds Φ.2 Φ.1 a := by
    apply holds_congr
    intro C hC l hl
    have lq := hc.2 C hC l hl
    have ne₁ : l.1 ≠ name u := fun eq => au (eq ▸ lq)
    have ne₂ : l.1 ≠ name v := fun eq => av (eq ▸ lq)
    rw [Function.update_of_ne ne₂,Function.update_of_ne ne₁]
  change (∀ b, ∃ c, QuantifiedFormula.Holds Φ.2 Φ.1
    (Function.update (Function.update a (name u) b) (name v) c)) ↔ _
  constructor
  · intro h
    obtain ⟨c,hc'⟩ := h false
    exact (step false c).mp hc'
  · exact fun h b => ⟨false,(step b false).mpr h⟩

theorem split_form {x : TapeWord} (hx : Sparse x) :
    Universal (turn x) ∧ (turn x ∈ QBF ↔ x ∈ QBF) ∧
    ∃ z, x = oldHead (slot x.length) ++ z ∧ turn x = newHead (slot x.length) ++ z := by
  obtain ⟨⟨restricted,thin⟩,_⟩ := hx
  obtain ⟨Φ,B,hc,hb,rfl⟩ := thin
  obtain ⟨ψ,_,width,_,chain,eq⟩ := restricted
  obtain rfl : ψ = pad Φ B := encode_injective eq
  have info := exact_padding Φ hc B (bound_original hb)
  have room : 16*((encode Φ).length + 1) ≤ B :=
    (Nat.mul_le_mul_right _ (by omega : 16 ≤ 16*(level (encode (pad Φ B)).length+1))).trans hb
  let u := B / 2
  let v := FreshPad.count B (encode Φ).length - u - 5
  have split : FreshPad.count B (encode Φ).length = 1 + (u + (4 + v)) := by unfold v u FreshPad.count; omega
  have hu : (encode Φ).length ≤ u := by unfold u; omega
  have lt : u < v := by unfold v u FreshPad.count; omega
  have fixed : slot (encode (pad Φ B)).length = u := by rw [info.2.1]; unfold slot u; omega
  have old := original Φ B u v split
  have converted : turn (encode (pad Φ B)) = newHead u ++ suffix Φ v := by
    unfold turn
    rw [fixed, old]
    dsimp only
    rw [List.drop_left' (equal_length u)]
  have exact_word := converted.trans (printed Φ u v).symm
  obtain ⟨closed,truth⟩ := closed_true Φ hc hu lt
  refine ⟨⟨joined Φ u v,closed,width,⟨_,_,rfl⟩,?_,exact_word.symm⟩,
    exact_word.symm ▸ truth.trans info.2.2.symm, suffix Φ v, ?_, ?_⟩
  · change ((true,name u) :: (false,name v) :: Φ.1).IsChain _
    exact List.isChain_cons_cons.mpr ⟨by change true ≠ false; decide,List.isChain_cons.mpr (List.isChain_cons.mp chain)⟩
  · rw [fixed]; exact old
  · rw [fixed]; exact converted

theorem transfer {x : TapeWord} (hx : Sparse x) :
    Universal (turn x) ∧ (turn x ∈ QBF ↔ x ∈ QBF) ∧ (turn x).length = x.length ∧
    distance x (turn x) = 6 ∧ undo (turn x) = x := by
  obtain ⟨form,truth,z,e₁,e₂⟩ := split_form hx
  have len : (turn x).length = x.length := by
    calc
      (turn x).length = (newHead (slot x.length)).length + z.length := by rw [e₂,List.length_append]
      _ = (oldHead (slot x.length)).length + z.length := by rw [equal_length]
      _ = x.length := (congrArg List.length e₁).trans (List.length_append) |>.symm
  refine ⟨form, truth, len, ?_, ?_⟩
  · rw [e₂]
    exact (congrArg (fun w => distance w (newHead (slot x.length) ++ z)) e₁).trans (six _ _)
  · unfold undo
    rw [len,e₂]
    dsimp only
    rw [List.drop_left' (equal_length _).symm]
    exact e₁.symm

/-- The old predicate Sparse enforces a leading existential. We use its image. -/
def Image (y : TapeWord) : Prop := ∃ x, Sparse x ∧ turn x = y

def common (L : ℕ) : TapeWord :=
  let h := newHead (slot L)
  h ++ (commonPrefix (level L) L).drop h.length

theorem image_spec {y : TapeWord} (hy : Image y) :
    Universal y ∧ (∃ j : ℕ, y.length = 2^j + 11) ∧
    ∃ tail, y = common y.length ++ tail ∧ 4*(level y.length+1)*tail.length < y.length := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨form,_,len,_⟩ := transfer hx
  rw [len]
  refine ⟨form,hx.2,?_⟩
  have padImage : PaddedImage (level x.length) x := hx.1.2
  obtain ⟨tail,out,short⟩ := padImage.long_prefix.2
  have inside : (newHead (slot x.length)).length ≤ (commonPrefix (level x.length) x.length).length := by
    obtain ⟨Φ,B,hc,hb,eq⟩ := padImage
    have len' : x.length = 4*B+11 :=
      (congrArg List.length eq.symm).trans (pad_length Φ B (bound_original hb))
    have huge : 16*(level x.length+1) ≤ B := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hb
    have cap := Nat.div_le_self B (16*(level x.length+1))
    simp only [newHead,slot,commonPrefix,List.length_append,blocks_length,List.length_cons,List.length_nil]
    rw [show (x.length - 11) / 4 = B by omega]
    omega
  refine ⟨tail,?_,short⟩
  unfold common turn
  dsimp only
  rw [List.append_assoc, ← List.drop_append_of_le_length inside, ← out]

theorem disjoint_sparse {y : TapeWord} (hy : Image y) : ¬ Sparse y := by
  obtain ⟨Φ,_,_,⟨v,q,hq⟩,_,eq⟩ := (image_spec hy).1
  intro hs
  obtain ⟨Ψ,_,_,⟨w,r,hr⟩,_,e⟩ := hs.1.1
  obtain rfl : Ψ = Φ := encode_injective (e.trans eq.symm)
  rw [hr] at hq
  simp at hq

#print axioms disjoint_sparse
#print axioms closed_true
#print axioms split_form
#print axioms transfer
#print axioms image_spec
end SizeDepth.Strict.Turn
end

/-!
The conversion uses an ordinary multitape machine on raw bit strings.
Compose it with the printers, before applying the promised-input lower
bounds to the new image. No machine here computes a RAM layout.
-/

noncomputable section
namespace SizeDepth.Strict.Turn
open Complexity Shared GuessedPacking GuessedPacking.Domain Complexity.Timed

theorem remove_head {h : TapeWord → TapeWord}
    (hh : InTime (fun x => x) h List.length) :
    InTime (fun x => x) (fun x => x.drop (h x).length) List.length := by
  let p : Prog Slot := .forEach .work (fun _ => .pop .input)
  have pass (marks : TapeWord) (s : Store Slot) (t : ℕ) (hw : s .work = marks) :
      Ends p s t (fun s' t' => s' .input = (s .input).drop marks.length ∧
        s' .output = s .output ∧ t' ≤ t + 4*marks.length + 1) := by
    induction marks generalizing s t with
    | nil => exact .exit hw ⟨rfl,rfl,by omega⟩
    | cons b marks ih =>
      refine .forEach_cons hw <| .pop <| (ih _ _ rfl).mono ?_
      rintro s' t' ⟨ein,eout,time⟩
      change s' .input = (s .input).tail.drop marks.length at ein
      rw [List.drop_tail] at ein
      exact ⟨ein,eout,by rw [List.length_cons]; omega⟩
  obtain ⟨c,hc⟩ := hh.bigO_length
  refine InTime.of_prog (.assign hh .input .work ;; p ;;
    .assign (InTime.self (i := fun x => x)) .input .output) (4*c+6) ?_
  intro x
  refine .seq <| .assign x rfl <| .seq <| (pass (h x) _ _ rfl).mono ?_
  rintro s t ⟨ein,eout,time⟩
  refine .assign (x.drop (h x).length) ein ⟨rfl,?_⟩
  have : (h x).length ≤ c * x.length + c := hc x
  simp [initial] at eout time
  rw [eout,List.length_nil,List.length_drop,Nat.add_mul,Nat.mul_assoc]
  omega

theorem linear_turn : InTime (fun x => x) turn List.length := by
  let e (x : TapeWord) := enc (Binary.mk x.length)
  have data : InTime (fun x => x) (fun x => (e x).word) List.length := InTime.length
  have n : BTime e fun x => x.length := PTree.self
  have number : BTime e fun x => slot x.length :=
    ((n.subNat (.const 11)).divNat (.const 4)).divNat (.const 2)
  have value : BigO (fun x : TapeWord => slot x.length) List.length :=
    .of_le fun x => by unfold slot; omega
  have small (j : ℕ) : BigO (fun x => ((e x).size + 1) ^ j) List.length := by
    have h := (((ExponentAtMost.id.size_binary.add_const le_rfl 1).pow_small j).bigO_power
      zero_lt_one).comp (fun x : TapeWord => x.length)
    simpa [e,power] using h
  have bs := blocks_of_binary data number value small
  have head : InTime (fun x => x) (fun x : TapeWord => newHead (slot x.length)) List.length :=
    ((InTime.const [true,true,true,true,false,false]).append bs).append
      (.const [true,true,false,false,false,true,true,false])
  exact head.append (remove_head head)

theorem fixed_image (M : ℕ) : FixedReductions (fun y => Image y ∧ M ≤ y.length) := by
  intro a q ha aq Y hY
  obtain ⟨f,N,good,reduces,length,prints⟩ := fixed_sparse M a q ha aq Y hY
  have hp (x) := transfer (good x).1
  refine ⟨fun x => turn (f x),N,?_,fun x => (hp x).2.1.trans (reduces x),
    fun x => (hp x).2.2.1.trans (length x),
    (prints.comp (linear_turn.pull f)).mono (BigO.rfl.add prints.bigO_length)⟩
  exact fun x => ⟨⟨f x,(good x).1,rfl⟩,(good x).2.trans (hp x).2.2.1.ge⟩

open Classical in
theorem first_bit_errors {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3)
    (P : TuringMachine) (M C : ℕ) :
    ∃ y : TapeWord, Image y ∧ Universal y ∧ M ≤ y.length ∧
      ∀ t ≤ C * power (4 / 3 - ε) y.length + C,
        (P.run y t).output.head? ≠ some (decide (y ∈ QBF)) := by
  obtain ⟨y,⟨hy,large⟩,fail⟩ := partial_errors (fixed_image M) pos small (first P) C
  exact ⟨y,hy,(image_spec hy).1,large,fun t le printed => fail ((first_bit P y t _ printed).mono le)⟩

theorem ram_errors {w k : ℕ → ℕ} {R : RAM} {ε : ℝ}
    (pos : 0 < ε) (small : ε < 1 / 3)
    (hR : R.IsUniform) (fits : RAM.InputFits w k) (short : ExponentAtMost w 0) (M C : ℕ) :
    ∃ y : TapeWord, Image y ∧ Universal y ∧ M ≤ y.length ∧
      ∃ t ≥ C * power (4 / 3 - ε) y.length + C,
        ¬ ((R.run (w y.length) (k y.length) y t).1.val.val % 2 = 1 ↔ y ∈ QBF) := by
  by_contra absent
  apply not_decides_of_fixed (fixed_image M) pos small hR fits short
  refine ⟨C, fun y h t late => ?_⟩
  exact Classical.byContradiction fun wrong =>
    absent ⟨y,h.1,(image_spec h.1).1,h.2,t,late,wrong⟩

open Classical in
theorem textbook_errors {ε : ℝ} (pos : 0 < ε) (small : ε < 1 / 3)
    (w : ℕ → ℕ) (short : ExponentAtMost w 0) (p : WordRAM.Program) (M C : ℕ) :
    ∃ y : TapeWord, Image y ∧ Universal y ∧ M ≤ y.length ∧
      ¬ p.Outputs (w y.length) (y.map Bool.toNat) []
        [if y ∈ QBF then 1 else 0] (C * power (4 / 3 - ε) y.length + C) := by
  by_contra absent
  obtain ⟨R, c, one, uniform, simulates⟩ := exists_ram_simulating p
  refine not_decides_of_fixed (w := fun n => c * (w n + (n.log2 + c))) (k := fun _ => 1)
    (fixed_image M) pos small uniform (fun n => ?_) ?_ ⟨C, fun y h t late => ?_⟩
  · have wide : n.log2 + 1 ≤ c * (w n + (n.log2 + c)) := le_trans (by omega) (Nat.le_mul_of_pos_left _ one)
    have := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right Nat.two_pos wide)
    dsimp only
    omega
  · simp only [Nat.log2_eq_log_two]
    exact (short.add (ExponentAtMost.id.log.add_const le_rfl c)).const_mul c
  · have out : p.Outputs (w y.length) (y.map Bool.toNat) []
        [if y ∈ QBF then 1 else 0] (C * power (4 / 3 - ε) y.length + C) :=
      Classical.byContradiction fun miss => absent ⟨y,h.1,(image_spec h.1).1,h.2,miss⟩
    rw [simulates _ y _ t (out.mono late)]
    split <;> simp [*]

#print axioms remove_head
#print axioms linear_turn
#print axioms fixed_image
#print axioms first_bit_errors
#print axioms ram_errors
#print axioms textbook_errors
end SizeDepth.Strict.Turn
end
