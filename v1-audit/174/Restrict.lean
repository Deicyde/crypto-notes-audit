import Shared.ProofSystems.ParityResolution
import Std

open ProofSystems ProofSystems.ParityResolution

namespace RestrictCheck
variable {V : Type}
variable (s : V → Option Bool)

def fill (x : V → Bool) (v : V) : Bool := (s v).getD (x v)

def erase (C : Clause V) : Clause V := C.filter fun l => (s l.1).isNone

def keep (C : Clause V) : Bool := C.all fun l => s l.1 != some l.2

def residual (Φ : CNF V) : CNF V := (Φ.filter (keep s)).map (erase s)

def sub (C : LinearClause V) : LinearClause V :=
  C.map fun e => (e.1.filter fun v => (s v).isNone,
    e.2 ^^ parity (fill s fun _ => false) e.1)

theorem parity_sub (x : V → Bool) (l : List V) :
    parity (fill s x) l =
    (parity x (l.filter fun v => (s v).isNone) ^^ parity (fill s fun _ => false) l) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [parity, ih]
    cases hs : s v <;> simp [List.filter, parity, fill, hs] <;> grind

theorem sub_holds (x : V → Bool) (C : LinearClause V) :
    (sub s C).Holds x ↔ C.Holds (fill s x) := by
  have step (e : LinearEquation V) :
      parity x (e.1.filter fun v => (s v).isNone) = (e.2 ^^ parity (fill s fun _ => false) e.1)
      ↔ parity (fill s x) e.1 = e.2 := by
    rw [parity_sub s x e.1]
    cases parity x (e.1.filter fun v => (s v).isNone) <;>
      cases parity (fill s fun _ => false) e.1 <;> cases e.2 <;> decide
  constructor
  · rintro ⟨e,he,hx⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact ⟨a,ha,(step a).mp hx⟩
  · rintro ⟨e,he,hx⟩
    exact ⟨_,List.mem_map_of_mem he,(step e).mpr hx⟩

theorem literal_holds (x : V → Bool) (C : Clause V) :
    C.toLinear.Holds x ↔ C.Holds x := by
  constructor
  · rintro ⟨e,he,hx⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact ⟨a,ha,by simpa [parity] using hx⟩
  · rintro ⟨l,hl,hx⟩
    exact ⟨_,List.mem_map_of_mem hl,by simpa [parity] using hx⟩

theorem input_case (Φ : CNF V) (C : LinearClause V) (hC : C ∈ Φ.toLinear) :
    (∀ x, C.Holds (fill s x)) ∨
      ∃ D ∈ (residual s Φ).toLinear, (∀ x, D.Holds x → C.Holds (fill s x)) ∧
      (C = [] → D = []) := by
  obtain ⟨A, ha, rfl⟩ := List.mem_map.mp hC
  by_cases h : keep s A = true
  · refine Or.inr ⟨(erase s A).toLinear, ?_, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨ha,h⟩,rfl⟩,rfl⟩
    · intro x hx
      rw [literal_holds] at hx ⊢
      obtain ⟨l, hl, hv⟩ := hx
      obtain ⟨hl, hs⟩ := List.mem_filter.mp hl
      exact ⟨l, hl, by simpa [fill, Option.isNone_iff_eq_none.mp hs] using hv⟩
    · simp [Clause.toLinear, erase]
      grind
  · have yes : ∃ l ∈ A, s l.1 = some l.2 := by
      apply Classical.byContradiction
      intro no
      apply h
      exact List.all_eq_true.mpr fun l hl => bne_iff_ne.mpr fun hv => no ⟨l,hl,hv⟩
    obtain ⟨l, hl, hv⟩ := yes
    exact Or.inl fun x => (literal_holds _ _).mpr ⟨l, hl, by simp [fill,hv]⟩

def preserved (P : List (LinearClause V)) (A : LinearClause V) : Prop :=
  (∀ x, A.Holds (fill s x)) ∨
    ∃ D ∈ P, (∀ x, D.Holds x → A.Holds (fill s x)) ∧ (A = [] → D = [])

theorem transform {Φ : CNF V} {R : List (LinearClause V)}
    (der : Derivation (Infers Φ.toLinear) R) :
    ∃ P, Derivation (Infers (residual s Φ).toLinear) P ∧ P.length ≤ R.length ∧
      ∀ C ∈ R, preserved s P C := by
  induction der with
  | nil => exact ⟨[], .nil, by simp⟩
  | @cons earlier ps C _ inf prev ih =>
    obtain ⟨P, valid, size, old⟩ := ih
    by_cases truth : ∀ x, C.Holds (fill s x)
    · refine ⟨P,valid,by simp; omega,?_⟩
      intro D hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Or.inl truth
      · exact old D hd
    have next : ∃ D, Derivation (Infers (residual s Φ).toLinear) (D :: P) ∧
        (∀ x, D.Holds x → C.Holds (fill s x)) ∧ (C = [] → D = []) := by
      cases inf with
      | clause h =>
        obtain ⟨D, hD, rest⟩ := (input_case s Φ C h).resolve_left truth
        exact ⟨D, valid.cons (.clause hD) (by simp), rest⟩
      | @implied A B _ rule =>
        refine ⟨sub s C, ?_, fun x => (sub_holds s x C).mp, by rintro rfl; rfl⟩
        have ha := old A (prev (by simp))
        have hb := old B (prev (by simp))
        rcases ha with ta | ⟨a, ma, ia, _⟩ <;> rcases hb with tb | ⟨b, mb, ib, _⟩
        · exact False.elim (truth fun x => rule _ (ta x) (tb x))
        · exact valid.cons (.implied (A := b) (B := b) fun x h _ =>
            (sub_holds s x C).mpr (rule _ (ta x) (ib x h))) (by simp [mb])
        · exact valid.cons (.implied (A := a) (B := a) fun x h _ =>
            (sub_holds s x C).mpr (rule _ (ia x h) (tb x))) (by simp [ma])
        · exact valid.cons (.implied (A := a) (B := b) fun x h k =>
            (sub_holds s x C).mpr (rule _ (ia x h) (ib x k))) (by simp [ma,mb])
    obtain ⟨D,ok,imp,empty⟩ := next
    refine ⟨D :: P, ok, by simpa using size, ?_⟩
    intro E hE
    rcases List.mem_cons.mp hE with rfl | hE
    · exact Or.inr ⟨D, by simp, imp, empty⟩
    rcases old E hE with yes | ⟨d,m,rest⟩
    · exact Or.inl yes
    · exact Or.inr ⟨d,List.mem_cons_of_mem _ m,rest⟩

theorem restriction {Φ : CNF V} {R : List (LinearClause V)}
    (proof : Refutation Φ.toLinear R) :
    ∃ P, Refutation (residual s Φ).toLinear P ∧ P.length ≤ R.length := by
  obtain ⟨P,ok,size,h⟩ := transform s proof.1
  refine ⟨P,⟨ok,?_⟩,size⟩
  rcases h [] proof.2 with truth | ⟨d,m,_,e⟩
  · simpa [LinearClause.Holds] using truth (fun _ => false)
  · exact e rfl ▸ m

#print axioms restriction
end RestrictCheck
