import SatTimeSpace.Encodings.DistinctVariables

/-! Uniqueness of the first two decimal fields, even with arbitrary trailing bits. -/
namespace SatTimeSpace.Audit
open ProofSystems (CNF)

def decimal (n : ℕ) : List ℕ := if n = 0 then [0] else (Nat.digits 10 n).reverse

theorem decimal_spec (n : ℕ) :
    (∀ d ∈ decimal n, d < 10) ∧ Nat.ofDigits 10 (decimal n).reverse = n ∧
      dimacs.numeral n = (decimal n).flatMap dimacs.digit := by
  by_cases h : n = 0
  · subst n
    exact ⟨by simp [decimal], by simp [decimal], by simp [decimal, Format.numeral]⟩
  · unfold decimal
    rw [if_neg h, List.reverse_reverse]
    exact ⟨fun _ hd => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd),
      Nat.ofDigits_digits .., by rw [Format.numeral, if_neg h]; rfl⟩

variable {sep r s : List Bool}

theorem field {l t : List ℕ} (hl : ∀ d ∈ l, d < 10) (ht : ∀ d ∈ t, d < 10)
    (eight : sep.length = 8) (stop : ∀ d < 10, dimacs.digit d ≠ sep)
    (h : l.flatMap dimacs.digit ++ (sep ++ r) = t.flatMap dimacs.digit ++ (sep ++ s)) :
    l = t ∧ r = s := by
  induction l generalizing t with
  | nil =>
    cases t with
    | nil => exact ⟨rfl, List.append_cancel_left (as := sep) h⟩
    | cons b t =>
      rw [List.flatMap_cons, List.append_assoc, List.flatMap_nil, List.nil_append] at h
      exact False.elim (stop b (ht b (by simp)) (List.append_inj h eight).1.symm)
  | cons a l ih =>
    rw [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp hl
    cases t with
    | nil =>
      rw [List.flatMap_nil, List.nil_append] at h
      exact False.elim (stop a ha (List.append_inj h eight.symm).1)
    | cons b t =>
      rw [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨hb, ht⟩ := List.forall_mem_cons.mp ht
      obtain ⟨eq, tail⟩ := List.append_inj h rfl
      have inj : ∀ i < 10, ∀ j < 10, dimacs.digit i = dimacs.digit j → i = j := by decide +kernel
      obtain ⟨rfl, rest⟩ := ih hl ht tail
      exact ⟨by rw [inj a ha b hb eq], rest⟩

theorem numeral {n m : ℕ} (eight : sep.length = 8) (stop : ∀ d < 10, dimacs.digit d ≠ sep)
    (h : dimacs.numeral n ++ (sep ++ r) = dimacs.numeral m ++ (sep ++ s)) :
    n = m ∧ r = s := by
  obtain ⟨hn, vn, dn⟩ := decimal_spec n
  obtain ⟨hm, vm, dm⟩ := decimal_spec m
  rw [dn, dm] at h
  obtain ⟨eq, rest⟩ := field hn hm eight stop h
  rw [eq, vm] at vn
  exact ⟨vn.symm, rest⟩

theorem sameHeader {φ ψ : CNF ℕ} (h : dimacs.write φ ++ r = dimacs.write ψ ++ s) :
    numVariables φ = numVariables ψ ∧ φ.length = ψ.length := by
  have head : dimacs.header = some (ascii "p cnf ", ascii " ", ascii "\n") := rfl
  simp only [Format.write, head, List.append_assoc] at h
  have words := List.append_cancel_left h
  obtain ⟨names, tail⟩ := numeral (sep := ascii " ") rfl (by decide +kernel) words
  exact ⟨names, (numeral (sep := ascii "\n") rfl (by decide +kernel) tail).1⟩

theorem necessary {φ ψ : CNF ℕ} (h : dimacs.write φ ++ r = dimacs.write ψ ++ s)
    (valid : IsThreeCNF ψ) : numVariables φ ≤ φ.length := by
  obtain ⟨v, c⟩ := sameHeader h
  rw [v, c]
  exact valid.2

end SatTimeSpace.Audit
