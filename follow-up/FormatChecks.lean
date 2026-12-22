import Standards.Rfc9420

/- Checks at anthropics/crypto-notes commit a9d52cd52f439085d5bcb306a8c318cd258878e9.
   These examples concern list serialization and version labels only. -/

namespace FormatChecks
open Standards

section
open Rfc9420

/-- The writer of a unit field produces no octets. -/
theorem unit_empty : write () = some [] := rfl

/-- The vector writer applied to one unit has the same output as for an empty list. -/
theorem unit_list_collision :
    write [()] = some [0] ∧ write ([] : List Unit) = some [0] := ⟨rfl, rfl⟩

/-- A decoder cannot recover both values from the common encoding. -/
theorem no_left_inverse :
    ¬ ∃ reader : Bytes → Option (List Unit),
        ∀ xs : List Unit, (write xs).bind reader = some xs := by
  rintro ⟨reader, h⟩
  have h₁ := h [()]
  have h₂ := h []
  rw [unit_list_collision.1] at h₁
  rw [unit_list_collision.2] at h₂
  have bad := h₁.symm.trans h₂
  contradiction

/-- Adding a tag makes the two example encodings distinct. -/
theorem lifted_unit_control :
    write [some ()] = some [1,1] ∧ write ([] : List (Option Unit)) = some [0] := ⟨rfl, rfl⟩

#eval decode (List Unit) [0]
#eval decode (List (Option Unit)) [1,1]
end

section
open Rfc9846

/-- The minimal ClientHello body layout used in the repository's version tests.
    The examples isolate version classification. They do not model a complete handshake. -/
def helloBody (greased : Bool) : Bytes :=
  [3,3] ++ List.replicate 32 0 ++ [0,0,2,0x13,1,1,0] ++
    if greased then [0,9,0,43,0,5,4,0x0a,0x0a,3,4] else [0,7,0,43,0,3,2,3,4]

-- The same decision procedure as lean/Run/Rfc9846.lean at line 387.
local instance (m) : Decidable (PermittedOffer m) := by
  unfold PermittedOffer
  infer_instance

def classify (body : Bytes) : Option (List ProtocolVersion × Bool × Bool) := do
  let m ← decode ClientHello.read body
  return (← m.versions, m.isTLS13, decide (PermittedOffer m))

/-- The GREASE value is an allowed placeholder for this list of supported versions. -/
theorem permitted_parameter :
    PermittedAdvertisement ([0x0a0a, 0x0304] : List ProtocolVersion) [0x0304] [0x0a0a] := by
  intro x hx h
  rcases List.mem_cons.mp hx with rfl | tail
  · exact (h (by simp)).elim
  · exact tail

/-- The version results on complete encoded examples are evaluated separately below. -/
def versionExamples := [classify (helloBody false), classify (helloBody true)]
#eval versionExamples

end
#print axioms unit_empty
#print axioms unit_list_collision
#print axioms no_left_inverse
#print axioms lifted_unit_control
#print axioms permitted_parameter
end FormatChecks
