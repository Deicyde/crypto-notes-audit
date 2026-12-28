namespace RelationGap

theorem direct_order : orderOf G.a = 2 :=
  orderOf_eq_prime G.a_sq fun h => Tape.a_outside (by rw [h]; exact one_mem _)

theorem obstruction_from_tower (tower : HowiesTower) : Obstruction := by
  rintro Y hY acyclic ⟨-, y, ⟨e⟩⟩
  obtain ⟨P, fg, perfect, mem⟩ := tower Y hY acyclic y (e.symm G.a) ((e.symm.orderOf_eq _).trans direct_order)
  have perf : Group.IsPerfect (P.map e.toMonoidHom) := .map _
  exact Tape.exclude (P := P.map e.toMonoidHom) (fg_map fg _) ⟨_, mem, e.apply_symm_apply _⟩

end RelationGap
