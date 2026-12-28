theorem Setting.isCounterexample (S : Setting) : IsCounterexample S.p S.M := by
  obtain ⟨R⟩ := S.exists_auditRing
  refine ⟨?_, ⟨_, R.diagonal, R.chain_power _⟩, fun ε hε => ?_⟩
  · obtain ⟨L, h, large⟩ := S.large_limit
    exact ⟨_, L, h, S.isPChain_congruenceChain, large, S.one_le_congruenceChain⟩
  · obtain ⟨j, hj⟩ := (R.limit_bound.eventually (gt_mem_nhds hε)).exists
    obtain ⟨L, h, lower, upper⟩ := R.fixed j
    exact ⟨_, L, h, R.chain_power _, lower, upper.trans_lt hj⟩
