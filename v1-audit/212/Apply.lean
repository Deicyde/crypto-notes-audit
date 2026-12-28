  finite_comparison (H := fun B : SquareZeroTuple F n m d => B.series)
    (nonneg := fun B => B.series_nonneg)
    (start := fun B => by rw [coeff_zero_booleanSeries hd, B.coeff_zero_series fun _ => hd])
    (roundTrip_isAveraging hd enough) (by positivity) (roundTrip_booleanSeries hd)
    (move := fun P => by
      obtain ⟨Q, round⟩ := P.exists_roundTrip hd enough
      obtain ⟨B,leP,leQ⟩ := P.exists_le_both Q
      exact ⟨B,leP,(leQ.smul (by positivity)).trans round⟩) A
