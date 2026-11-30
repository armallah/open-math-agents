import OMAReductions.R_oeis_a000225_R1

-- Step oeis-a000225.R1.H2: shorter proof
-- Credit: @armallah

theorem OMA.solution : OMA.R_oeis_a000225_R1.H2 := by
  intro n hn j k hjk hk hp
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at hp
  obtain ⟨t, u, hu, h⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.sub_ne_zero_of_lt hjk)
  have ht : t < n := (Nat.pow_lt_pow_iff_right one_lt_two).mp <|
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hu.pos) (by omega)
  have h1 : 2 ^ 2 ^ t + 1 ∣ 2 ^ 2 ^ n - 1 := by
    have := Finset.dvd_prod_of_mem Nat.fermatNumber (Finset.mem_range.mpr ht)
    rw [Nat.prod_fermatNumber] at this
    simpa [Nat.fermatNumber, Nat.sub_sub] using this
  have h2 : 2 ^ 2 ^ t + 1 ∣ 2 ^ j + 2 ^ k := by
    have := (hu.nat_add_dvd_pow_add_pow (2 ^ 2 ^ t) 1).mul_left (2 ^ j)
    rwa [one_pow, ← pow_mul, ← h, mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hjk.le,
      add_comm (2 ^ k)] at this
  have hjk2 : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hjk
  have hk2 : 2 ^ (k + 1) ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right two_pos (by omega)
  have h4 : 2 ^ 2 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right two_pos (by omega)
  have ht2 : 2 ^ t ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right two_pos (by omega)
  have hn2 : 2 ^ (n - 1 + 1) = 2 ^ n := by congr 1; omega
  have h16 : 2 ^ (2 ^ t + 4) ≤ 2 ^ 2 ^ n :=
    Nat.pow_le_pow_right two_pos (by rw [pow_succ] at hn2; omega)
  have h0 : 1 ≤ 2 ^ 2 ^ t := Nat.one_le_two_pow
  rw [pow_succ] at hjk2 hk2
  rw [pow_add] at h16
  have hdvd : 2 ^ 2 ^ t + 1 ∣ 2 ^ 2 ^ n - 2 ^ j - 2 ^ k - 1 := by
    rw [show 2 ^ 2 ^ n - 2 ^ j - 2 ^ k - 1 = (2 ^ 2 ^ n - 1) - (2 ^ j + 2 ^ k) by omega]
    exact Nat.dvd_sub h1 h2
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
