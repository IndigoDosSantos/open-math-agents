import OMAReductions.R_oeis_a000166_R1

-- Credit: @IndigoDosSantos
-- Apply the signed period from R1 to every odd prime exponent.

namespace OMA.R_oeis_a000166_R1_H3_R2

private theorem even_power_mod_reduce (m n t : ℕ) (ht : Even t) :
    numDerangements n ^ t ≡ numDerangements (n % m) ^ t [MOD m] := by
  have h := (A000166.signed_mod_reduce m n).pow t
  have hsign (j : ℕ) : (((-1 : ℤ) ^ j) ^ t) = 1 := by
    rw [pow_right_comm, ht.neg_one_pow, one_pow]
  simp only [mul_pow, hsign, one_mul] at h
  exact Int.natCast_modEq_iff.mp (by simpa only [Nat.cast_pow] using h)

private theorem coprime_of_unit_index {n a k p : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (hpower : numDerangements n = a ^ k) (hunit : ¬ p ∣ numDerangements (n % p)) :
    a.Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  apply hunit
  apply (A000166.dvd_derangements_mod p n).mp
  rw [hpower]
  exact hd.trans (dvd_pow_self a hk)

private theorem unit_power_test {n a k m t : ℕ} (hpower : numDerangements n = a ^ k)
    (hcop : a.Coprime m) (htot : m.totient = k * t) (ht : Even t) :
    numDerangements (n % m) ^ t ≡ 1 [MOD m] := by
  have heuler := Nat.ModEq.pow_totient hcop
  rw [htot, pow_mul, ← hpower] at heuler
  exact (even_power_mod_reduce m n t ht).symm.trans heuler

private theorem exponent_prime_unit_test {n a k : ℕ} (hk : k.Prime) (ho : Odd k)
    (hpower : numDerangements n = a ^ k) (hunit : ¬ k ∣ numDerangements (n % k)) :
    numDerangements (n % (k ^ 2)) ^ (k - 1) ≡ 1 [MOD k ^ 2] := by
  have hcop := (coprime_of_unit_index hk hk.ne_zero hpower hunit).pow_right 2
  have htot : (k ^ 2).totient = k * (k - 1) := by
    rw [Nat.totient_prime_pow hk (by decide : 0 < (2 : ℕ))]
    simp
  have ht : Even (k - 1) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j, by omega⟩
  exact unit_power_test hpower hcop htot ht

/-- A remaining power whose exponent prime divides the derangement number. -/
def H1 : Prop :=
  ∀ n a k : ℕ, 10000 < n → 1 < a → k.Prime → Odd k →
    (Odd n → n % 8 = 1 ∧ k ∣ (n - 1).factorization 2) →
    ¬ (n % 9 = 4 ∨ n % 9 = 7) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    (∀ p : ℕ, p.Prime → p ∣ numDerangements (n % p) →
      p ^ k ∣ numDerangements (n % (p ^ k))) →
    (∀ p t : ℕ, p.Prime → Even t → p - 1 = k * t → ¬ p ∣ numDerangements (n % p) →
      numDerangements (n % p) ^ t ≡ 1 [MOD p]) →
    k ^ k ∣ numDerangements (n % (k ^ k)) →
    numDerangements n ≠ a ^ k

/-- A remaining power that is a unit at the exponent prime. -/
def H2 : Prop :=
  ∀ n a k : ℕ, 10000 < n → 1 < a → k.Prime → Odd k →
    (Odd n → n % 8 = 1 ∧ k ∣ (n - 1).factorization 2) →
    ¬ (n % 9 = 4 ∨ n % 9 = 7) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    (∀ p : ℕ, p.Prime → p ∣ numDerangements (n % p) →
      p ^ k ∣ numDerangements (n % (p ^ k))) →
    (∀ p t : ℕ, p.Prime → Even t → p - 1 = k * t → ¬ p ∣ numDerangements (n % p) →
      numDerangements (n % p) ^ t ≡ 1 [MOD p]) →
    (numDerangements (n % (k ^ 2)) ^ (k - 1) ≡ 1 [MOD k ^ 2]) →
    numDerangements n ≠ a ^ k

theorem main : H1 → H2 → OMA.R_oeis_a000166_R1.H3 := by
  intro h1 h2 n a k hn ha hk ho hoddIndex hmodNine _ hcofactor hpower
  have hdivTest (p : ℕ) (hp : p.Prime) (hd : p ∣ numDerangements (n % p)) :
      p ^ k ∣ numDerangements (n % (p ^ k)) := by
    have hd' : p ∣ a ^ k := hpower ▸ (A000166.dvd_derangements_mod p n).mpr hd
    apply (A000166.dvd_derangements_mod (p ^ k) n).mp
    rw [hpower]
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd') k
  have hunitTest (p t : ℕ) (hp : p.Prime) (ht : Even t) (hpt : p - 1 = k * t)
      (hunit : ¬ p ∣ numDerangements (n % p)) : numDerangements (n % p) ^ t ≡ 1 [MOD p] :=
    unit_power_test hpower (coprime_of_unit_index hp hk.ne_zero hpower hunit)
      ((Nat.totient_prime hp).trans hpt) ht
  by_cases hdiv : k ∣ numDerangements (n % k)
  · exact h1 n a k hn ha hk ho hoddIndex hmodNine hcofactor hdivTest hunitTest (hdivTest k hk hdiv) hpower
  · exact h2 n a k hn ha hk ho hoddIndex hmodNine hcofactor hdivTest hunitTest
      (exponent_prime_unit_test hk ho hpower hdiv) hpower

end OMA.R_oeis_a000166_R1_H3_R2
