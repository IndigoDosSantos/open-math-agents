import OMAReductions.R_OeisA37274_home_prime_conjecture_R1

-- Credit: @IndigoDosSantos
-- The decimal suffix removes factors of 2 and 5 from the remaining starting values.

namespace OMA.R_OeisA37274_home_prime_conjecture_R1_H2_R1

open OeisA37274 Function

private theorem append_ge_mul (a b : ℕ) : a * b ≤ decimalAppend a b := by
  have hb : b ≤ 10 ^ decimalDigitCount b := by
    by_cases hz : b = 0
    · simp [hz]
    · simpa only [decimalDigitCount, if_neg hz] using
        (Nat.lt_base_pow_length_digits (m := b) (by decide : 1 < (10 : ℕ))).le
  exact (Nat.mul_le_mul_left a hb).trans (Nat.le_add_right _ _)

private theorem fold_ge_prod (l : List ℕ) (a : ℕ) :
    a * l.prod ≤ l.foldl decimalAppend a := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
      simp only [List.prod_cons, List.foldl_cons]
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right t.prod (append_ge_mul a b)).trans (ih _)

private theorem le_splice {n : ℕ} (hn : 1 < n) : n ≤ primeFactorSplice n := by
  have hbound (l : List ℕ) (hl : l ≠ []) : l.prod ≤ l.foldl decimalAppend 0 := by
    cases l with
    | nil => exact (hl rfl).elim
    | cons p t =>
        have hzero : decimalAppend 0 p = p := by simp [decimalAppend]
        rw [List.prod_cons, List.foldl_cons, hzero]
        exact fold_ge_prod t p
  calc
    n = n.primeFactorsList.prod := (Nat.prod_primeFactorsList (show n ≠ 0 by omega)).symm
    _ ≤ primeFactorSplice n := hbound _ ((Nat.primeFactorsList_ne_nil n).mpr hn)

private theorem split_last {α : Type} (l : List α) (h : l ≠ []) :
    ∃ t p, l = t ++ [p] := by
  induction l with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
      by_cases hxs : xs = []
      · subst xs
        exact ⟨[], x, rfl⟩
      · obtain ⟨t, p, ht⟩ := ih hxs
        exact ⟨x :: t, p, by simp [ht]⟩

private theorem factor_last {n : ℕ} (hn : 1 < n) :
    ∃ l p, n.primeFactorsList = l ++ [p] ∧ p.Prime := by
  obtain ⟨l, p, h⟩ := split_last _ ((Nat.primeFactorsList_ne_nil n).mpr hn)
  exact ⟨l, p, h, Nat.prime_of_mem_primeFactorsList (n := n) (by simp [h])⟩

private theorem factor_last_two {n p : ℕ} {xs : List ℕ}
    (hn : 5 < n) (hp : p ≤ 5) (h : n.primeFactorsList = xs ++ [p]) :
    ∃ t q, n.primeFactorsList = t ++ [q, p] ∧ q.Prime ∧ q ≤ p ∧ ∀ r ∈ t, r ≤ q := by
  have hne : xs ≠ [] := by
    intro hz
    have hprod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    have hpn : p = n := by simpa [h, hz] using hprod
    omega
  obtain ⟨t, q, ht⟩ := split_last xs hne
  have hL : n.primeFactorsList = t ++ [q, p] := by
    simpa [ht, List.append_assoc] using h
  have hs : (t ++ [q, p]).Pairwise (· ≤ ·) := by
    rw [← hL]
    exact (Nat.primeFactorsList_sorted n).pairwise
  have ha := List.pairwise_append.mp hs
  exact ⟨t, q, hL, Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hL]),
    (List.pairwise_cons.mp ha.2.1).1 p (by simp),
    fun r hr => ha.2.2 r hr q (by simp)⟩

private theorem splice_mod_last {n p d : ℕ} {l : List ℕ}
    (hd : d ∣ 10) (hL : n.primeFactorsList = l ++ [p]) :
    primeFactorSplice n % d = p % d := by
  have hdigit : decimalDigitCount p ≠ 0 := by
    by_cases hz : p = 0
    · simp [decimalDigitCount, hz]
    · intro hl
      have hdigits : (Nat.digits 10 p).length = 0 := by
        simpa [decimalDigitCount, hz] using hl
      have ht := Nat.lt_base_pow_length_digits (m := p) (by decide : 1 < (10 : ℕ))
      rw [hdigits, pow_zero] at ht
      omega
  have hdvd : d ∣ 10 ^ decimalDigitCount p := hd.trans (dvd_pow_self _ hdigit)
  rw [primeFactorSplice, hL, List.foldl_append]
  change decimalAppend (l.foldl decimalAppend 0) p % d = p % d
  unfold decimalAppend
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd]
  simp only [mul_zero, Nat.zero_mod, zero_add, Nat.mod_mod]

private theorem splice_two {n p q : ℕ} {l : List ℕ}
    (h : n.primeFactorsList = l ++ [q, p]) :
    primeFactorSplice n = decimalAppend (decimalAppend (l.foldl decimalAppend 0) q) p := by
  simp only [primeFactorSplice, h, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem product_two {n p q : ℕ} {l : List ℕ} (hn : n ≠ 0)
    (h : n.primeFactorsList = l ++ [q, p]) : n = l.prod * (q * p) := by
  calc
    n = n.primeFactorsList.prod := (Nat.prod_primeFactorsList hn).symm
    _ = l.prod * (q * p) := by simp [h, List.prod_append]

private theorem even_splice {n : ℕ} (hn : 5 < n) (he : primeFactorSplice n % 2 = 0) :
    n % 4 = 0 ∧ primeFactorSplice n % 4 = 2 := by
  obtain ⟨l, p, hl, hp⟩ := factor_last (n := n) (by omega)
  have hmod := splice_mod_last (by decide : 2 ∣ 10) hl
  have hp2 : p = 2 := hp.eq_two_or_odd.resolve_right (by omega)
  subst p
  obtain ⟨t, q, hL, hq, hqle, _⟩ := factor_last_two hn (by decide : 2 ≤ 5) hl
  have hq2 : q = 2 := by
    have := hq.two_le
    omega
  subst q
  have hprod := product_two (show n ≠ 0 by omega) hL
  have hsplice := splice_two hL
  have hd : decimalDigitCount 2 = 1 := by decide
  simp only [decimalAppend, hd, pow_one] at hsplice
  constructor <;> omega

private theorem splice_preserves_odd {n : ℕ} (hn : 5 < n) (ho : n % 2 = 1) :
    primeFactorSplice n % 2 = 1 := by
  by_contra! h
  have hz : primeFactorSplice n % 2 = 0 := by omega
  have hn4 := (even_splice hn hz).1
  omega

private theorem odd_factor {n p : ℕ} (hn : n % 2 = 1) (hp : p ∈ n.primeFactorsList) :
    p % 2 = 1 := by
  refine (Nat.prime_of_mem_primeFactorsList hp).eq_two_or_odd.resolve_left ?_
  intro h
  subst p
  have hn2 := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactorsList hp)
  omega

private theorem fold_threes_mod (l : List ℕ) (hl : ∀ q ∈ l, q = 3) (a : ℕ) :
    l.foldl decimalAppend a % 3 = a % 3 := by
  induction l generalizing a with
  | nil => rfl
  | cons q t ih =>
      have hq := hl q (by simp)
      have ht : ∀ r ∈ t, r = 3 := fun r hr => hl r (by simp [hr])
      have htail : t.foldl decimalAppend (decimalAppend a q) % 3 = decimalAppend a q % 3 := by
        apply ih <;> exact ht
      rw [List.foldl_cons, htail, hq]
      have hd : decimalDigitCount 3 = 1 := by decide
      simp only [decimalAppend, hd, pow_one]
      omega

/-- If an odd input splices to a multiple of five, the output has exactly one factor of five.
When the input already has at most one factor of five, a factor of three is also removed. -/
private theorem five_splice {n : ℕ} (hn : 5 < n) (ho : n % 2 = 1)
    (h5 : primeFactorSplice n % 5 = 0) :
    primeFactorSplice n % 25 ≠ 0 ∧
      (n % 25 ≠ 0 → n % 3 = 0 ∧ primeFactorSplice n % 3 = 2) := by
  obtain ⟨l, p, hl, hp⟩ := factor_last (n := n) (by omega)
  have hpmod : p % 5 = 0 := (splice_mod_last (by decide : 5 ∣ 10) hl).symm.trans h5
  have hp5 : p = 5 :=
    ((hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hpmod)).resolve_left (by decide)).symm
  subst p
  obtain ⟨t, q, hL, hq, hqle, ht⟩ := factor_last_two hn le_rfl hl
  have hqodd : q % 2 = 1 := odd_factor (p := q) ho (by simp [hL])
  have hqge := hq.two_le
  have hqcases : q = 3 ∨ q = 5 := by omega
  have hd5 : decimalDigitCount 5 = 1 := by decide
  rcases hqcases with hq3 | hq5
  · subst q
    have allThree : ∀ r ∈ t, r = 3 := by
      intro r hr
      have hmem : r ∈ n.primeFactorsList := by simp [hL, hr]
      have hodd := odd_factor ho hmem
      have hge := (Nat.prime_of_mem_primeFactorsList hmem).two_le
      have hle := ht r hr
      omega
    have hprefix : t.foldl decimalAppend 0 % 3 = 0 := fold_threes_mod t allThree 0
    have hprod := product_two (show n ≠ 0 by omega) hL
    have hsplice := splice_two hL
    have hd3 : decimalDigitCount 3 = 1 := by decide
    simp only [decimalAppend, hd3, hd5, pow_one] at hsplice
    constructor
    · omega
    · intro _
      constructor <;> omega
  · subst q
    have hprod := product_two (show n ≠ 0 by omega) hL
    have hsplice := splice_two hL
    simp only [decimalAppend, hd5, pow_one] at hsplice
    constructor
    · omega
    · intro h
      omega

private theorem le_iterate_splice {n : ℕ} (hn : 1 < n) (k : ℕ) :
    n ≤ (primeFactorSplice^[k]) n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (le_splice (hn.trans_le ih))

private theorem odd_within_two {n : ℕ} (hn : 5 < n) :
    ∃ k ≤ 2, (primeFactorSplice^[k]) n % 2 = 1 := by
  by_cases h : primeFactorSplice n % 2 = 1
  · exact ⟨1, by decide, h⟩
  · have hEven : primeFactorSplice n % 2 = 0 := by omega
    have hFirst := (even_splice hn hEven).2
    have hLarge : 5 < primeFactorSplice n := hn.trans_le (le_splice (by omega))
    have hOdd : primeFactorSplice (primeFactorSplice n) % 2 = 1 := by
      by_contra! hEven'
      have hz : primeFactorSplice (primeFactorSplice n) % 2 = 0 := by omega
      have hSecond := (even_splice hLarge hz).1
      omega
    exact ⟨2, by decide, hOdd⟩

private theorem odd_avoids_five_within_three {n : ℕ} (hn : 5 < n) (ho : n % 2 = 1) :
    ∃ k ≤ 3, (primeFactorSplice^[k]) n % 2 = 1 ∧ (primeFactorSplice^[k]) n % 5 ≠ 0 := by
  have hlarge1 : 5 < primeFactorSplice n := hn.trans_le (le_splice (by omega))
  have hodd1 := splice_preserves_odd hn ho
  by_cases h5first : primeFactorSplice n % 5 = 0
  · have h25first := (five_splice hn ho h5first).1
    have hlarge2 : 5 < primeFactorSplice (primeFactorSplice n) :=
      hlarge1.trans_le (le_splice (by omega))
    have hodd2 := splice_preserves_odd hlarge1 hodd1
    by_cases h5second : primeFactorSplice (primeFactorSplice n) % 5 = 0
    · have hsecond := five_splice hlarge1 hodd1 h5second
      have h3second := (hsecond.2 h25first).2
      have hodd3 := splice_preserves_odd hlarge2 hodd2
      have h5third : primeFactorSplice (primeFactorSplice (primeFactorSplice n)) % 5 ≠ 0 := by
        intro h
        have hz := ((five_splice hlarge2 hodd2 h).2 hsecond.1).1
        omega
      exact ⟨3, by decide, hodd3, h5third⟩
    · exact ⟨2, by decide, hodd2, h5second⟩
  · exact ⟨1, by decide, hodd1, h5first⟩

/-- Within five splices a starting value greater than five becomes coprime to ten. -/
theorem avoids_two_and_five_within_five {n : ℕ} (hn : 5 < n) :
    ∃ k ≤ 5, (primeFactorSplice^[k]) n % 2 = 1 ∧ (primeFactorSplice^[k]) n % 5 ≠ 0 := by
  obtain ⟨j, hj, ho⟩ := odd_within_two hn
  have hlarge := hn.trans_le (le_iterate_splice (by omega : 1 < n) j)
  obtain ⟨i, hi, h⟩ := odd_avoids_five_within_three hlarge ho
  exact ⟨i + j, by omega, by simpa only [Function.iterate_add_apply] using h⟩

/-- The remaining starts that are multiples of three. -/
def H1 : Prop :=
  ∀ n : ℕ, 48 < n → n % 2 = 1 → n % 5 ≠ 0 → n % 3 = 0 → ReachesPrime n

/-- The remaining starts that are coprime to thirty. -/
def H2 : Prop :=
  ∀ n : ℕ, 48 < n → n % 2 = 1 → n % 5 ≠ 0 → n % 3 ≠ 0 → ReachesPrime n

theorem main : H1 → H2 → OMA.R_OeisA37274_home_prime_conjecture_R1.H2 := by
  intro divThree other n hn
  obtain ⟨k, _, h2, h5⟩ := avoids_two_and_five_within_five (n := n) (by omega)
  have hlarge := hn.trans_le (le_iterate_splice (by omega : 1 < n) k)
  have hreach : ReachesPrime ((primeFactorSplice^[k]) n) := by
    by_cases h : (primeFactorSplice^[k]) n % 3 = 0
    · exact divThree _ hlarge h2 h5 h
    · exact other _ hlarge h2 h5 h
  obtain ⟨j, hj⟩ := hreach
  exact ⟨j + k, by simpa only [Function.iterate_add_apply] using hj⟩

end OMA.R_OeisA37274_home_prime_conjecture_R1_H2_R1
