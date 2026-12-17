import Mathlib

/- Verification status: Lean compilation confirmed by the user.
   This file supplies the rational prime selection in C51.4 once the budget for
   the sum of the logarithms of the excluded rational primes has been established. -/

open scoped BigOperators

namespace CubicC49C56

open Finset

/-- Iterate Bertrand's postulate, consuming one excluded prime after each hit. -/
theorem exists_prime_above_avoiding_of_card_le (n : ℕ) :
    ∀ (S : Finset ℕ) (B : ℕ), S.card ≤ n → 0 < B →
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ 2 ^ (n + 1) * B ∧ p ∉ S := by
  induction n with
  | zero =>
      intro S B hS hB
      have hS₀ : S = ∅ := card_eq_zero.mp (by omega)
      obtain ⟨p, hp, hBp, hpB⟩ := Nat.exists_prime_lt_and_le_two_mul B hB.ne'
      exact ⟨p, hp, hBp, by simpa only [zero_add, pow_one] using hpB, by simp [hS₀]⟩
  | succ n ih =>
      intro S B hS hB
      obtain ⟨p, hp, hBp, hpB⟩ := Nat.exists_prime_lt_and_le_two_mul B hB.ne'
      by_cases hm : p ∈ S
      · have hcardEq := Finset.card_erase_add_one hm
        have hcard : (S.erase p).card ≤ n := by omega
        obtain ⟨q, hq, hpq, hqp, hnot⟩ := ih (S.erase p) p hcard hp.pos
        refine ⟨q, hq, hBp.trans hpq, ?_, ?_⟩
        · calc
            q ≤ 2 ^ (n + 1) * p := hqp
            _ ≤ 2 ^ (n + 1) * (2 * B) := Nat.mul_le_mul_left _ hpB
            _ = (2 ^ (n + 1) * 2) * B := (mul_assoc _ _ _).symm
            _ = 2 ^ (n.succ + 1) * B :=
              congrArg (fun x : ℕ => x * B) (pow_succ (2 : ℕ) (n + 1)).symm
        · intro hqS
          exact hnot (mem_erase.mpr ⟨hpq.ne', hqS⟩)
      · refine ⟨p, hp, hBp, hpB.trans ?_, hm⟩
        exact Nat.mul_le_mul_right B (by
          simpa only [pow_one] using
            (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ n.succ + 1 by omega)))

/-- A logarithmic budget bounds the number of excluded primes above the cutoff. -/
theorem card_largeBadPrimes_le (S : Finset ℕ) (M δ C : ℝ) (hM : 1 < M) (hδ : 0 < δ)
    (hbudget : ∑ p ∈ S, Real.log (p : ℝ) ≤ C * Real.log M) :
    ((S.filter (fun p : ℕ => M ^ δ ≤ (p : ℝ))).card : ℝ) ≤ C / δ := by
  let T : Finset ℕ := S.filter (fun p : ℕ => M ^ δ ≤ (p : ℝ))
  have hTS : T ⊆ S := filter_subset _ _
  have hM₀ : 0 < M := zero_lt_one.trans hM
  have hlog : 0 < Real.log M := Real.log_pos hM
  have hweight (p : ℕ) (hp : p ∈ T) : δ * Real.log M ≤ Real.log (p : ℝ) := by
    have hp' : M ^ δ ≤ (p : ℝ) := (mem_filter.mp hp).2
    have h := Real.log_le_log (Real.rpow_pos_of_pos hM₀ δ) hp'
    simpa only [Real.log_rpow hM₀, mul_comm (Real.log M) δ] using h
  have hsum : (T.card : ℝ) * (δ * Real.log M) ≤ C * Real.log M := by
    calc
      _ = ∑ _p ∈ T, δ * Real.log M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, Real.log (p : ℝ) := Finset.sum_le_sum hweight
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hTS
          (fun p _ _ => Real.log_natCast_nonneg p)
      _ ≤ _ := hbudget
  have hcard : (T.card : ℝ) * δ ≤ C := by
    have hsum' : ((T.card : ℝ) * δ) * Real.log M ≤ C * Real.log M := by
      simpa only [mul_assoc] using hsum
    by_contra hn
    exact (not_lt_of_ge hsum') (mul_lt_mul_of_pos_right (lt_of_not_ge hn) hlog)
  exact (le_div_iff₀ hδ).mpr hcard

/-- There is a prime above `M ^ δ` outside the excluded set, with a multiplicative
expansion depending only on the budget coefficient and the cutoff exponent. -/
theorem exists_rationalPrime_above_cutoff (S : Finset ℕ) (M δ C : ℝ) (hM : 1 < M) (hδ : 0 < δ)
    (hbudget : ∑ p ∈ S, Real.log (p : ℝ) ≤ C * Real.log M) :
    ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ M ^ δ < (p : ℝ) ∧
      (p : ℝ) ≤ (2 : ℝ) ^ (⌈C / δ⌉₊ + 2) * M ^ δ := by
  let T : Finset ℕ := S.filter (fun p : ℕ => M ^ δ ≤ (p : ℝ))
  let n : ℕ := ⌈C / δ⌉₊
  let B : ℕ := ⌈M ^ δ⌉₊
  have hnR : (T.card : ℝ) ≤ (n : ℝ) :=
    (card_largeBadPrimes_le S M δ C hM hδ hbudget).trans (Nat.le_ceil _)
  have hn : T.card ≤ n := by exact_mod_cast hnR
  have hbase : 0 < M ^ δ := Real.rpow_pos_of_pos (zero_lt_one.trans hM) δ
  have hB : 0 < B := Nat.ceil_pos.mpr hbase
  obtain ⟨p, hp, hBp, hpB, hnot⟩ := exists_prime_above_avoiding_of_card_le n T B hn hB
  have hBpR : (B : ℝ) < (p : ℝ) := by exact_mod_cast hBp
  have hlower : M ^ δ < (p : ℝ) := (Nat.le_ceil _).trans_lt hBpR
  have hBupper : (B : ℝ) ≤ 2 * M ^ δ := by
    have hceil : (B : ℝ) < M ^ δ + 1 := Nat.ceil_lt_add_one hbase.le
    have hpow : 1 ≤ M ^ δ := Real.one_le_rpow hM.le hδ.le
    linarith only [hceil, hpow]
  have hpS : p ∉ S := by
    intro hpS
    apply hnot
    change p ∈ S.filter (fun q : ℕ => M ^ δ ≤ (q : ℝ))
    exact mem_filter.mpr ⟨hpS, hlower.le⟩
  refine ⟨p, hp, hpS, hlower, ?_⟩
  have hpBR : (p : ℝ) ≤ (2 : ℝ) ^ (n + 1) * (B : ℝ) := by exact_mod_cast hpB
  calc
    (p : ℝ) ≤ (2 : ℝ) ^ (n + 1) * (B : ℝ) := hpBR
    _ ≤ (2 : ℝ) ^ (n + 1) * (2 * M ^ δ) := mul_le_mul_of_nonneg_left hBupper (by positivity)
    _ = ((2 : ℝ) ^ (n + 1) * 2) * M ^ δ := (mul_assoc _ _ _).symm
    _ = _ := congrArg (fun x : ℝ => x * M ^ δ) (pow_succ (2 : ℝ) (n + 1)).symm

end CubicC49C56
