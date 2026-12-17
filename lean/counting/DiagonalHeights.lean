import Mathlib

/- Verification status: Lean compilation confirmed by the user.
   This file covers the numerical inequalities and the finite reduction-class count in C51.
   The divisor relation, the height comparisons and the existence of a good reduction place
   are inputs supplied by the geometric and arithmetic parts of the argument. -/

open scoped BigOperators

namespace CubicC49C56

open Filter Finset

/-- A degree-at-most-b Euler polynomial cannot vanish at all of the twists
1 through b+1. The positivity data used to produce the polynomial is separate. -/
theorem exists_nonzero_eulerTwist (p : Polynomial ℝ) (b : ℕ)
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ b) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ b + 1 ∧ p.eval (q : ℝ) ≠ 0 := by
  classical
  by_contra hnone
  let shift : ℕ → ℝ := fun k => (k + 1 : ℕ)
  let S := (Finset.range (b + 1)).image shift
  have hinj : Function.Injective shift := by
    intro a c h
    change ((a + 1 : ℕ) : ℝ) = ((c + 1 : ℕ) : ℝ) at h
    have h' : a + 1 = c + 1 := by exact_mod_cast h
    omega
  have hS : S.card = b + 1 := by
    simp only [S, card_image_of_injective _ hinj, card_range]
  have hsub : S ⊆ p.roots.toFinset := by
    intro x hx
    change x ∈ (Finset.range (b + 1)).image shift at hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    have hk' := mem_range.mp hk
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    by_contra hn₀
    exact hnone ⟨k + 1, by omega, by omega, hn₀⟩
  have hcount : S.card ≤ b :=
    (card_le_card hsub).trans ((Multiset.toFinset_card_le p.roots).trans
      ((Polynomial.card_roots' p).trans hdeg))
  omega

/-- The numerical part of C51.5. Vanishing identifies the Euler polynomial
with the dimension of sections, and multiplying by a base section transports
nonvanishing to the fixed top twist. -/
theorem fixed_eulerTwist_has_section (p : Polynomial ℝ) (b : ℕ) (sectionDim : ℕ → ℕ)
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ b)
    (heuler : ∀ q : ℕ, 1 ≤ q → p.eval (q : ℝ) = (sectionDim q : ℝ))
    (htransport : ∀ q : ℕ, 1 ≤ q → q ≤ b + 1 →
      0 < sectionDim q → 0 < sectionDim (b + 1)) : 0 < sectionDim (b + 1) := by
  obtain ⟨q, hq, hqb, hneq⟩ := exists_nonzero_eulerTwist p b hp hdeg
  apply htransport q hq hqb
  apply Nat.pos_of_ne_zero
  intro hzero
  apply hneq
  rw [heuler q hq, hzero, Nat.cast_zero]

/-- C51.10. Choose the fiber-product length before choosing the height tolerance. -/
theorem exists_relativeDiagonalLength (e b : ℕ) (he : 0 < e)
    (δ D C : ℝ) (hδ : 0 < δ) (hD : 0 < D) :
    ∃ m : ℕ, 3 ≤ m ∧ 2 ≤ e * (m - 1) ∧
      ((e * (m - 1) - 1 : ℕ) : ℝ) * (δ / D) > ((b : ℝ) + 3) * C + 2 := by
  have hs : 0 < δ / D := div_pos hδ hD
  obtain ⟨n, hn⟩ := exists_nat_gt ((((b : ℝ) + 3) * C + 2) / (δ / D))
  let m : ℕ := n + 3
  have hm : m - 1 = n + 2 := by dsimp only [m]; omega
  have hcodim : m - 1 ≤ e * (m - 1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (m - 1) (show 1 ≤ e by omega)
  have hn' : n ≤ e * (m - 1) - 1 := by omega
  have hnR : (n : ℝ) ≤ ((e * (m - 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hn'
  refine ⟨m, by dsimp only [m]; omega, by omega, ?_⟩
  exact ((div_lt_iff₀ hs).mp hn).trans_le (mul_le_mul_of_nonneg_right hnR hs.le)

/-- Once the fixed-model ample-height coefficient is known, choose a rational tolerance. -/
theorem exists_relativeDiagonalTolerance (Cm : ℝ) (hCm : 0 < Cm) :
    ∃ ρ : ℚ, 0 < (ρ : ℝ) ∧ (ρ : ℝ) * Cm < 1 := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_rat_btwn (show (0 : ℝ) < 1 / Cm from one_div_pos.mpr hCm)
  exact ⟨ρ, hρ, (lt_div_iff₀ hCm).mp hρ'⟩

/-- C51.9 with explicit additive errors. The first two hypotheses are the
height consequence of the divisor relation and the truncated Vojta inequality. -/
theorem relativeDiagonalHeightUpper (b : ℕ)
    (c C Cm ρ L hExc hLog hBase disc count hAmple errDiv errV errCount errAmple : ℝ)
    (hρ : 0 ≤ ρ)
    (hdiv : c * hExc ≤ hLog + ((b : ℝ) + 1) * hBase + errDiv)
    (hvojta : hLog ≤ disc + count + ρ * hAmple + errV)
    (hbase : hBase ≤ C * L) (hdisc : disc ≤ C * L)
    (hcount : count ≤ C * L + errCount) (hample : hAmple ≤ Cm * L + errAmple) :
    c * hExc ≤ (((b : ℝ) + 3) * C + ρ * Cm) * L +
      (errDiv + errV + errCount + ρ * errAmple) := by
  have hbase' : ((b : ℝ) + 1) * hBase ≤ ((b : ℝ) + 1) * (C * L) :=
    mul_le_mul_of_nonneg_left hbase (by positivity)
  have hample' : ρ * hAmple ≤ ρ * (Cm * L + errAmple) :=
    mul_le_mul_of_nonneg_left hample hρ
  calc
    c * hExc ≤ hLog + ((b : ℝ) + 1) * hBase + errDiv := hdiv
    _ ≤ (C * L + (C * L + errCount) + ρ * (Cm * L + errAmple) + errV) +
          ((b : ℝ) + 1) * (C * L) + errDiv := by
      exact add_le_add (add_le_add (hvojta.trans
        (add_le_add (add_le_add (add_le_add hdisc hcount) hample') le_rfl)) hbase') le_rfl
    _ = _ := by ring

/-- C51.10 and the upper bound on the tolerance give a positive slope gap. -/
theorem relativeDiagonal_slopeGap (b : ℕ) (c C Cm ρ δ D : ℝ)
    (hc : ((b : ℝ) + 3) * C + 2 < c * (δ / D)) (hρ : ρ * Cm < 1) :
    ((b : ℝ) + 3) * C + ρ * Cm < c * (δ / D) := by
  linarith only [hc, hρ]

/-- After a positive slope gap, the two height bounds eventually contradict one another. -/
theorem eventually_relativeDiagonalHeightExclusion {ι : Type*} {l : Filter ι}
    (L : ι → ℝ) (hL : Tendsto L l atTop)
    (c lowerSlope upperSlope lowerError upperError : ℝ)
    (hc : 0 ≤ c) (hgap : upperSlope < c * lowerSlope) :
    ∀ᶠ j in l, ∀ h : ℝ,
      lowerSlope * L j - lowerError ≤ h → ¬ c * h ≤ upperSlope * L j + upperError := by
  have hpos : 0 < c * lowerSlope - upperSlope := sub_pos.mpr hgap
  have hlarge : ∀ᶠ j in l,
      (upperError + c * lowerError) / (c * lowerSlope - upperSlope) < L j :=
    hL.eventually (eventually_gt_atTop _)
  filter_upwards [hlarge] with j hj
  intro h hlow hupp
  have hstrict := (div_lt_iff₀ hpos).mp hj
  have hmult := mul_le_mul_of_nonneg_left hlow hc
  have hstrict' : upperError + c * lowerError < c * lowerSlope * L j - upperSlope * L j := by
    calc
      _ < L j * (c * lowerSlope - upperSlope) := hstrict
      _ = _ := by ring
  have hmult' : c * lowerSlope * L j - c * lowerError ≤ c * h := by
    calc
      _ = c * (lowerSlope * L j - lowerError) := by ring
      _ ≤ _ := hmult
  linarith only [hstrict', hmult', hupp]

/-- The large reduction class in C51.4. A real-valued pigeonhole bound avoids rounding
the two powers of the scale to natural numbers. -/
theorem exists_large_relativeDiagonalClass {α β : Type*} [DecidableEq β]
    (S : Finset α) (red : α → β) (M rate K : ℝ) (hM : 0 < M)
    (hK : K ≤ M ^ (rate / 4)) (hS : M ^ rate ≤ (S.card : ℝ))
    (hrange : ((S.image red).card : ℝ) ≤ K * M ^ (rate / 4)) :
    ∃ y ∈ S.image red, M ^ (rate / 2) ≤ ((S.filter (fun x => red x = y)).card : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := (Real.rpow_pos_of_pos hM _).trans_le hS
  have hSne : S.Nonempty := card_pos.mp (by exact_mod_cast hSpos)
  obtain ⟨x, hx⟩ := hSne
  have hT : (S.image red).Nonempty := ⟨red x, mem_image_of_mem red hx⟩
  have hexp : (rate / 4 + rate / 4) + rate / 2 = rate := by ring
  have hbudget : (S.image red).card • (M ^ (rate / 2)) ≤ ∑ _x ∈ S, (1 : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    calc
      _ ≤ (K * M ^ (rate / 4)) * M ^ (rate / 2) :=
        mul_le_mul_of_nonneg_right hrange (Real.rpow_nonneg hM.le _)
      _ ≤ (M ^ (rate / 4) * M ^ (rate / 4)) * M ^ (rate / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hM.le _))
          (Real.rpow_nonneg hM.le _)
      _ = M ^ rate := by rw [← Real.rpow_add hM, ← Real.rpow_add hM, hexp]
      _ ≤ _ := hS
  obtain ⟨y, hy, hweight⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (s := S) (t := S.image red) (f := red) (w := fun _ : α => (1 : ℝ))
    (fun z hz => mem_image_of_mem red hz) hT hbudget
  exact ⟨y, hy, by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hweight⟩

/-- The finite conclusion of C51.4, given the reduction-class budget and the height
comparisons off the exceptional locus. The geometric construction of that locus is separate. -/
theorem eventually_relativeDiagonalSubset {ι α β : Type*} [DecidableEq β]
    {l : Filter ι} (S : ι → Finset α) (red : ι → α → β) (M L : ι → ℝ)
    (m : ℕ) (Z : ι → (Fin m → α) → Prop) (height : ι → (Fin m → α) → ℝ)
    (rate K c lowerSlope upperSlope lowerError upperError : ℝ)
    (hL : Tendsto L l atTop) (hc : 0 ≤ c) (hgap : upperSlope < c * lowerSlope)
    (hscales : ∀ᶠ j in l, 0 < M j ∧ K ≤ M j ^ (rate / 4) ∧
      M j ^ rate ≤ ((S j).card : ℝ) ∧ (((S j).image (red j)).card : ℝ) ≤ K * M j ^ (rate / 4))
    (hcomparisons : ∀ᶠ j in l, ∀ (y : β) (u : Fin m → α),
      (∀ i, u i ∈ S j ∧ red j (u i) = y) → ¬ Z j u →
      lowerSlope * L j - lowerError ≤ height j u ∧
        c * height j u ≤ upperSlope * L j + upperError) :
    ∀ᶠ j in l, ∃ T : Finset α, T ⊆ S j ∧ M j ^ (rate / 2) ≤ (T.card : ℝ) ∧
      ∀ u : Fin m → α, (∀ i, u i ∈ T) → Z j u := by
  have hexcl := eventually_relativeDiagonalHeightExclusion L hL c lowerSlope upperSlope
    lowerError upperError hc hgap
  filter_upwards [hscales, hcomparisons, hexcl] with j hs hd hx
  obtain ⟨hM, hK, hS, hred⟩ := hs
  obtain ⟨y, _, hcard⟩ :=
    exists_large_relativeDiagonalClass (S j) (red j) (M j) rate K hM hK hS hred
  refine ⟨(S j).filter (fun x => red j x = y), filter_subset _ _, hcard, ?_⟩
  intro u hu
  by_contra hZ
  obtain ⟨hlower, hupper⟩ := hd y u (fun i => mem_filter.mp (hu i)) hZ
  exact hx (height j u) hlower hupper

end CubicC49C56
