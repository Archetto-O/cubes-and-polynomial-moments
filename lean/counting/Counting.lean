import Mathlib

/- Verification status: Lean compilation confirmed by the user. -/

open scoped BigOperators

namespace CubicC49C56

open Finset

/-- Ordered tuples in the support, including tuples with repeated entries. -/
def tuples (A : Finset ℕ) (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun _ : Fin n => A)

def tupleSum (P : Polynomial ℤ) {n : ℕ} (u : Fin n → ℕ) : ℤ :=
  ∑ i, P.eval (u i : ℤ)

def fiber {α β : Type*} [DecidableEq β] (S : Finset α) (w : α → β) (t : β) :
    Finset α :=
  S.filter (fun x => w x = t)

def equalValuePairs {α β : Type*} [DecidableEq β] (S T : Finset α) (w : α → β) :
    Finset (α × α) :=
  (S ×ˢ T).filter (fun z => w z.1 = w z.2)

/-- The finite count for the moment of order twice the tuple length. -/
def energy (P : Polynomial ℤ) (A : Finset ℕ) (n : ℕ) : ℕ :=
  (equalValuePairs (tuples A n) (tuples A n) (tupleSum P)).card

private theorem card_equalValuePairs_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S T : Finset α) (w : α → β) :
    (equalValuePairs S T w).card = ∑ x ∈ S, (fiber T w (w x)).card := by
  have hmaps : Set.MapsTo (fun z : α × α => z.1) (↑(equalValuePairs S T w)) (↑S) := by
    intro z hz
    change z ∈ equalValuePairs S T w at hz
    simp only [equalValuePairs, mem_filter, mem_product] at hz
    exact hz.1.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hslice : (equalValuePairs S T w).filter (fun z => z.1 = x) =
      ({x} : Finset α) ×ˢ fiber T w (w x) := by
    ext z
    simp only [equalValuePairs, fiber, mem_filter, mem_product, mem_singleton]
    constructor
    · rintro ⟨⟨⟨_, hzT⟩, heq⟩, hz⟩
      exact ⟨hz, hzT, heq.symm.trans (congrArg w hz)⟩
    · rintro ⟨hz, hzT, heq⟩
      have hzS : z.1 ∈ S := by simpa only [hz] using hx
      exact ⟨⟨⟨hzS, hzT⟩, (congrArg w hz).trans heq.symm⟩, hz⟩
  rw [hslice, card_product, card_singleton, one_mul]

private theorem card_equalValuePairs_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S T : Finset α) (w : α → β) (B : ℝ)
    (hB : ∀ t, ((fiber T w t).card : ℝ) ≤ B) :
    ((equalValuePairs S T w).card : ℝ) ≤ (S.card : ℝ) * B := by
  rw [card_equalValuePairs_eq_sum, Nat.cast_sum]
  calc
    _ ≤ ∑ _x ∈ S, B := Finset.sum_le_sum (fun x _ => hB (w x))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem card_equalValuePairs_swap_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S T : Finset α) (w : α → β) :
    (equalValuePairs S T w).card ≤ (equalValuePairs T S w).card := by
  refine Finset.card_le_card_of_injOn (fun z : α × α => (z.2, z.1)) ?_ ?_
  · intro z hz
    change z ∈ equalValuePairs S T w at hz
    change (z.2, z.1) ∈ equalValuePairs T S w
    simp only [equalValuePairs, mem_filter, mem_product] at hz ⊢
    exact ⟨⟨hz.1.2, hz.1.1⟩, hz.2.symm⟩
  · intro z _ y _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- Split collisions by whether the second tuple belongs to the exceptional set. -/
theorem card_equalValuePairs_le_of_exceptional {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S E : Finset α) (w : α → β) (B C : ℝ)
    (hgood : ∀ t, ((fiber (S \ E) w t).card : ℝ) ≤ B)
    (hall : ∀ t, ((fiber S w t).card : ℝ) ≤ C) :
    ((equalValuePairs S S w).card : ℝ) ≤ (S.card : ℝ) * B + (E.card : ℝ) * C := by
  let good := equalValuePairs S (S \ E) w
  let bad := equalValuePairs S E w
  have hcover : equalValuePairs S S w ⊆ good ∪ bad := by
    intro z hz
    obtain ⟨⟨hz₁, hz₂⟩, heq⟩ :=
      (show (z.1 ∈ S ∧ z.2 ∈ S) ∧ w z.1 = w z.2 by
        simpa only [equalValuePairs, mem_filter, mem_product] using hz)
    by_cases hE : z.2 ∈ E
    · apply mem_union.mpr
      right
      change z ∈ equalValuePairs S E w
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hz₁, hE⟩, heq⟩
    · apply mem_union.mpr
      left
      change z ∈ equalValuePairs S (S \ E) w
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hz₁, mem_sdiff.mpr ⟨hz₂, hE⟩⟩, heq⟩
  have hbad : (bad.card : ℝ) ≤ (E.card : ℝ) * C := by
    calc
      _ ≤ ((equalValuePairs E S w).card : ℝ) := by
        exact_mod_cast card_equalValuePairs_swap_le S E w
      _ ≤ _ := card_equalValuePairs_le E S w C hall
  calc
    _ ≤ ((good ∪ bad).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
    _ ≤ (good.card : ℝ) + (bad.card : ℝ) := by
      exact_mod_cast Finset.card_union_le good bad
    _ ≤ _ := add_le_add (card_equalValuePairs_le S (S \ E) w B hgood) hbad

/-- A bound for each fiber of the tail gives a bound after adjoining one coordinate. -/
theorem card_tupleFiber_succ_le (P : Polynomial ℤ) (A : Finset ℕ) (n : ℕ) (B : ℝ)
    (hB : ∀ t, ((fiber (tuples A n) (tupleSum P) t).card : ℝ) ≤ B) (t : ℤ) :
    ((fiber (tuples A (n + 1)) (tupleSum P) t).card : ℝ) ≤ (A.card : ℝ) * B := by
  let S := fiber (tuples A (n + 1)) (tupleSum P) t
  have hmaps : Set.MapsTo (fun u : Fin (n + 1) → ℕ => u 0) (↑S) (↑A) := by
    intro u hu
    change u ∈ fiber (tuples A (n + 1)) (tupleSum P) t at hu
    simp only [fiber, mem_filter] at hu
    exact Fintype.mem_piFinset.mp hu.1 0
  have hslice (a : ℕ) : (S.filter (fun u => u 0 = a)).card ≤
      (fiber (tuples A n) (tupleSum P) (t - P.eval (a : ℤ))).card := by
    refine Finset.card_le_card_of_injOn (fun u (i : Fin n) => u i.succ) ?_ ?_
    · intro u hu
      change u ∈ S.filter (fun v => v 0 = a) at hu
      obtain ⟨hS, ha⟩ := mem_filter.mp hu
      change u ∈ fiber (tuples A (n + 1)) (tupleSum P) t at hS
      obtain ⟨huA, huSum⟩ := mem_filter.mp hS
      change (fun i : Fin n => u i.succ) ∈
        fiber (tuples A n) (tupleSum P) (t - P.eval (a : ℤ))
      apply mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp huA i.succ), ?_⟩
      simp only [tupleSum, Fin.sum_univ_succ, ha] at huSum ⊢
      omega
    · intro u hu v hv h
      change u ∈ S.filter (fun z => z 0 = a) at hu
      change v ∈ S.filter (fun z => z 0 = a) at hv
      funext i
      refine Fin.cases (motive := fun j => u j = v j) ?_ ?_ i
      · exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      · exact fun j => congrFun h j
  change (S.card : ℝ) ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  calc
    _ ≤ ∑ _a ∈ A, B := by
      apply Finset.sum_le_sum
      intro a _
      exact le_trans (by exact_mod_cast hslice a) (hB (t - P.eval (a : ℤ)))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- C55.2. The three premises are the regular fiber bound, the pair fiber bound,
and the total size bound for the exceptional set. -/
theorem sixthMoment_le (P : Polynomial ℤ) (A : Finset ℕ)
    (E : Finset (Fin 3 → ℕ)) (regularBound pairBound exceptionalBound : ℝ)
    (hgood : ∀ t, ((fiber (tuples A 3 \ E) (tupleSum P) t).card : ℝ) ≤ regularBound)
    (hpair : ∀ t, ((fiber (tuples A 2) (tupleSum P) t).card : ℝ) ≤ pairBound)
    (hE : (E.card : ℝ) ≤ exceptionalBound * (A.card : ℝ) ^ 2) :
    (energy P A 3 : ℝ) ≤
      (regularBound + exceptionalBound * pairBound) * (A.card : ℝ) ^ 3 := by
  have hp : 0 ≤ pairBound := le_trans (Nat.cast_nonneg _) (hpair 0)
  have hcount : ((tuples A 3).card : ℝ) = (A.card : ℝ) ^ 3 := by
    simp only [tuples, Fintype.card_piFinset_const, Nat.cast_pow]
  calc
    _ ≤ ((tuples A 3).card : ℝ) * regularBound +
          (E.card : ℝ) * ((A.card : ℝ) * pairBound) :=
      card_equalValuePairs_le_of_exceptional (tuples A 3) E (tupleSum P) regularBound
        ((A.card : ℝ) * pairBound) hgood (card_tupleFiber_succ_le P A 2 pairBound hpair)
    _ ≤ (A.card : ℝ) ^ 3 * regularBound +
          (exceptionalBound * (A.card : ℝ) ^ 2) * ((A.card : ℝ) * pairBound) := by
      rw [hcount]
      have hcardNonneg : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hE (mul_nonneg hcardNonneg hp)
      exact add_le_add le_rfl hmul
    _ = _ := by ring

end CubicC49C56
