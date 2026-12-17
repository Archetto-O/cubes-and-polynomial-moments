import Mathlib

/- Verification status: Lean compilation confirmed by the user.
   This file proves the product-evaluation step in C51.5 and C52. The geometric
   construction and nonvanishing of the specialized coefficient array are separate. -/

open scoped BigOperators

namespace CubicC49C56

/-- If evaluations in one slot detect every coefficient, evaluations on the
entire Cartesian power detect every coefficient of the corresponding product. -/
theorem productEvaluation_coeff_eq_zero {K X I : Type*} [CommSemiring K] [Fintype I]
    (φ : I → X → K)
    (hφ : ∀ d : I → K, (∀ x, ∑ i, d i * φ i x = 0) → ∀ i, d i = 0) :
    ∀ (m : ℕ) (c : (Fin m → I) → K),
      (∀ x : Fin m → X, ∑ a, c a * ∏ j, φ (a j) (x j) = 0) →
      ∀ a, c a = 0 := by
  classical
  intro m
  induction m with
  | zero =>
      intro c hc a
      let x : Fin 0 → X := Fin.elim0
      have hsum : (∑ b : Fin 0 → I, c b) = c a := by
        apply Finset.sum_eq_single a
        · intro b _ hba
          have h : b = a := by
            funext j
            exact Fin.elim0 j
          exact (hba h).elim
        · intro ha
          exact (ha (Finset.mem_univ a)).elim
      simpa only [Fin.prod_univ_zero, mul_one, hsum] using (hc x)
  | succ m ih =>
      intro c hc a
      have hsplit (x : X) (y : Fin m → X) :
          (∑ r : Fin (m + 1) → I, c r *
            ∏ j, φ (r j) (Fin.cons (α := fun _ : Fin (m + 1) => X) x y j)) =
            ∑ i : I, (∑ v : Fin m → I, c (Fin.cons i v) * ∏ j, φ (v j) (y j)) * φ i x := by
        let f (r : Fin (m + 1) → I) := c r *
          ∏ j, φ (r j) (Fin.cons (α := fun _ : Fin (m + 1) => X) x y j)
        change (∑ r, f r) = _
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => I)) f, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        change c (Fin.cons i v) *
          (∏ j, φ (Fin.cons (α := fun _ : Fin (m + 1) => I) i v j)
            (Fin.cons (α := fun _ : Fin (m + 1) => X) x y j)) = _
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        ac_rfl
      have htail (i : I) (y : Fin m → X) :
          ∑ v : Fin m → I, c (Fin.cons i v) * ∏ j, φ (v j) (y j) = 0 := by
        refine hφ (fun i => ∑ v : Fin m → I, c (Fin.cons i v) * ∏ j, φ (v j) (y j)) ?_ i
        intro x
        rw [← hsplit x y]
        exact hc (Fin.cons (α := fun _ : Fin (m + 1) => X) x y)
      have ha := ih (fun v => c (Fin.cons (a 0) v)) (htail (a 0)) (Fin.tail a)
      simpa only [Fin.cons_self_tail] using ha

/-- If a nonzero coefficient array gives an identity on the Cartesian power,
there is already a nonzero one-slot coefficient vector giving an identity. -/
theorem exists_singleEvaluation_relation {K X I : Type*} [CommSemiring K] [Fintype I]
    (φ : I → X → K) (m : ℕ) (c : (Fin m → I) → K) (hnz : ∃ a, c a ≠ 0)
    (hc : ∀ x : Fin m → X, ∑ a, c a * ∏ j, φ (a j) (x j) = 0) :
    ∃ d : I → K, (∃ i, d i ≠ 0) ∧ ∀ x, ∑ i, d i * φ i x = 0 := by
  classical
  by_contra hno
  have hφ (d : I → K) (hd : ∀ x, ∑ i, d i * φ i x = 0) (i : I) : d i = 0 := by
    by_contra hi
    exact hno ⟨d, ⟨i, hi⟩, hd⟩
  obtain ⟨a, ha⟩ := hnz
  exact ha (productEvaluation_coeff_eq_zero φ hφ m c hc a)

end CubicC49C56
