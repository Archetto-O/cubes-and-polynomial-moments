import Conjectures.Goldbach.PolynomialEighthMomentSupport.Counting

open scoped BigOperators
open Finset

namespace GoldbachCubicShortBridge

/-- The cross-disjoint cubic counting statement used in the local research notes. -/
def CubicCrossDisjointTarget : Prop := by
  classical
  exact ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc (1 : ℕ) M,
        (M : ℝ) ^ ε < (A.card : ℝ) ^ (3 : ℕ) →
        let X := Fintype.piFinset (fun _ : Fin 4 => A)
        let w : (Fin 4 → ℕ) → ℤ := fun u => ∑ i : Fin 4, Polynomial.eval (u i : ℤ) P
        let C₄ := (X.product X).filter (fun q => w q.1 = w q.2 ∧
          ∀ σ : Equiv.Perm (Fin 4), q.2 ≠ q.1 ∘ (⇑σ : Fin 4 → Fin 4))
        ((C₄.filter (fun q => ∀ i j : Fin 4, q.1 i ≠ q.2 j)).card : ℝ) ≤
          C * (M : ℝ) ^ ε * (A.card : ℝ) ^ (5 : ℕ)

theorem cubicCrossDisjoint : CubicCrossDisjointTarget := by
  classical
  unfold CubicCrossDisjointTarget
  intro P hP ε hε _
  obtain ⟨C, hC, hb⟩ := Conjectures.Goldbach.PolynomialTripleCollisions P (by omega) ε hε
  refine ⟨C, hC, ?_⟩
  intro M hM A hA _ X w C₄
  let f : ℕ → ℤ := fun a => P.eval (a : ℤ)
  have h₈ := EightMomentBridge.eighth_of_triples A f (C * (M : ℝ) ^ ε) (hb M hM A hA)
  have hFull : (((X.product X).filter (fun q => w q.1 = w q.2)).card : ℝ) ≤
      C * (M : ℝ) ^ ε * (A.card : ℝ) ^ (5 : ℕ) :=
    (EightMomentBridge.even_moment_eq_collisions A f 4).symm.le.trans h₈
  have hSub : C₄ ⊆ (X.product X).filter (fun q => w q.1 = w q.2) := by
    intro q hq
    simp only [C₄, mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1⟩
  exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
    ((Nat.cast_le.mpr (Finset.card_le_card hSub)).trans hFull)

end GoldbachCubicShortBridge
