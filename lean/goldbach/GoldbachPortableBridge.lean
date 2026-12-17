import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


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

private def mixedPairs {α : Type*} (S : Finset α) (f g : α → ℤ) : Finset (α × α) :=
  (S ×ˢ S).filter (fun z => f z.1 = g z.2)

private theorem mixedPairs_card_eq_sum {α : Type*} (S : Finset α) (f g : α → ℤ)
    (T : Finset ℤ) (hf : ∀ x ∈ S, f x ∈ T) :
    (mixedPairs S f g).card = ∑ t ∈ T, (fiber S f t).card * (fiber S g t).card := by
  have hmap : Set.MapsTo (fun z : α × α => f z.1) (↑(mixedPairs S f g)) (↑T) := by
    intro z hz
    change z ∈ mixedPairs S f g at hz
    simp only [mixedPairs, mem_filter, mem_product] at hz
    exact hf z.1 hz.1.1
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have hslice : (mixedPairs S f g).filter (fun z => f z.1 = t) =
      fiber S f t ×ˢ fiber S g t := by
    ext z
    simp only [mixedPairs, fiber, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, hfg⟩, ht⟩
      exact ⟨⟨h₁, ht⟩, ⟨h₂, hfg.symm.trans ht⟩⟩
    · rintro ⟨⟨h₁, ht₁⟩, ⟨h₂, ht₂⟩⟩
      exact ⟨⟨⟨h₁, h₂⟩, ht₁.trans ht₂.symm⟩, ht₁⟩
  rw [hslice, Finset.card_product]

private theorem twice_mixedPairs_card_le {α : Type*} (S : Finset α) (f g : α → ℤ) :
    2 * (mixedPairs S f g).card ≤ (mixedPairs S f f).card + (mixedPairs S g g).card := by
  let T := S.image f ∪ S.image g
  have hf : ∀ x ∈ S, f x ∈ T :=
    fun x hx => mem_union.mpr (Or.inl (mem_image_of_mem f hx))
  have hg : ∀ x ∈ S, g x ∈ T :=
    fun x hx => mem_union.mpr (Or.inr (mem_image_of_mem g hx))
  rw [mixedPairs_card_eq_sum S f g T hf, mixedPairs_card_eq_sum S f f T hf,
    mixedPairs_card_eq_sum S g g T hg, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  let a := (fiber S f t).card
  let b := (fiber S g t).card
  change 2 * (a * b) ≤ a * a + b * b
  have h : 2 * ((a : ℤ) * (b : ℤ)) ≤ (a : ℤ) * (a : ℤ) + (b : ℤ) * (b : ℤ) := by
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  exact_mod_cast h

private theorem mixedPairs_shift_self {α : Type*} (S : Finset α) (w : α → ℤ) (a : ℤ) :
    mixedPairs S (fun x => a + w x) (fun x => a + w x) = equalValuePairs S S w := by
  ext z
  simp only [mixedPairs, equalValuePairs, mem_filter]
  constructor
  · rintro ⟨hz, heq⟩
    exact ⟨hz, add_left_cancel heq⟩
  · rintro ⟨hz, heq⟩
    exact ⟨hz, congrArg (fun r => a + r) heq⟩

private theorem card_mixedPairs_shifts_le {α : Type*} (S : Finset α) (w : α → ℤ) (a b : ℤ) :
    (mixedPairs S (fun x => a + w x) (fun x => b + w x)).card ≤
      (equalValuePairs S S w).card := by
  have h := twice_mixedPairs_card_le S (fun x => a + w x) (fun x => b + w x)
  rw [mixedPairs_shift_self S w a, mixedPairs_shift_self S w b] at h
  omega

/-- Adjoining a coordinate on each side costs at most the square of the support size. -/
theorem energy_succ_le (P : Polynomial ℤ) (A : Finset ℕ) (n : ℕ) :
    energy P A (n + 1) ≤ A.card ^ 2 * energy P A n := by
  let heads := A ×ˢ A
  let tails (a : ℕ × ℕ) := mixedPairs (tuples A n)
    (fun v => P.eval (a.1 : ℤ) + tupleSum P v)
    (fun v => P.eval (a.2 : ℤ) + tupleSum P v)
  let encode (z : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)) :
      Σ _ : ℕ × ℕ, (Fin n → ℕ) × (Fin n → ℕ) :=
    ⟨(z.1 0, z.2 0), (fun i => z.1 i.succ, fun i => z.2 i.succ)⟩
  have hencode :
      (equalValuePairs (tuples A (n + 1)) (tuples A (n + 1)) (tupleSum P)).card ≤
        (heads.sigma tails).card := by
    refine Finset.card_le_card_of_injOn encode ?_ ?_
    · intro z hz
      change z ∈ equalValuePairs (tuples A (n + 1)) (tuples A (n + 1)) (tupleSum P) at hz
      simp only [equalValuePairs, mem_filter, mem_product] at hz
      obtain ⟨⟨h₁, h₂⟩, hsum⟩ := hz
      have h₁A : ∀ i, z.1 i ∈ A := Fintype.mem_piFinset.mp h₁
      have h₂A : ∀ i, z.2 i ∈ A := Fintype.mem_piFinset.mp h₂
      change encode z ∈ heads.sigma tails
      refine mem_sigma.mpr ⟨mem_product.mpr ⟨h₁A 0, h₂A 0⟩, ?_⟩
      change ((fun i : Fin n => z.1 i.succ), (fun i : Fin n => z.2 i.succ)) ∈
        tails (z.1 0, z.2 0)
      simp only [tails, mixedPairs, mem_filter, mem_product]
      refine ⟨⟨Fintype.mem_piFinset.mpr (fun i => h₁A i.succ),
        Fintype.mem_piFinset.mpr (fun i => h₂A i.succ)⟩, ?_⟩
      simpa only [tupleSum, Fin.sum_univ_succ] using hsum
    · intro z _ y _ h
      apply Prod.ext
      · funext i
        refine Fin.cases (motive := fun j => z.1 j = y.1 j) ?_ ?_ i
        · exact congrArg (fun q => q.1.1) h
        · exact fun j => congrArg (fun q => q.2.1 j) h
      · funext i
        refine Fin.cases (motive := fun j => z.2 j = y.2 j) ?_ ?_ i
        · exact congrArg (fun q => q.1.2) h
        · exact fun j => congrArg (fun q => q.2.2 j) h
  calc
    _ ≤ (heads.sigma tails).card := hencode
    _ = ∑ a ∈ heads, (tails a).card := by rw [Finset.card_sigma]
    _ ≤ ∑ _a ∈ heads, energy P A n := by
      apply Finset.sum_le_sum
      intro a _
      exact card_mixedPairs_shifts_le (tuples A n) (tupleSum P)
        (P.eval (a.1 : ℤ)) (P.eval (a.2 : ℤ))
    _ = _ := by simp only [Finset.sum_const, Nat.nsmul_eq_mul, heads, card_product, pow_two]


theorem energy_eq_subtype (P : Polynomial ℤ) (A : Finset ℕ) (n : ℕ) :
    energy P A n = ((Finset.univ : Finset ((Fin n → ↥A) × (Fin n → ↥A))).filter
      (fun z => (∑ i, P.eval ((z.1 i : ℕ) : ℤ)) = ∑ i, P.eval ((z.2 i : ℕ) : ℤ))).card := by
  classical
  symm
  let f (z : (Fin n → ↥A) × (Fin n → ↥A)) : (Fin n → ℕ) × (Fin n → ℕ) :=
    (fun i => z.1 i, fun i => z.2 i)
  unfold energy
  refine Finset.card_bij (fun z _ => f z) ?_ ?_ ?_
  · intro z hz
    have he := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr (fun i => (z.1 i).property),
       Fintype.mem_piFinset.mpr (fun i => (z.2 i).property)⟩, he⟩
  · intro z _ w _ h
    exact Prod.ext (funext fun i => Subtype.ext (congrArg (fun q => q.1 i) h))
      (funext fun i => Subtype.ext (congrArg (fun q => q.2 i) h))
  · intro z hz
    have h := Finset.mem_filter.mp hz
    have hm := Finset.mem_product.mp h.1
    let q : (Fin n → ↥A) × (Fin n → ↥A) :=
      (fun i => ⟨z.1 i, Fintype.mem_piFinset.mp hm.1 i⟩,
       fun i => ⟨z.2 i, Fintype.mem_piFinset.mp hm.2 i⟩)
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, rfl⟩

/-- Same type as the existing Goldbach six-moment theorem. -/
def OfficialSixMomentType : Prop :=
  ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      let weight := fun x : Fin 3 → ↥A => ∑ j : Fin 3, P.eval ((x j : ℕ) : ℤ)
      (((Finset.univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
        (fun z => weight z.1 = weight z.2)).card : ℝ) ≤
          C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3

/-- Mathematical statement in the local proof notes, not a server-fetched frozen statement. -/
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

/-- Reduce the local target to the published Goldbach six-moment bound. -/
theorem cubicCrossDisjoint_of_sixMoment (hbound : OfficialSixMomentType) :
    CubicCrossDisjointTarget := by
  classical
  unfold CubicCrossDisjointTarget
  intro P hP ε hε _
  obtain ⟨C, hpos, hC⟩ :=
    hbound P (by omega) ε hε
  refine ⟨C, hpos, ?_⟩
  intro M hM A hA _ X w C₄
  have hsub : C₄ ⊆ (X.product X).filter (fun q => w q.1 = w q.2) := by
    intro z hz
    simp only [C₄, mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.1⟩
  have hcount : ((X.product X).filter (fun q => w q.1 = w q.2)).card = energy P A 4 := rfl
  have hC₄ : C₄.card ≤ energy P A 4 := (Finset.card_le_card hsub).trans_eq hcount
  have h₈ : energy P A 4 ≤ A.card ^ 2 * energy P A 3 := energy_succ_le P A 3
  have h₈R : (energy P A 4 : ℝ) ≤ (A.card : ℝ) ^ 2 * (energy P A 3 : ℝ) := by
    exact_mod_cast h₈
  calc
    _ ≤ (C₄.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    _ ≤ (energy P A 4 : ℝ) := Nat.cast_le.mpr hC₄
    _ ≤ (A.card : ℝ) ^ 2 * (energy P A 3 : ℝ) := h₈R
    _ ≤ (A.card : ℝ) ^ 2 * (C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (show (energy P A 3 : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ)^3 by
        rw [energy_eq_subtype]; exact hC M hM A hA) (by positivity)
    _ = _ := by ring

end CubicC49C56

#print axioms CubicC49C56.cubicCrossDisjoint_of_sixMoment

example (h : (by
  classical
  exact ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
    let weight := fun x : Fin 3 → (↥A) => ∑ j : Fin 3, P.eval ((x j : ℕ) : ℤ)
    (((Finset.univ : Finset ((Fin 3 → (↥A)) × (Fin 3 → (↥A)))).filter (fun z => weight z.1 = weight z.2)).card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^3)) : CubicC49C56.CubicCrossDisjointTarget :=
  CubicC49C56.cubicCrossDisjoint_of_sixMoment h
