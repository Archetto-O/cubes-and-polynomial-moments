import Mathlib

/- Verification status: Lean compilation confirmed by the user.
   This is the tangent-space step of C54. The construction of the log cotangent
   sequence and its vanishing on the generic curve are separate. -/

namespace CubicC49C56

/-- A contraction of a pulled-back nondegenerate form can vanish against every
source tangent vector only if the image of the contracted vector is zero. -/
theorem tangentImage_eq_zero_of_vanishing_contraction
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (df : V →ₗ[K] W) (hsurj : Function.Surjective df) (form : W → W → K)
    (hnondeg : ∀ y : W, (∀ z : W, form y z = 0) → y = 0) (v : V)
    (hvanish : ∀ u : V, form (df v) (df u) = 0) : df v = 0 := by
  apply hnondeg
  intro z
  obtain ⟨u, rfl⟩ := hsurj z
  exact hvanish u

/-- The two-form on the target tangent plane in an ordered basis. -/
def tangentArea {K : Type*} [Field K] (a : K) (v w : Fin 2 → K) : K :=
  a * (v 0 * w 1 - v 1 * w 0)

theorem tangentArea_left_nondegenerate {K : Type*} [Field K] (a : K) (ha : a ≠ 0)
    (v : Fin 2 → K) (h : ∀ w, tangentArea a v w = 0) : v = 0 := by
  have h₀ : a * v 0 = 0 := by simpa [tangentArea] using (h ![0, 1])
  have h₁ : a * (-v 1) = 0 := by simpa [tangentArea] using (h ![1, 0])
  have hv₀ : v 0 = 0 := (mul_eq_zero.mp h₀).resolve_left ha
  have hv₁ : v 1 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left ha)
  funext i
  fin_cases i
  · exact hv₀
  · exact hv₁

/-- A surjective differential to the tangent plane cannot pull the area form back
to a form that kills every vertical vector if one vertical vector has nonzero image. -/
theorem not_vertical_contraction_zero
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (df : V →ₗ[K] (Fin 2 → K)) (hsurj : Function.Surjective df)
    (vertical : Submodule K V) (a : K) (ha : a ≠ 0)
    (hvertical : ∃ v ∈ vertical, df v ≠ 0) :
    ¬ ∀ v ∈ vertical, ∀ u : V, tangentArea a (df v) (df u) = 0 := by
  intro hzero
  obtain ⟨v, hv, hvnz⟩ := hvertical
  exact hvnz (tangentImage_eq_zero_of_vanishing_contraction df hsurj (tangentArea a)
    (tangentArea_left_nondegenerate a ha) v (hzero v hv))

end CubicC49C56
