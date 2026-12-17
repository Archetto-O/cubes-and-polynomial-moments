import OAI.NumberTheory.Vojta.Statements
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith

/-!
# 三次多项式稀疏支撑札记：截断 Vojta 的调用范围

自 openai/math 的 lean/ 目录使用；锁定提交
d8a83e95f2784780115951f4e26343f0de305676，Lean 4.34.1。

本文件只用上游的正式定义，以 V : TruncatedHeightInequality 为显式参数。
配套文件 CubicVojta.lean 用上游真实证明消去该参数。
(2.1) 在一个固定的光滑适当整簇上使用。到 (3.9) 的推导中，
代入 X = Ỹ、D = E'、A = Aₘ；LΔ 不加入边界。曲面族与曲线族各自
固定一次数据。不要求例外集和常数对不同总空间、不同 m 一致。

(3.9) 只证明已有高度、判别式与截断计数上界时的推论；
没有构造几何实例或证明 Fujino 消没与下游的矩估计。
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
open scoped Classical

namespace CubicVojta

-- 与上游 Main.lean 的定理声明保持相同的局部实例选择。
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

/-- (2.1) 的判别式项：绝对对数根判别式，不是相对判别式。 -/
theorem discriminant_eq (F : Type) [Field F] [NumberField F] :
    normalizedLogDiscriminant F =
      Real.log |NumberField.discr F| / Module.finrank ℚ F := rfl

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}

/-- (2.1) 的计数项：Hit 为真假条件，每个命中的素位只计一次。 -/
theorem count_eq (M : CountingModel π) (D : X.IdealSheafData)
    (x : AlgPt π) (P : FieldOfDefinition x) :
    count M D.support P.desc =
      (∑ᶠ w, if Hit M D.support P.desc w then logAbsoluteNorm w else 0) /
        Module.finrank ℚ P.F := rfl

/-- (3.2) 的绝对次数界蕴含调用 Theorem A 所需的相对次数界。 -/
theorem relative_degree_le {x : AlgPt π} (P : FieldOfDefinition x) {D₀ : ℕ}
    (h : Module.finrank ℚ P.F ≤ D₀) :
    Module.finrank K P.F ≤ D₀ :=
  (Module.finrank_top_le_finrank_of_isScalarTower ℚ K P.F).trans h

/-- (2.1) 采用正有理容差的版本。先固定例外集，再任取两种 Weil 高度，
随后固定常数，最后才量化所有点及其最小点域。 -/
def Bound21 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ρ : ℚ) (_ : 0 < ρ),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (hKD hAm : AlgPt π → ℝ), Weil (logCanonicalBundle π D) hKD → Weil A hAm →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          hKD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc +
            (ρ : ℝ) * hAm x + C

theorem section_2_1_of (V : TruncatedHeightInequality) : Bound21 := by
  intro K _ _ X π _ _ _ D hD A hA hbig M r hr ρ hρ
  exact V X π D hD A hA hbig M r hr (ρ : ℝ) (Rat.cast_pos.mpr hρ)

/-- (3.9) 的实数运算。t = log Mⱼ；G、N、H 分别界定除子关系、截断计数、
甚丰沛高度的加性误差。hgeom 已把 W 支集外的高度下界计入 G。 -/
theorem combine_bounds
    {b c C₀ Cₘ ρ G N H C t hΔ hB hKD hAm d n : ℝ}
    (hb : 0 ≤ b) (hρ : 0 < ρ)
    (hvojta : hKD ≤ d + n + ρ * hAm + C)
    (hgeom : (c - 1) * hΔ ≤ hKD + (b + 1) * hB + G)
    (hbase : hB ≤ C₀ * t) (hdisc : d ≤ C₀ * t)
    (hcount : n ≤ C₀ * t + N) (hheight : hAm ≤ Cₘ * t + H) :
    (c - 1) * hΔ ≤ ((b + 3) * C₀ + ρ * Cₘ) * t + (C + G + N + ρ * H) := by
  have hb' : 0 ≤ b + 1 := add_nonneg hb zero_le_one
  linarith only [hvojta, hgeom, hdisc, hcount,
    mul_le_mul_of_nonneg_left hbase hb', mul_le_mul_of_nonneg_left hheight hρ.le]

/-- 札记 (3.9)：先固定模型、次数界、容差、高度与误差常数，然后得到
对各 j 及各提升点统一的 Z 与 B。这里 Z 是 Vojta 例外集，未并入 W 的支集；
来自 (3.6) 的不等式须由调用方在 W 支集外提供。 -/
def Bound39 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (D₀ : ℕ) (_ : 1 ≤ D₀) (ρ : ℚ) (_ : 0 < ρ)
    (hKD hAm : AlgPt π → ℝ) (_ : Weil (logCanonicalBundle π D) hKD) (_ : Weil A hAm)
    (b c C₀ Cₘ G N H : ℝ) (_ : 0 ≤ b),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∃ B : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
        supp x.val ∉ Z → Module.finrank ℚ P.F ≤ D₀ →
        ∀ t hΔ hB : ℝ,
          (c - 1) * hΔ ≤ hKD x + (b + 1) * hB + G →
          hB ≤ C₀ * t → normalizedLogDiscriminant P.F ≤ C₀ * t →
          count M D.support P.desc ≤ C₀ * t + N → hAm x ≤ Cₘ * t + H →
          (c - 1) * hΔ ≤ ((b + 3) * C₀ + (ρ : ℝ) * Cₘ) * t + B

theorem section_3_9_of (V : TruncatedHeightInequality) : Bound39 := by
  intro K _ _ X π _ _ _ D hD A hA hbig M D₀ hD₀ ρ hρ hKD hAm wKD wAm b c C₀ Cₘ G N H hb
  obtain ⟨Z, hclosed, hproper, hsub, hv⟩ :=
    section_2_1_of V X π D hD A hA hbig M D₀ hD₀ ρ hρ
  obtain ⟨C, hC⟩ := hv hKD hAm wKD wAm
  refine ⟨Z, hclosed, hproper, hsub, C + G + N + (ρ : ℝ) * H, ?_⟩
  intro x P hx hdeg t hΔ hB hg hbase hd hn hh
  have hρ' : 0 < (ρ : ℝ) := Rat.cast_pos.mpr hρ
  exact combine_bounds hb hρ' (hC x P hx (relative_degree_le P hdeg)) hg hbase hd hn hh

end CubicVojta

#print axioms CubicVojta.discriminant_eq
#print axioms CubicVojta.count_eq
#print axioms CubicVojta.relative_degree_le
#print axioms CubicVojta.section_2_1_of
#print axioms CubicVojta.combine_bounds
#print axioms CubicVojta.section_3_9_of
