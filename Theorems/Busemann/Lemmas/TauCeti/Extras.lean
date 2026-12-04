/-
Ported (selected lemmas only) from TauCeti (https://github.com/TauCetiProject/TauCeti),
commit 15a322d8e1ac9657578c0abc731ce496cae099d1. TauCeti is licensed under Apache-2.0
(Copyright (c) 2026 The Tau Ceti contributors); this is a derivative work under the same license,
adapted to Lean v4.36.0 / Mathlib fc4f59e.

Sources (the `TauCeti.lintegral_eq_lintegral_meas_ofReal_lt` lemma is new, see its docstring):
* `ENNReal.inv_mul_rpow_mul_inv_mul_rpow`, `ENNReal.min_le_rpow_one_sub_mul_rpow`:
  `TauCeti/Analysis/SpecialFunctions/Pow/NNReal.lean`
* `ENNReal.geom_mean_le_arith_mean2_weighted_ofReal`: `TauCeti/Analysis/MeanInequalities.lean`
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Layercake

open MeasureTheory Set
open scoped ENNReal

namespace ENNReal

/-- Scaling the factors of `a ^ p * b ^ q` by `F⁻¹` and `G⁻¹` scales it by `(F ^ p * G ^ q)⁻¹`,
for finite `F` and `G` and nonnegative exponents. -/
theorem inv_mul_rpow_mul_inv_mul_rpow {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {F G : ℝ≥0∞} (hF : F ≠ ∞) (hG : G ≠ ∞) (a b : ℝ≥0∞) :
    (F⁻¹ * a) ^ p * (G⁻¹ * b) ^ q = (F ^ p * G ^ q)⁻¹ * (a ^ p * b ^ q) := by
  rw [mul_rpow_of_nonneg _ _ hp, mul_rpow_of_nonneg _ _ hq, inv_rpow, inv_rpow,
    ENNReal.mul_inv (.inr (rpow_ne_top_of_nonneg hq hG)) (.inl (rpow_ne_top_of_nonneg hp hF))]
  ring

/-- For `p ∈ [0, 1]`, the weighted geometric mean `x ^ (1 - p) * y ^ p` dominates `min x y`. -/
theorem min_le_rpow_one_sub_mul_rpow (x y : ℝ≥0∞) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    min x y ≤ x ^ (1 - p) * y ^ p :=
  calc min x y = min x y ^ (1 - p) * min x y ^ p := by
        rw [← rpow_add_of_nonneg _ _ (sub_nonneg.2 hp₁) hp₀, sub_add_cancel, rpow_one]
    _ ≤ x ^ (1 - p) * y ^ p := mul_le_mul' (rpow_le_rpow (min_le_left _ _) (sub_nonneg.2 hp₁))
        (rpow_le_rpow (min_le_right _ _) hp₀)

/-- The weighted AM-GM inequality in `ℝ≥0∞` for the real weights `1 - θ` and `θ`:
`a ^ (1 - θ) * b ^ θ ≤ ofReal (1 - θ) * a + ofReal θ * b` for `0 ≤ θ ≤ 1`. -/
theorem geom_mean_le_arith_mean2_weighted_ofReal {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (a b : ℝ≥0∞) : a ^ (1 - θ) * b ^ θ ≤ ENNReal.ofReal (1 - θ) * a + ENNReal.ofReal θ * b := by
  have h := geom_mean_le_arith_mean2_weighted (1 - θ).toNNReal θ.toNNReal a b <| by
    rw [← Real.toNNReal_add (sub_nonneg.2 hθ₁) hθ₀, sub_add_cancel, Real.toNNReal_one]
  rwa [Real.coe_toNNReal _ (sub_nonneg.2 hθ₁), Real.coe_toNNReal _ hθ₀] at h

end ENNReal

namespace TauCeti

variable {β : Type*} [MeasurableSpace β]

/-- **Layer cake formula** in `ℝ≥0∞` at exponent one: `∫⁻ u ∂ν = ∫⁻ t in (0, ∞), ν {u > ofReal t}`.
(Written for this repo (Euler, TuriMath) as the `p = 1` case of TauCeti's
`TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul`, whose general-`p` proof depends on
a Mathlib version newer than our pin.) -/
theorem lintegral_eq_lintegral_meas_ofReal_lt (ν : Measure β) {u : β → ℝ≥0∞}
    (hu : AEMeasurable u ν) :
    ∫⁻ y, u y ∂ν = ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < u y} := by
  rcases eq_or_ne (ν {y | u y = ∞}) 0 with hnull | hnull
  · have hfin : ∀ᵐ y ∂ν, u y ≠ ∞ := by rw [ae_iff]; simpa using hnull
    have hg : AEMeasurable (fun y => (u y).toReal) ν := hu.ennreal_toReal
    have hnn : 0 ≤ᵐ[ν] fun y => (u y).toReal := .of_forall fun _ => ENNReal.toReal_nonneg
    have hL : ∫⁻ y, u y ∂ν = ∫⁻ y, ENNReal.ofReal ((u y).toReal) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfin] with y hy
      rw [ENNReal.ofReal_toReal hy]
    rw [hL, lintegral_eq_lintegral_meas_lt ν hnn hg]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    refine measure_congr ?_
    filter_upwards [hfin] with y hy
    exact (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) hy).symm
  · have hL : ∫⁻ y, u y ∂ν = ∞ :=
      lintegral_eq_top_of_measure_eq_top_ne_zero hu hnull
    have hsub : ∀ {t : ℝ}, {y | u y = ∞} ⊆ {y | ENNReal.ofReal t < u y} := by
      intro t y (hy : u y = ∞)
      rw [Set.mem_ofPred_eq, hy]
      exact ENNReal.ofReal_lt_top
    have hR : ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < u y} = ∞ := by
      refine top_le_iff.1 ?_
      calc (∞ : ℝ≥0∞) = ν {y | u y = ∞} * volume (Ioi (0 : ℝ)) := by
            rw [Real.volume_Ioi, ENNReal.mul_top hnull]
        _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | u y = ∞} := by simp
        _ ≤ _ := lintegral_mono fun t => measure_mono hsub
    rw [hL, hR]

end TauCeti
