/-
Ported from TauCeti (https://github.com/TauCetiProject/TauCeti), file `TauCeti/MeasureTheory/Measure/Lebesgue/BrunnMinkowski/Basic.lean`,
commit 15a322d8e1ac9657578c0abc731ce496cae099d1. TauCeti is licensed under Apache-2.0
(Copyright (c) 2026 The Tau Ceti contributors); this port is a derivative work under the same
license, adapted to Lean v4.36.0 / Mathlib fc4f59e (module system and `public` removed,
imports redirected).
-/


import Theorems.Busemann.Lemmas.TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import Theorems.Busemann.Lemmas.TauCeti.MeasureTheory.Measure.Support
import Theorems.Busemann.Lemmas.TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Real
import Theorems.Busemann.Lemmas.TauCeti.Extras
import Mathlib.MeasureTheory.Measure.Real

/-!
# Brunn–Minkowski in finite-dimensional Euclidean spaces

The Brunn–Minkowski inequality bounds the outer volume of a Minkowski sum from below
by the sum of the dimension roots of the input volumes. Only the second set is required to be
Lebesgue-measurable: the first set and the sum have their outer volumes. Nonemptiness is
retained even when an input has zero volume.

For two Lebesgue-measurable sets the multiplicative form follows from Prékopa–Leindler applied
to indicators. For an arbitrary set `A` and a compact set `K`, outer regularity gives an open set
`U ⊇ (1 - θ) • A + θ • K` of almost minimal volume; the open set of points `x` with
`(1 - θ) • x + θ • K ⊆ U` contains `A`, so the measurable case applies to it. Inner regularity
of a measurable subset with the same volume then extends this to a Lebesgue-measurable second set,
as in the one-dimensional `TauCeti.Real.volume_add_volume_le_of_nullMeasurableSet`.

The multiplicative formulation bounds the volume of a convex combination by a weighted
geometric mean of volumes. The additive formulation bounds its dimension root by a
weighted sum of dimension roots, for arbitrary nonnegative coefficients. Real-valued
versions assume finite outer volume of the weighted sum. These inequalities support
convex isoperimetric estimates and concavity of outer parallel volumes.

If the `r`-neighbourhood of a set `G` lies in a set `F` of finite volume, Brunn–Minkowski
bounds the volume of `F \ G` from below by `n |G|^(1 - 1/n) ω_n^(1/n) r`, where
`ω_n = volume (ball 0 1)` (`TauCeti.finrank_mul_rpow_pow_mul_le_volume_real_sub`). This is the
shell estimate behind the isoperimetric inequality. The isoperimetric constant
`n^n ω_n |s|^(n-1)` is the `n`-th power of `n ω_n^(1/n) |s|^(1 - 1/n)`
(`TauCeti.finrank_pow_mul_volume_ball_mul_volume_pow_eq_ofReal`).

## References

* R. J. Gardner, *The Brunn–Minkowski inequality*, Bull. Amer. Math. Soc. **39** (2002),
  355–405, for the deduction from Prékopa–Leindler by indicators and rescaling.
-/


open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The multiplicative Brunn–Minkowski inequality for two Lebesgue-measurable sets, deduced from
Prékopa–Leindler applied to indicators. -/
private theorem volume_rpow_mul_volume_rpow_le_of_nullMeasurableSet {A B : Set E}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    volume A ^ (1 - θ) * volume B ^ θ ≤ volume ((1 - θ) • A + θ • B) := by
  obtain ⟨K, hKA, hK, hKv⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨L, hLB, hL, hLv⟩ := hB.exists_measurable_subset_ae_eq
  let S := toMeasurable volume ((1 - θ) • A + θ • B)
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hPL : (volume : Measure E).HasPrekopaLeindler θ := hasPrekopaLeindler_volume E hθ₀.le hθ₁.le
  rw [Measure.hasPrekopaLeindler_def] at hPL
  have key := hPL (f := K.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (g := L.indicator (fun _ ↦ (1 : ℝ≥0∞))) (h := S.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (measurable_const.indicator hK) (measurable_const.indicator hL)
    (measurable_const.indicator hS)
    (fun x y ↦ by
      by_cases hx : x ∈ K
      · by_cases hy : y ∈ L
        · have hz : (1 - θ) • x + θ • y ∈ S :=
            subset_toMeasurable volume _ (add_mem_add (smul_mem_smul_set (hKA hx))
              (smul_mem_smul_set (hLB hy)))
          simp [hx, hy, hz]
        · simp [hy, ENNReal.zero_rpow_of_pos hθ₀]
      · simp [hx, ENNReal.zero_rpow_of_pos (sub_pos.2 hθ₁)])
  simpa only [lintegral_indicator_const hK, lintegral_indicator_const hL,
    lintegral_indicator_const hS, one_mul, measure_congr hKv, measure_congr hLv,
    S, measure_toMeasurable] using key

/-- The multiplicative Brunn–Minkowski inequality for an arbitrary set `A` and a
Lebesgue-measurable set `B`, with outer volume for `A` and for the weighted sum. The weight is
strictly between zero and one; input volumes may be zero or infinite. -/
theorem volume_rpow_mul_volume_rpow_le {A B : Set E} (hB : NullMeasurableSet B volume)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    volume A ^ (1 - θ) * volume B ^ θ ≤ volume ((1 - θ) • A + θ • B) := by
  -- For compact `K`, an open set `U ⊇ (1 - θ) • A + θ • K` of almost minimal volume contains
  -- `(1 - θ) • V + θ • K` for an open set `V ⊇ A`.
  have hcpt {K : Set E} (hK : IsCompact K) :
      volume A ^ (1 - θ) * volume K ^ θ ≤ volume ((1 - θ) • A + θ • K) := by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    obtain ⟨U, hAKU, hU, hUr⟩ := ((1 - θ) • A + θ • K).exists_isOpen_lt_of_lt r hr
    obtain ⟨W, hW, hAW, hWKU⟩ := (hK.smul θ).exists_isOpen_superset_add_subset hU hAKU
    -- Pull the open set `W ⊇ (1 - θ) • A` back along the dilation by `1 - θ`.
    let V := (fun x : E ↦ (1 - θ) • x) ⁻¹' W
    have hV : IsOpen V := hW.preimage (continuous_const_smul _)
    have hAV : A ⊆ V := fun x hx ↦ hAW (smul_mem_smul_set hx)
    have hVKU : (1 - θ) • V + θ • K ⊆ U :=
      (add_subset_add_right (smul_set_subset_iff.2 fun _ hv ↦ hv)).trans hWKU
    calc volume A ^ (1 - θ) * volume K ^ θ ≤ volume V ^ (1 - θ) * volume K ^ θ := by gcongr
      _ ≤ volume ((1 - θ) • V + θ • K) :=
          volume_rpow_mul_volume_rpow_le_of_nullMeasurableSet hV.measurableSet.nullMeasurableSet
            hK.measurableSet.nullMeasurableSet hθ₀ hθ₁
      _ ≤ r := (measure_mono hVKU).trans hUr.le
  -- Inner regularity of a measurable representative of `B` reduces to the compact case.
  obtain ⟨L, hLB, hLm, hL⟩ := hB.exists_measurable_subset_ae_eq
  rw [← measure_congr hL, hLm.measure_eq_iSup_isCompact]
  simp_rw [iSup_and', ENNReal.iSup_rpow_of_pos hθ₀, ENNReal.mul_iSup]
  exact iSup₂_le fun K ⟨hKL, hKc⟩ ↦ (hcpt hKc).trans (measure_mono
    (add_subset_add_left (smul_set_mono (hKL.trans hLB))))

/-- The additive lower bound in terms of positive dimension roots of the input volumes. -/
private theorem volume_pow_add_root_le {A B : Set E} (hB : NullMeasurableSet B volume)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hAv : volume A = ENNReal.ofReal (a ^ Module.finrank ℝ E))
    (hBv : volume B = ENNReal.ofReal (b ^ Module.finrank ℝ E)) :
    ENNReal.ofReal ((a + b) ^ Module.finrank ℝ E) ≤ volume (A + B) := by
  -- Both rescaled volumes are `(a + b) ^ dim`, and their weighted sum is `A + B`.
  let θ := b / (a + b)
  have hθ₀ : 0 < θ := div_pos hb (add_pos ha hb)
  have hθ₁ : θ < 1 := (div_lt_one (add_pos ha hb)).2 (lt_add_of_pos_left _ ha)
  have hscale {S : Set E} {r : ℝ} (hr : 0 < r)
      (hSv : volume S = ENNReal.ofReal (r ^ Module.finrank ℝ E)) :
      volume (((a + b) / r) • S) =
        ENNReal.ofReal ((a + b) ^ Module.finrank ℝ E) := by
    rw [Measure.addHaar_smul_of_nonneg volume (by positivity), hSv,
      ← ENNReal.ofReal_mul (by positivity), div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  have hleft : (1 - θ) * ((a + b) / a) = 1 := by
    dsimp [θ]
    field_simp
    ring
  have hright : θ * ((a + b) / b) = 1 := by
    dsimp [θ]
    field_simp
  have key := volume_rpow_mul_volume_rpow_le (A := ((a + b) / a) • A)
    (nullMeasurableSet_const_smul hB ((a + b) / b)) hθ₀ hθ₁
  rw [hscale ha hAv, hscale hb hBv,
    ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hθ₁.le) hθ₀.le,
    sub_add_cancel, ENNReal.rpow_one, smul_smul, smul_smul,
    hleft, hright, one_smul, one_smul] at key
  exact key

/-- Weighted **Brunn–Minkowski inequality** with arbitrary nonnegative coefficients, for a
nonempty set `A` with its outer volume and a nonempty Lebesgue-measurable set `B`. It includes
the convex-combination weights `1 - θ, θ` for every `θ ∈ [0,1]`. Zero coefficients
and infinite input volumes use extended multiplication `0 * ∞ = 0`. -/
theorem mul_volume_rpow_add_mul_volume_rpow_le {A B : Set E}
    (hn : Module.finrank ℝ E ≠ 0) (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hB : NullMeasurableSet B volume) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ENNReal.ofReal c * volume A ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      ENNReal.ofReal d * volume B ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
        volume (c • A + d • B) ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  -- Apply the volume argument to the dilated sets, retaining zero coefficients.
  let C := c • A
  let D := d • B
  have hD := nullMeasurableSet_const_smul hB d
  suffices h : volume C ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
      volume D ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
        volume (C + D) ^ ((Module.finrank ℝ E : ℝ)⁻¹) by
    simpa only [C, D, volume_smul_rpow hn, abs_of_nonneg hc, abs_of_nonneg hd] using h
  have hp : 0 < (Module.finrank ℝ E : ℝ)⁻¹ := by positivity
  have hAle : volume C ≤ volume (C + D) := by
    obtain ⟨b, hb⟩ := (hBn.smul_set : D.Nonempty)
    calc
      volume C = volume (C + {b}) := by simp
      _ ≤ volume (C + D) := measure_mono (add_subset_add Subset.rfl (by simpa using hb))
  have hBle : volume D ≤ volume (C + D) := by
    obtain ⟨a, ha⟩ := (hAn.smul_set : C.Nonempty)
    calc
      volume D = volume ({a} + D) := by simp
      _ ≤ volume (C + D) := measure_mono (add_subset_add (by simpa using ha) Subset.rfl)
  -- Translation bounds settle infinite and zero volumes.
  by_cases hAfin : volume C = ∞
  · have hsum : volume (C + D) = ∞ := top_unique (hAfin ▸ hAle)
    simp [hAfin, hsum, ENNReal.top_rpow_of_pos hp]
  by_cases hBfin : volume D = ∞
  · have hsum : volume (C + D) = ∞ := top_unique (hBfin ▸ hBle)
    simp [hBfin, hsum, ENNReal.top_rpow_of_pos hp]
  by_cases hAz : volume C = 0
  · simpa only [hAz, ENNReal.zero_rpow_of_pos hp, zero_add] using
      ENNReal.rpow_le_rpow hBle hp.le
  by_cases hBz : volume D = 0
  · simpa only [hBz, ENNReal.zero_rpow_of_pos hp, add_zero] using
      ENNReal.rpow_le_rpow hAle hp.le
  -- Positive finite volumes admit dimension roots for the rescaling lemma.
  let a := (volume C).toReal ^ ((Module.finrank ℝ E : ℝ)⁻¹)
  let b := (volume D).toReal ^ ((Module.finrank ℝ E : ℝ)⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos (ENNReal.toReal_pos hAz hAfin) _
  have hb : 0 < b := Real.rpow_pos_of_pos (ENNReal.toReal_pos hBz hBfin) _
  have hAv : volume C = ENNReal.ofReal (a ^ Module.finrank ℝ E) := by
    rw [Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn, ENNReal.ofReal_toReal hAfin]
  have hBv : volume D = ENNReal.ofReal (b ^ Module.finrank ℝ E) := by
    rw [Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn, ENNReal.ofReal_toReal hBfin]
  have key := ENNReal.rpow_le_rpow (volume_pow_add_root_le hD ha hb hAv hBv) hp.le
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    Real.pow_rpow_inv_natCast (by positivity) hn, ENNReal.ofReal_add ha.le hb.le] at key
  simpa only [a, b, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
    ENNReal.ofReal_toReal hAfin, ENNReal.ofReal_toReal hBfin] using key

end TauCeti
