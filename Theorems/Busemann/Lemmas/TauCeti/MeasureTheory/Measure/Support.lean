/-
Small supporting lemmas for the port of TauCeti's Brunn–Minkowski development (Euler, TuriMath;
written for this repo, not copied). `volume_smul_rpow` is the statement of
`TauCeti.volume_smul_rpow` from `TauCeti/MeasureTheory/Measure/Lebesgue/EqHaar.lean` (TauCeti
commit 15a322d8e1ac9657578c0abc731ce496cae099d1, Apache-2.0, Copyright (c) 2026 The Tau Ceti
contributors) with the same proof, adapted to Lean v4.36.0 / Mathlib fc4f59e.
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Dimension-root volume scales linearly under every real dilation, including zero.
This identity holds for arbitrary sets and infinite outer volumes. -/
theorem volume_smul_rpow {A : Set E} (hn : Module.finrank ℝ E ≠ 0) (c : ℝ) :
    volume (c • A) ^ ((Module.finrank ℝ E : ℝ)⁻¹) =
      ENNReal.ofReal |c| * volume A ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  rw [Measure.addHaar_smul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    abs_pow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg c) hn]

/-- Real dilations preserve Lebesgue null-measurability. -/
theorem nullMeasurableSet_const_smul {B : Set E} (hB : NullMeasurableSet B volume) (c : ℝ) :
    NullMeasurableSet (c • B) volume := by
  rcases eq_or_ne c 0 with rfl | hc
  · rcases B.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [zero_smul_set hne]; exact (measurableSet_singleton _).nullMeasurableSet
  · have : c • B = (fun x : E ↦ c⁻¹ • x) ⁻¹' B := by
      ext x
      simp [Set.mem_smul_set_iff_inv_smul_mem₀ hc]
    rw [this]
    exact hB.preimage (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc))

end TauCeti
