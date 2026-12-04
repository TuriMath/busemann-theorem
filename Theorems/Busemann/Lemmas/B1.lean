import Theorems.Busemann.Lemmas.TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section

/-!
# Lemma B1: Brunn's concavity of parallel hyperplane sections (Euler)

For a convex set `s` in a finite-dimensional real inner product space `E` and a unit vector `e`,
if all hyperplane sections `{y ∈ (ℝ ∙ e)ᗮ | y + t • e ∈ s}` have finite volume, then
`t ↦ vol(section t) ^ (1 / (dim E - 1))` is concave on `{⟪e, x⟫ | x ∈ s}` (the projection of `s`
onto the line through `e`). The extended form (no finiteness assumption, in `ℝ≥0∞`) is also
exported.

The proofs are ported from TauCeti (Apache-2.0), see the headers of the files under
`Theorems/Busemann/Lemmas/TauCeti/`. Nothing here touches the locked statements A, B, Equiv.
-/

namespace TuriMath.Busemann

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **B1.** Brunn's concavity principle for hyperplane sections along a unit vector. -/
theorem brunn_concaveOn_section {s : Set E} (hs : Convex ℝ s) {e : E} (he : ‖e‖ = 1)
    (hfin : ∀ t : ℝ, volume {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ s} ≠ ∞) :
    ConcaveOn ℝ ((fun x ↦ ⟪e, x⟫) '' s) (fun t : ℝ ↦
      volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ s} ^
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹) :=
  hs.concaveOn_volume_real_hyperplaneSection_rpow he hfin

/-- **B1**, extended form: no finiteness assumption, values in `ℝ≥0∞`. -/
theorem brunn_section_rpow_le {s : Set E} (hs : Convex ℝ s) {e : E} (he : ‖e‖ = 1) {t u : ℝ}
    (ht : t ∈ (fun x ↦ ⟪e, x⟫) '' s) (hu : u ∈ (fun x ↦ ⟪e, x⟫) '' s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a * volume {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ s} ^
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ +
      ENNReal.ofReal b * volume {y : (ℝ ∙ e)ᗮ | (y : E) + u • e ∈ s} ^
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ ≤
        volume {y : (ℝ ∙ e)ᗮ | (y : E) + (a * t + b * u) • e ∈ s} ^
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ :=
  hs.mul_volume_hyperplaneSection_rpow_add_mul_volume_hyperplaneSection_rpow_le he ht hu ha hb hab

end TuriMath.Busemann
