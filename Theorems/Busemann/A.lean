import Mathlib

/-!
# Busemann's theorem — statement A (Noether)

Source (issue TuriMath/busemann-theorem#1, quote corrected 2026-12-04): Kim–Yaskin–Zvavitch,
arXiv:1006.1546, §1, Theorem 1 ("the classical Busemann theorem"); Busemann, PNAS 35 (1949);
Gardner, *Geometric Tomography*, Thm 8.1.10.
-/

namespace TuriMath.Busemann.A

open MeasureTheory Pointwise

/-- The ambient space `ℝⁿ` with its Euclidean structure (`x · u` is the inner product). -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `ρ_IK(u) = |K ∩ u⊥|`: the `(n-1)`-dimensional Lebesgue measure of `K ∩ u⊥`, i.e. the `volume`
of the inner product space `u⊥ = (ℝ ∙ u)ᗮ` (an orthonormal parallelepiped has measure `1`) applied
to `K ∩ u⊥` viewed inside `u⊥`. For compact `K` this is finite, so `toReal` loses nothing. -/
noncomputable def radial {n : ℕ} (K : Set (E n)) (u : E n) : ℝ :=
  (volume (((↑) : (ℝ ∙ u)ᗮ → E n) ⁻¹' K)).toReal

/-- The intersection body `IK = {t u : u ∈ S^{n−1}, 0 ≤ t ≤ ρ_IK(u)}`. -/
def intersectionBody {n : ℕ} (K : Set (E n)) : Set (E n) :=
  {x | ∃ u : E n, ‖u‖ = 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ radial K u ∧ x = t • u}

/-- **Busemann's theorem.**

Line-by-line mapping of the source quote:
* "in Rn" — `E n = EuclideanSpace ℝ (Fin n)`, with `2 ≤ n` (issue note "n ≥ 2").
* "convex body" — "a body is a compact set with nonempty interior", plus convexity:
  `Convex ℝ K`, `IsCompact K`, `(interior K).Nonempty`.
* "origin-symmetric" — `-K = K` (issue note "K = −K"; `-K` is the pointwise negation `Set.neg`).
* "u ∈ S^{n−1}" — `‖u‖ = 1`.
* "u⊥ = {x ∈ Rn : x · u = 0}" — `(ℝ ∙ u)ᗮ`, the orthogonal complement of the span of `u`.
* "|A| … the k-dimensional Lebesgue measure", "ρ_IK(u) = |K ∩ u⊥|" — `radial K u`, the Lebesgue
  measure (`volume`) of the `(n-1)`-dimensional inner product space `u⊥`, applied to `K ∩ u⊥`.
* "IK defined by its radial function" — `intersectionBody K = {t u : ‖u‖ = 1, 0 ≤ t ≤ ρ_IK(u)}`
  (issue note: a star body is this set).
* "Then its intersection body IK is convex" — `Convex ℝ (intersectionBody K)`.
-/
def Statement : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (K : Set (E n)), Convex ℝ K → IsCompact K → (interior K).Nonempty → -K = K →
    Convex ℝ (intersectionBody K)

/-! ## Sanity section

The hypotheses of `Statement` (`2 ≤ n`; `K` convex, compact, with nonempty interior, and
origin-symmetric) can all hold at once: `n = 2`, `K` the closed unit disc. -/

example : ∃ (n : ℕ) (K : Set (E n)),
    2 ≤ n ∧ Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧ -K = K := by
  refine ⟨2, Metric.closedBall 0 1, le_rfl, convex_closedBall _ _, isCompact_closedBall _ _,
    ?_, ?_⟩
  · rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, Metric.mem_ball_self one_pos⟩
  · ext x
    simp

end TuriMath.Busemann.A
