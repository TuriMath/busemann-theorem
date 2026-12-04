import Mathlib

/-!
# Busemann's theorem — statement A (Noether)

Source (issue TuriMath/busemann-theorem#1, Wikipedia "Busemann's theorem"; Busemann, PNAS 35 (1949)).
-/

namespace TuriMath.Busemann.A

open MeasureTheory

/-- The ambient space `ℝⁿ` with its Euclidean structure. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `S_θ`: the linear hyperplane spanned by `S` and `θ`. -/
def hyperplane {n : ℕ} (S : Submodule ℝ (E n)) (θ : E n) : Submodule ℝ (E n) :=
  S ⊔ Submodule.span ℝ {θ}

/-- `r(θ)`: the `(n-1)`-dimensional volume of `K ∩ S_θ`, i.e. the Lebesgue measure of `K ∩ S_θ`
inside the inner product space `S_θ` (the `volume` that gives an orthonormal parallelepiped
measure `1`). `K` is compact, so this is finite and `toReal` loses nothing. -/
noncomputable def r {n : ℕ} (K : Set (E n)) (S : Submodule ℝ (E n)) (θ : E n) : ℝ :=
  (volume (((↑) : hyperplane S θ → E n) ⁻¹' K)).toReal

/-- The curve `C = {θ r(θ) : θ a unit vector in S⊥}`. -/
def curve {n : ℕ} (K : Set (E n)) (S : Submodule ℝ (E n)) : Set (E n) :=
  {x | ∃ θ ∈ Sᗮ, ‖θ‖ = 1 ∧ x = r K S θ • θ}

/-- The region bounded by `C`: `{t θ : θ a unit vector in S⊥, 0 ≤ t ≤ r(θ)}`. -/
def region {n : ℕ} (K : Set (E n)) (S : Submodule ℝ (E n)) : Set (E n) :=
  {x | ∃ θ ∈ Sᗮ, ‖θ‖ = 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ r K S θ ∧ x = t • θ}

/-- **Busemann's theorem.**

Line-by-line mapping of the source quote:
* "n-dimensional Euclidean space Rn" — `E n = EuclideanSpace ℝ (Fin n)`, with `2 ≤ n`
  (needed for an `(n − 2)`-dimensional subspace; issue note "n ≥ 2").
* "K a convex body" — `Convex ℝ K ∧ IsCompact K`; nonempty interior follows from the next line.
* "containing the origin in its interior" — `0 ∈ interior K`.
* "S an (n − 2)-dimensional linear subspace" — `S : Submodule ℝ (E n)`, `finrank ℝ S = n - 2`.
* "θ a unit vector in S⊥" — `θ ∈ Sᗮ ∧ ‖θ‖ = 1` (`Submodule.orthogonal`).
* "Sθ the (n − 1)-dimensional hyperplane containing θ and S" — `hyperplane S θ = S ⊔ span {θ}`
  (the smallest subspace containing both; it has dimension `n − 1` since `θ ∉ S`).
* "r(θ) the (n − 1)-dimensional volume of K ∩ Sθ" — `r K S θ`, the Lebesgue measure `volume` of the
  inner product space `Sθ` applied to `K ∩ Sθ` (as a subset of `Sθ`).
* "C the curve {θ r(θ)} in S⊥" — `curve K S`.
* "C forms the boundary of a convex body in S⊥" — per the issue note: the region
  `{tθ : 0 ≤ t ≤ r(θ)}` (`region K S ⊆ S⊥`), viewed as a subset `P` of the space `S⊥`, is convex,
  compact, has nonempty interior in `S⊥`, and its frontier in `S⊥` is exactly `C`. Interior and
  frontier are taken in the subspace topology of `S⊥`, i.e. relative to `S⊥`.
-/
def Statement : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (K : Set (E n)), Convex ℝ K → IsCompact K → (0 : E n) ∈ interior K →
  ∀ (S : Submodule ℝ (E n)), Module.finrank ℝ S = n - 2 →
    let P : Set Sᗮ := ((↑) : Sᗮ → E n) ⁻¹' region K S
    Convex ℝ P ∧ IsCompact P ∧ (interior P).Nonempty ∧
      frontier P = ((↑) : Sᗮ → E n) ⁻¹' curve K S

/-! ## Sanity section

The hypotheses of `Statement` (`2 ≤ n`, `K` convex, compact, `0 ∈ interior K`,
`finrank S = n - 2`) can all hold at once: `n = 2`, `K` the closed unit disc, `S = ⊥`. -/

example : ∃ (n : ℕ) (K : Set (E n)) (S : Submodule ℝ (E n)),
    2 ≤ n ∧ Convex ℝ K ∧ IsCompact K ∧ (0 : E n) ∈ interior K ∧
      Module.finrank ℝ S = n - 2 := by
  refine ⟨2, Metric.closedBall 0 1, ⊥, le_rfl, convex_closedBall _ _,
    isCompact_closedBall _ _, ?_, by simp⟩
  rw [interior_closedBall _ one_ne_zero]
  exact Metric.mem_ball_self one_pos

/-- Also for `n = 3` with a line `S`, so the `(n − 2)`-dimensional case is not only `S = ⊥`. -/
example : ∃ (K : Set (E 3)) (S : Submodule ℝ (E 3)),
    Convex ℝ K ∧ IsCompact K ∧ (0 : E 3) ∈ interior K ∧ Module.finrank ℝ S = 3 - 2 := by
  refine ⟨Metric.closedBall 0 1, Submodule.span ℝ {EuclideanSpace.single 0 1},
    convex_closedBall _ _, isCompact_closedBall _ _, ?_, ?_⟩
  · rw [interior_closedBall _ one_ne_zero]
    exact Metric.mem_ball_self one_pos
  · rw [finrank_span_singleton]
    simp

end TuriMath.Busemann.A
