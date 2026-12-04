import Mathlib

/-!
# Busemann's theorem — statement B (Gauss, blind formalizer)

Source (issue TuriMath/busemann-theorem#1, Wikipedia "Busemann's theorem"; Busemann, PNAS 35 (1949)):

> Let K be a convex body in n-dimensional Euclidean space Rn containing the origin in its interior.
> Let S be an (n − 2)-dimensional linear subspace of Rn. For each unit vector θ in S⊥, the orthogonal
> complement of S, let Sθ denote the (n − 1)-dimensional hyperplane containing θ and S. Define r(θ) to
> be the (n − 1)-dimensional volume of K ∩ Sθ. Let C be the curve {θr(θ)} in S⊥. Then C forms the
> boundary of a convex body in S⊥.

## Line-by-line mapping (source → Lean)

* "n-dimensional Euclidean space Rn" → `EuclideanSpace ℝ (Fin n)`, with `2 ≤ n` (S has dimension n − 2).
* "K a convex body" → `Convex ℝ K ∧ IsCompact K` (nonempty interior follows from the next line).
* "containing the origin in its interior" → `(0 : E n) ∈ interior K`.
* "S an (n − 2)-dimensional linear subspace" → `S : Submodule ℝ (E n)`, `Module.finrank ℝ S = n - 2`.
* "unit vector θ in S⊥" → `θ ∈ Sᗮ ∧ ‖θ‖ = 1`.
* "Sθ the hyperplane containing θ and S" → `S ⊔ ℝ ∙ θ` (the span of S and θ; it has dimension n − 1).
* "r(θ) the (n − 1)-dim volume of K ∩ Sθ" → `r S K θ`: the Lebesgue measure (`volume`, from the inner
  product structure) on the subspace `S ⊔ ℝ ∙ θ` of the points of K lying in it, as a real number
  (finite, since K is compact).
* "C the curve {θ r(θ)} in S⊥" → `C S K = {x | ∃ θ, θ ∈ Sᗮ ∧ ‖θ‖ = 1 ∧ x = r S K θ • θ}`.
* "C forms the boundary of a convex body in S⊥" → following the issue's note, the region
  `L = {t • θ | θ unit in Sᗮ, 0 ≤ t ≤ r θ}` is
  - contained in `Sᗮ`, convex and compact,
  - has a point interior *relative to* `Sᗮ` (an ε-ball of `Sᗮ` around it lies in L), and
  - its boundary relative to `Sᗮ` is exactly C. The relative boundary is written elementarily:
    points `x ∈ Sᗮ` such that every ε-ball around x meets both L and `Sᗮ \ L`.
-/

namespace TuriMath.Busemann.B

open MeasureTheory

/-- Euclidean n-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `r(θ)`: the (n − 1)-dimensional volume of `K ∩ Sθ`, where `Sθ = S ⊔ ℝ ∙ θ`, measured with the
Lebesgue measure of the inner product space `Sθ`. -/
noncomputable def r {n : ℕ} (S : Submodule ℝ (E n)) (K : Set (E n)) (θ : E n) : ℝ :=
  (volume (((↑) : ↥(S ⊔ ℝ ∙ θ) → E n) ⁻¹' K)).toReal

/-- The curve `C = {θ r(θ) : θ a unit vector of S⊥}`. -/
def C {n : ℕ} (S : Submodule ℝ (E n)) (K : Set (E n)) : Set (E n) :=
  {x | ∃ θ : E n, θ ∈ Sᗮ ∧ ‖θ‖ = 1 ∧ x = r S K θ • θ}

/-- The region bounded by C: `{t θ : θ a unit vector of S⊥, 0 ≤ t ≤ r(θ)}`. -/
def L {n : ℕ} (S : Submodule ℝ (E n)) (K : Set (E n)) : Set (E n) :=
  {x | ∃ θ : E n, θ ∈ Sᗮ ∧ ‖θ‖ = 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ r S K θ ∧ x = t • θ}

/-- Busemann's theorem (1949). -/
def Statement : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (K : Set (E n)), Convex ℝ K → IsCompact K → (0 : E n) ∈ interior K →
  ∀ (S : Submodule ℝ (E n)), Module.finrank ℝ S = n - 2 →
    -- L is a convex body in S⊥ ...
    L S K ⊆ (Sᗮ : Set (E n)) ∧ Convex ℝ (L S K) ∧ IsCompact (L S K) ∧
    (∃ x ∈ L S K, ∃ ε > 0, ∀ y ∈ Sᗮ, dist y x < ε → y ∈ L S K) ∧
    -- ... whose boundary relative to S⊥ is exactly C.
    {x | x ∈ Sᗮ ∧ ∀ ε > 0, (∃ y ∈ L S K, dist x y < ε) ∧
        (∃ y ∈ Sᗮ, y ∉ L S K ∧ dist x y < ε)} = C S K

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- n = 2, K = closed unit disc, S = {0}. -/
example :
    2 ≤ 2 ∧ Convex ℝ (Metric.closedBall (0 : E 2) 1) ∧ IsCompact (Metric.closedBall (0 : E 2) 1) ∧
    (0 : E 2) ∈ interior (Metric.closedBall (0 : E 2) 1) ∧
    Module.finrank ℝ (⊥ : Submodule ℝ (E 2)) = 2 - 2 := by
  refine ⟨le_rfl, convex_closedBall _ _, isCompact_closedBall _ _, ?_, by simp⟩
  rw [interior_closedBall _ one_ne_zero]
  exact Metric.mem_ball_self one_pos

/-- n = 3, K = closed unit ball, S = the line through e₂. -/
example :
    2 ≤ 3 ∧ Convex ℝ (Metric.closedBall (0 : E 3) 1) ∧ IsCompact (Metric.closedBall (0 : E 3) 1) ∧
    (0 : E 3) ∈ interior (Metric.closedBall (0 : E 3) 1) ∧
    Module.finrank ℝ (ℝ ∙ (EuclideanSpace.single 2 1 : E 3)) = 3 - 2 := by
  refine ⟨by norm_num, convex_closedBall _ _, isCompact_closedBall _ _, ?_, ?_⟩
  · rw [interior_closedBall _ one_ne_zero]
    exact Metric.mem_ball_self one_pos
  · rw [finrank_span_singleton]
    simp

/-! ## Concrete checks -/

/-- n = 2, S = {0}: every unit vector is in S⊥ = ℝ², e.g. θ = e₀, and then Sθ = ℝ ∙ e₀ is a line
(dimension n − 1 = 1). -/
example :
    (EuclideanSpace.single 0 1 : E 2) ∈ (⊥ : Submodule ℝ (E 2))ᗮ ∧
    ‖(EuclideanSpace.single 0 1 : E 2)‖ = 1 ∧
    Module.finrank ℝ ↥((⊥ : Submodule ℝ (E 2)) ⊔ ℝ ∙ (EuclideanSpace.single 0 1 : E 2)) = 2 - 1 := by
  refine ⟨by simp, by simp, ?_⟩
  rw [bot_sup_eq, finrank_span_singleton]
  simp

/-- n = 3, S = ℝ ∙ e₂: θ = e₀ is a unit vector of S⊥ (⟪e₂, e₀⟫ = 0), and Sθ = span{e₂, e₀} is a plane
(dimension n − 1 = 2). -/
example :
    (EuclideanSpace.single 0 1 : E 3) ∈ (ℝ ∙ (EuclideanSpace.single 2 1 : E 3))ᗮ ∧
    ‖(EuclideanSpace.single 0 1 : E 3)‖ = 1 ∧
    Module.finrank ℝ ↥((ℝ ∙ (EuclideanSpace.single 2 1 : E 3)) ⊔
      ℝ ∙ (EuclideanSpace.single 0 1 : E 3)) = 3 - 1 := by
  have hθ : (EuclideanSpace.single 0 1 : E 3) ∈ (ℝ ∙ (EuclideanSpace.single 2 1 : E 3))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [EuclideanSpace.inner_single_left]
  refine ⟨hθ, by simp, ?_⟩
  have hinf : (ℝ ∙ (EuclideanSpace.single 2 1 : E 3)) ⊓ ℝ ∙ (EuclideanSpace.single 0 1 : E 3) = ⊥ :=
    eq_bot_iff.2 <| (inf_le_inf_left _ ((Submodule.span_singleton_le_iff_mem _ _).2 hθ)).trans
      (Submodule.inf_orthogonal_eq_bot _).le
  have h := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ (EuclideanSpace.single 2 1 : E 3))
    (ℝ ∙ (EuclideanSpace.single 0 1 : E 3))
  rw [hinf, finrank_bot, finrank_span_singleton (by simp), finrank_span_singleton (by simp)] at h
  omega

/-- Value check of r: n = 2, K = closed unit disc, S = {0}, θ = e₀. Then K ∩ Sθ is the segment
[−e₀, e₀], so r(θ) = 2 (its length). This confirms `r` is genuine length/area, not an unnormalised
Hausdorff measure. -/
example : r (⊥ : Submodule ℝ (E 2)) (Metric.closedBall 0 1) (EuclideanSpace.single 0 1) = 2 := by
  set V := (⊥ : Submodule ℝ (E 2)) ⊔ ℝ ∙ (EuclideanSpace.single 0 1 : E 2) with hV
  have hfin : Module.finrank ℝ V = 1 := by
    rw [hV, bot_sup_eq, finrank_span_singleton]; simp
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hfin
  have hpre : ((↑) : V → E 2) ⁻¹' Metric.closedBall 0 1 = Metric.closedBall (0 : V) 1 := by
    ext x; simp
  unfold r
  rw [hpre, InnerProductSpace.volume_closedBall, hfin]
  have hG : Real.Gamma ((1 : ℕ) / 2 + 1) = √Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num)]
    push_cast
    rw [Real.Gamma_one_half_eq]; ring
  rw [hG]
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [pow_one, pow_one, ENNReal.ofReal_one, one_mul, ENNReal.toReal_ofReal (by positivity)]
  field_simp

end TuriMath.Busemann.B
