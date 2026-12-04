import Mathlib

/-!
# Busemann's theorem — statement B (Gauss, blind formalizer)

Source (issue TuriMath/busemann-theorem#1, quote corrected 2026-12-04): Kim–Yaskin–Zvavitch,
arXiv:1006.1546, §1, Theorem 1 (the classical Busemann theorem, Busemann 1949; Gardner,
*Geometric Tomography* Thm 8.1.10):

> A body is a compact set with nonempty interior. [...] Lutwak introduced the notion of the
> intersection body IK of a star body K. IK is defined by its radial function
> ρ_IK(u) = |K ∩ u⊥|, for u ∈ S^{n−1}.
> Here and throughout the paper, u⊥ denotes the hyperplane perpendicular to u, i.e.
> u⊥ = {x ∈ Rn : x · u = 0}. By |A|_k, or simply |A| when there is no ambiguity, we denote the
> k-dimensional Lebesgue measure of a set A.
> **Theorem 1.** Let K be an origin-symmetric convex body in Rn. Then its intersection body IK is
> convex.

## Line-by-line mapping (source → Lean)

* "Rn" → `E n = EuclideanSpace ℝ (Fin n)`, with `2 ≤ n` (issue note: n ≥ 2).
* "body: compact set with nonempty interior" → `IsCompact K ∧ (interior K).Nonempty`.
* "convex" → `Convex ℝ K`.
* "origin-symmetric" (K = −K) → `∀ x, x ∈ K → -x ∈ K` (applied twice this gives K = −K).
* "u ∈ S^{n−1}" → `‖u‖ = 1`.
* "u⊥ = {x : x · u = 0}" → `perp u = LinearMap.ker (innerₛₗ ℝ u)`, the linear subspace of all x
  with `⟪u, x⟫ = 0` (checked by `mem_perp` below).
* "|K ∩ u⊥|, the (n − 1)-dim Lebesgue measure" → `ρ K u`: the Lebesgue measure `volume` of the
  inner product space `perp u` applied to the points of K lying in it, as a real number (finite,
  K being compact). It is normalised as genuine length: see the check `ρ = 2` for the unit disc.
* "IK defined by its radial function ρ_IK" → issue note: `IK = {t u : ‖u‖ = 1, 0 ≤ t ≤ ρ(u)}`.
* "IK is convex" → written out elementarily: for x, y ∈ IK and a, b ≥ 0 with a + b = 1,
  `a • x + b • y ∈ IK`.
-/

namespace TuriMath.Busemann.B

open MeasureTheory

/-- Euclidean n-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The hyperplane `u⊥ = {x : x · u = 0}`, as a linear subspace. -/
noncomputable def perp {n : ℕ} (u : E n) : Submodule ℝ (E n) := LinearMap.ker (innerₛₗ ℝ u)

/-- `ρ_IK(u) = |K ∩ u⊥|`, the (n − 1)-dimensional Lebesgue measure of the section. -/
noncomputable def ρ {n : ℕ} (K : Set (E n)) (u : E n) : ℝ :=
  (volume (((↑) : ↥(perp u) → E n) ⁻¹' K)).toReal

/-- The intersection body `IK = {t u : u a unit vector, 0 ≤ t ≤ ρ(u)}`. -/
def IK {n : ℕ} (K : Set (E n)) : Set (E n) :=
  {x | ∃ u : E n, ‖u‖ = 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ ρ K u ∧ x = t • u}

/-- Busemann's theorem (1949): the intersection body of an origin-symmetric convex body is
convex. -/
def Statement : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (K : Set (E n)), Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (∀ x, x ∈ K → -x ∈ K) →
    ∀ x ∈ IK K, ∀ y ∈ IK K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • x + b • y ∈ IK K

/-- `perp u` really is `{x : x · u = 0}`. -/
lemma mem_perp {n : ℕ} (u x : E n) : x ∈ perp u ↔ inner ℝ x u = 0 := by
  simp [perp, real_inner_comm]

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- n = 2, K = closed unit disc: convex, compact, nonempty interior, origin-symmetric. -/
example :
    2 ≤ 2 ∧ Convex ℝ (Metric.closedBall (0 : E 2) 1) ∧ IsCompact (Metric.closedBall (0 : E 2) 1) ∧
    (interior (Metric.closedBall (0 : E 2) 1)).Nonempty ∧
    (∀ x, x ∈ Metric.closedBall (0 : E 2) 1 → -x ∈ Metric.closedBall (0 : E 2) 1) := by
  refine ⟨le_rfl, convex_closedBall _ _, isCompact_closedBall _ _, ?_, ?_⟩
  · rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, Metric.mem_ball_self one_pos⟩
  · intro x hx
    simpa using hx

/-- n = 3, K = closed unit ball: same. -/
example :
    2 ≤ 3 ∧ Convex ℝ (Metric.closedBall (0 : E 3) 1) ∧ IsCompact (Metric.closedBall (0 : E 3) 1) ∧
    (interior (Metric.closedBall (0 : E 3) 1)).Nonempty ∧
    (∀ x, x ∈ Metric.closedBall (0 : E 3) 1 → -x ∈ Metric.closedBall (0 : E 3) 1) := by
  refine ⟨by norm_num, convex_closedBall _ _, isCompact_closedBall _ _, ?_, ?_⟩
  · rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, Metric.mem_ball_self one_pos⟩
  · intro x hx
    simpa using hx

/-! ## Concrete checks -/

/-- e₁ ⊥ e₀ in ℝ²: (0,1) · (1,0) = 0. -/
example : (EuclideanSpace.single 1 1 : E 2) ∈ perp (EuclideanSpace.single 0 1) := by
  rw [mem_perp]; simp [EuclideanSpace.inner_single_left]

/-- e₀ ∉ e₀⊥ in ℝ²: (1,0) · (1,0) = 1 ≠ 0. -/
example : (EuclideanSpace.single 0 1 : E 2) ∉ perp (EuclideanSpace.single 0 1) := by
  rw [mem_perp]; simp

/-- `perp u` is the orthogonal complement of the line through u. -/
lemma perp_eq {n : ℕ} (u : E n) : perp u = (ℝ ∙ u)ᗮ := by
  ext x
  rw [mem_perp, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]

/-- Value check of ρ: n = 2, K = closed unit disc, u = e₀. Then K ∩ u⊥ is the segment from −e₁
to e₁, so ρ(u) = 2, its length. This confirms ρ is genuine (n − 1)-dimensional Lebesgue measure,
not an unnormalised Hausdorff measure. -/
example : ρ (Metric.closedBall (0 : E 2) 1) (EuclideanSpace.single 0 1) = 2 := by
  set V := perp (EuclideanSpace.single 0 1 : E 2) with hV
  have hfin : Module.finrank ℝ V = 1 := by
    have : Fact (Module.finrank ℝ (E 2) = 1 + 1) := ⟨by simp⟩
    rw [hV, perp_eq]
    exact Submodule.finrank_orthogonal_span_singleton (by simp)
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hfin
  have hpre : ((↑) : V → E 2) ⁻¹' Metric.closedBall 0 1 = Metric.closedBall (0 : V) 1 := by
    ext x; simp
  unfold ρ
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
