import Mathlib
import Theorems.Busemann.A

/-!
# Lemma B2: section calculus on a 2-plane splitting (Busemann, issue #5)

Let `w, w'` be orthonormal in `ℝⁿ`, `P = span {w, w'}` and `H = Pᗮ`. Then
`w⊥ = (ℝ ∙ w)ᗮ = H ⊕ ℝ w'` orthogonally, and the `(n-1)`-dimensional measure of `K ∩ w⊥`
(as `volume` on `(ℝ ∙ w)ᗮ`, exactly as `A.radial` measures it) is
`∫ s, vol_H (K ∩ (s w' + H)) ds`.

Main result: `section_volume_eq_lintegral`.
-/

namespace TuriMath.Busemann.Lemmas

open MeasureTheory TuriMath.Busemann.A

/-- The orthogonal complement of the plane spanned by `w, w'`. -/
noncomputable abbrev H {n : ℕ} (w w' : E n) : Submodule ℝ (E n) := (Submodule.span ℝ {w, w'})ᗮ

section
variable {n : ℕ} {w w' : E n} (hw' : ‖w'‖ = 1) (hww : inner ℝ w w' = 0)
include hww

omit hww in
lemma inner_H (h : H w w') : inner ℝ w (h : E n) = 0 := by
  have := (Submodule.mem_orthogonal _ _).1 h.2 w (Submodule.subset_span (by simp))
  simpa using this

omit hww in
lemma inner_H' (h : H w w') : inner ℝ w' (h : E n) = 0 := by
  have := (Submodule.mem_orthogonal _ _).1 h.2 w' (Submodule.subset_span (by simp))
  simpa using this

lemma mem_perp (s : ℝ) (h : H w w') : s • w' + (h : E n) ∈ (ℝ ∙ w)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [inner_add_right, inner_smul_right, hww, inner_H h]

/-- the linear map `ℝ × H → w⊥`, `(s, h) ↦ s w' + h`. -/
noncomputable def gmap (w w' : E n) (hww : inner ℝ w w' = 0) :
    (ℝ × H w w') →ₗ[ℝ] (ℝ ∙ w)ᗮ where
  toFun p := ⟨p.1 • w' + (p.2 : E n), mem_perp hww p.1 p.2⟩
  map_add' p q := by ext; simp [add_mul]; ring
  map_smul' c p := by ext; simp [mul_assoc]

include hw' in
lemma gmap_norm (p : WithLp 2 (ℝ × H w w')) :
    ‖gmap w w' hww (WithLp.ofLp p)‖ = ‖p‖ := by
  have key : ‖gmap w w' hww (WithLp.ofLp p)‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    show ‖((WithLp.ofLp p).1 • w' + ((WithLp.ofLp p).2 : E n))‖ ^ 2 = _
    have hi : inner ℝ ((WithLp.ofLp p).1 • w') ((WithLp.ofLp p).2 : E n) = 0 := by
      rw [inner_smul_left, inner_H' (WithLp.ofLp p).2]; simp
    rw [norm_add_sq_real, hi, norm_smul, hw']
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

include hw' in
/-- the linear isometry `ℝ × H → w⊥` (with the `L²` product norm). -/
noncomputable def gIso (w w' : E n) (hw' : ‖w'‖ = 1) (hww : inner ℝ w w' = 0) :
    WithLp 2 (ℝ × H w w') →ₗᵢ[ℝ] (ℝ ∙ w)ᗮ where
  toLinearMap := (gmap w w' hww) ∘ₗ (WithLp.linearEquiv 2 ℝ (ℝ × H w w')).toLinearMap
  norm_map' p := gmap_norm hw' hww p

include hw' in
lemma gIso_surj :
    Function.Surjective (gIso w w' hw' hww) := by
  rintro ⟨x, hx⟩
  have hxw : inner ℝ w x = 0 := by
    simpa [Submodule.mem_orthogonal_singleton_iff_inner_right] using hx
  have hmem : x - inner ℝ w' x • w' ∈ H w w' := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
    have h2 : inner ℝ w' w' = 1 := by rw [real_inner_self_eq_norm_sq, hw']; norm_num
    have h3 : inner ℝ w' (x - inner ℝ w' x • w') = 0 := by
      rw [inner_sub_right, inner_smul_right, h2]; simp
    have h4 : inner ℝ w (x - inner ℝ w' x • w') = 0 := by
      rw [inner_sub_right, inner_smul_right, hww, hxw]; simp
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp [h3, h4]
  refine ⟨WithLp.toLp 2 (inner ℝ w' x, ⟨_, hmem⟩), ?_⟩
  ext
  simp [gIso, gmap]

include hw' in
/-- **Lemma B2.** For orthonormal `w, w'` and `H = span {w, w'}ᗮ`, the `(n-1)`-dimensional
measure of `K ∩ w⊥` (as `volume` on `(ℝ ∙ w)ᗮ`, as in `A.radial`) equals
`∫ s, vol_H (K ∩ (s w' + H)) ds`, where the slice is `{h : H | s w' + h ∈ K}` with `volume` on
`H`. (`‖w‖ = 1` is not needed: only `w ⊥ w'` and `‖w'‖ = 1`.) -/
theorem section_volume_eq_lintegral
    {K : Set (E n)} (hK : MeasurableSet K) :
    volume (((↑) : (ℝ ∙ w)ᗮ → E n) ⁻¹' K) =
      ∫⁻ s : ℝ, volume ((fun h : H w w' => s • w' + (h : E n)) ⁻¹' K) := by
  let e := LinearIsometryEquiv.ofSurjective (gIso w w' hw' hww) (gIso_surj hw' hww)
  have hmp : MeasurePreserving (fun p : ℝ × H w w' => e (WithLp.toLp 2 p))
      (volume.prod volume) volume := by
    have h1 := WithLp.volume_preserving_toLp (ℝ) (H w w')
    rw [← Measure.volume_eq_prod]
    exact e.measurePreserving.comp h1
  have hS : MeasurableSet (((↑) : (ℝ ∙ w)ᗮ → E n) ⁻¹' K) := measurable_subtype_coe hK
  rw [← hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply (hmp.measurable hS)]
  rfl

end

end TuriMath.Busemann.Lemmas
