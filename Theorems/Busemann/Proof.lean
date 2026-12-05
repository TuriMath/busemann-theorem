import Theorems.Busemann.A
import Theorems.Busemann.Lemmas.B1
import Theorems.Busemann.Lemmas.B2
import Theorems.Busemann.Lemmas.B3

/-!
# Busemann's theorem: proof (Euler, issue #1)

Assembly of the lemma files:
* fix two points `t u, t' v` of `IK`, and a 2-plane `P ∋ u, v`; let `J` be the right-angle rotation
  of `P` and `H = Pᗮ`;
* the planar profile `A p = vol_H {h ∈ H | J p + h ∈ K}` satisfies the hypotheses of B3
  (`Profile`): concavity of `A ^ (1/(n-2))` is Brunn–Minkowski on `H` (TauCeti's
  `mul_volume_rpow_add_mul_volume_rpow_le`, ported under B1), symmetry comes from `K = -K`,
  boundedness and finiteness from compactness;
* by B2, `ρ_IK(u) = ∫ A (s u) ds` for unit `u ∈ P`, so `IK ∩ P` is the star region of B3, which is
  convex (`Profile.convex_star_region`).
-/

namespace TuriMath.Busemann

open MeasureTheory Set TuriMath.Busemann.A TuriMath.Busemann.Lemmas
open scoped ENNReal Pointwise Classical

section Plane

variable {n : ℕ} (K : Set (E n)) (P : Submodule ℝ (E n)) [Fact (Module.finrank ℝ P = 2)]
  (o : Orientation ℝ P (Fin 2))

/-- The slice of `K` over the point `J p` of the plane, as a subset of `H = Pᗮ`. -/
def slice (p : P) : Set Pᗮ := {h | ((o.rightAngleRotation p : P) : E n) + (h : E n) ∈ K}

/-- The planar profile `A p = vol_H (slice p)`. -/
noncomputable def prof (p : P) : ℝ≥0∞ := volume (slice K P o p)

/-- Its support. -/
def supp : Set P := {p | 0 < prof K P o p}

/-- `A ^ (1/(n-2))`. -/
noncomputable def gfun (p : P) : ℝ := (prof K P o p).toReal ^ (((n - 2 : ℕ) : ℝ)⁻¹)

end Plane

/-- Preimages of a compact set under `h ↦ c + h` on a submodule are compact. -/
lemma isCompact_preimage_add {n : ℕ} {K : Set (E n)} (hK : IsCompact K) (W : Submodule ℝ (E n))
    (c : E n) : IsCompact ((fun h : W => c + (h : E n)) ⁻¹' K) := by
  have h1 : Topology.IsClosedEmbedding ((↑) : W → E n) :=
    (Submodule.isClosed_of_finiteDimensional W).isClosedEmbedding_subtypeVal
  have h2 := (Homeomorph.addLeft c).isClosedEmbedding.comp h1
  exact h2.isCompact_preimage hK

/-- On a zero-dimensional inner product space, a nonempty set has volume `1`. -/
lemma volume_eq_one_of_finrank_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (hF : Module.finrank ℝ F = 0)
    {s : Set F} (hs : s.Nonempty) : volume s = 1 := by
  have : Subsingleton F := Module.finrank_zero_iff.1 hF
  have hu : s = univ := by
    obtain ⟨x, hx⟩ := hs
    ext y; simp [Subsingleton.elim y x, hx]
  have hp : parallelepiped (stdOrthonormalBasis ℝ F) = univ := by
    ext y; simp only [mem_univ, iff_true]
    rw [Subsingleton.elim y 0, mem_parallelepiped_iff]
    exact ⟨0, by simp, by simp⟩
  rw [hu, ← hp, OrthonormalBasis.volume_parallelepiped]

/-- Changing the submodule along an equality does not change the volume of a slice. -/
lemma volume_slice_congr {n : ℕ} (K : Set (E n)) {W₁ W₂ : Submodule ℝ (E n)} (h : W₁ = W₂)
    (c : E n) :
    volume ((fun x : W₁ => c + (x : E n)) ⁻¹' K) = volume ((fun x : W₂ => c + (x : E n)) ⁻¹' K) := by
  subst h; rfl


/-- For `x ∈ P` and `h ∈ Pᗮ`, `‖x‖ ≤ ‖x + h‖`. -/
lemma norm_le_norm_add_orth {n : ℕ} {P : Submodule ℝ (E n)} {x h : E n} (hx : x ∈ P)
    (hh : h ∈ Pᗮ) : ‖x‖ ≤ ‖x + h‖ := by
  have hi : inner ℝ x h = 0 := Submodule.inner_right_of_mem_orthogonal hx hh
  have := norm_add_sq_real x h
  rw [hi] at this
  nlinarith [norm_nonneg x, norm_nonneg (x + h), sq_nonneg ‖h‖]

/-- Any two vectors (the first nonzero) lie in a common 2-plane, when `n ≥ 2`. -/
lemma exists_plane {n : ℕ} (hn : 2 ≤ n) (u v : E n) (hu : u ≠ 0) :
    ∃ P : Submodule ℝ (E n), Module.finrank ℝ P = 2 ∧ u ∈ P ∧ v ∈ P := by
  by_cases hli : LinearIndependent ℝ ![u, v]
  · refine ⟨Submodule.span ℝ (range ![u, v]), by rw [finrank_span_eq_card hli]; simp,
      Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩⟩
  · obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank
      (by rw [finrank_euclideanSpace_fin]; omega) hu
    rw [LinearIndependent.pair_iff' hu] at hli
    push Not at hli
    obtain ⟨c, hc⟩ := hli
    refine ⟨Submodule.span ℝ (range ![u, y]), by rw [finrank_span_eq_card hy]; simp,
      Submodule.subset_span ⟨0, rfl⟩, ?_⟩
    rw [← hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

section Facts

variable {n : ℕ} {K : Set (E n)} {P : Submodule ℝ (E n)} [Fact (Module.finrank ℝ P = 2)]
  {o : Orientation ℝ P (Fin 2)}

lemma finrank_H (hn : 2 ≤ n) : Module.finrank ℝ Pᗮ = n - 2 := by
  have h := Submodule.finrank_add_finrank_orthogonal P
  rw [finrank_euclideanSpace_fin, (Fact.out : Module.finrank ℝ P = 2)] at h
  omega

lemma isCompact_slice (hKk : IsCompact K) (p : P) : IsCompact (slice K P o p) :=
  isCompact_preimage_add hKk Pᗮ _

lemma prof_lt_top (hKk : IsCompact K) (p : P) : prof K P o p < ∞ :=
  (isCompact_slice hKk p).measure_lt_top

lemma nonempty_of_pos {p : P} (h : 0 < prof K P o p) : (slice K P o p).Nonempty := by
  by_contra h'
  rw [not_nonempty_iff_eq_empty] at h'
  simp [prof, h'] at h

lemma prof_neg (hKs : ∀ x ∈ K, -x ∈ K) (p : P) : prof K P o (-p) = prof K P o p := by
  have : slice K P o (-p) = -(slice K P o p) := by
    ext h
    simp only [slice, Set.mem_ofPred_eq, Set.mem_neg, map_neg, Submodule.coe_neg]
    constructor
    · intro hh; convert hKs _ hh using 1; abel
    · intro hh; convert hKs _ hh using 1; abel
  unfold prof
  rw [this, Measure.measure_neg]

lemma slice_add_subset (hKc : Convex ℝ K) (p q : P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    a • slice K P o p + b • slice K P o q ⊆ slice K P o (a • p + b • q) := by
  rintro _ ⟨_, ⟨h1, hh1, rfl⟩, _, ⟨h2, hh2, rfl⟩, rfl⟩
  have := hKc hh1 hh2 ha hb hab
  show ((o.rightAngleRotation (a • p + b • q) : P) : E n) + ((a • h1 + b • h2 : Pᗮ) : E n) ∈ K
  convert this using 1
  simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, smul_add]
  abel

lemma brunn (hn : 2 ≤ n) (hKc : Convex ℝ K) (hKk : IsCompact K) (hk : n - 2 ≠ 0) {p q : P}
    (hp : (slice K P o p).Nonempty) (hq : (slice K P o q).Nonempty) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a * prof K P o p ^ (((n - 2 : ℕ) : ℝ)⁻¹) +
      ENNReal.ofReal b * prof K P o q ^ (((n - 2 : ℕ) : ℝ)⁻¹) ≤
        prof K P o (a • p + b • q) ^ (((n - 2 : ℕ) : ℝ)⁻¹) := by
  have h := TauCeti.mul_volume_rpow_add_mul_volume_rpow_le (E := Pᗮ)
    (by rw [finrank_H hn]; exact hk) hp hq
    (isCompact_slice hKk q).isClosed.measurableSet.nullMeasurableSet ha hb
  rw [finrank_H hn] at h
  refine h.trans (ENNReal.rpow_le_rpow (measure_mono (slice_add_subset hKc p q ha hb hab))
    (by positivity))

lemma gfun_pos (hKk : IsCompact K) {p : P} (hp : p ∈ supp K P o) : 0 < gfun K P o p :=
  Real.rpow_pos_of_pos (ENNReal.toReal_pos hp.ne' (prof_lt_top hKk p).ne) _

lemma gfun_ineq (hn : 2 ≤ n) (hKc : Convex ℝ K) (hKk : IsCompact K) {p q : P}
    (hp : p ∈ supp K P o) (hq : q ∈ supp K P o) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    a * gfun K P o p + b * gfun K P o q ≤ gfun K P o (a • p + b • q) := by
  by_cases hk : n - 2 = 0
  · simp only [gfun, hk, CharP.cast_eq_zero, inv_zero, Real.rpow_zero]
    linarith
  have h := brunn hn hKc hKk hk (nonempty_of_pos hp) (nonempty_of_pos hq) ha hb hab
  have hpos : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ)⁻¹ := by positivity
  have hfin : ∀ r : P, prof K P o r ^ (((n - 2 : ℕ) : ℝ)⁻¹) ≠ ∞ := fun r =>
    ENNReal.rpow_ne_top_of_nonneg hpos (prof_lt_top hKk r).ne
  have := ENNReal.toReal_mono (hfin _) h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin p))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin q)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at this
  exact this

lemma convex_supp (hn : 2 ≤ n) (hKc : Convex ℝ K) (hKk : IsCompact K) :
    Convex ℝ (supp K P o) := by
  intro p hp q hq a b ha hb hab
  have hg := gfun_ineq hn hKc hKk hp hq ha hb hab
  have hpos : 0 < a * gfun K P o p + b * gfun K P o q := by
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; simpa using gfun_pos hKk hq
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (gfun_pos hKk hp))
        (mul_nonneg hb (gfun_pos hKk hq).le)
  have hg' := hpos.trans_le hg
  show 0 < prof K P o (a • p + b • q)
  by_contra h0
  have h0' : prof K P o (a • p + b • q) = 0 := le_antisymm (not_lt.1 h0) bot_le
  by_cases hk : n - 2 = 0
  · -- `n = 2`: the slices are nonempty, so their volume is `1`.
    have hne : (slice K P o (a • p + b • q)).Nonempty := by
      obtain ⟨h1, hh1⟩ := nonempty_of_pos hp
      obtain ⟨h2, hh2⟩ := nonempty_of_pos hq
      exact ⟨_, slice_add_subset hKc p q ha hb hab
        ⟨_, ⟨h1, hh1, rfl⟩, _, ⟨h2, hh2, rfl⟩, rfl⟩⟩
    have := volume_eq_one_of_finrank_zero (by rw [finrank_H hn]; exact hk) hne
    rw [prof] at h0'
    rw [this] at h0'
    exact one_ne_zero h0'
  · have : gfun K P o (a • p + b • q) = 0 := by
      rw [gfun, h0', ENNReal.toReal_zero, Real.zero_rpow (by positivity)]
    linarith

lemma concaveOn_gfun (hn : 2 ≤ n) (hKc : Convex ℝ K) (hKk : IsCompact K) :
    ConcaveOn ℝ (supp K P o) (gfun K P o) :=
  ⟨convex_supp hn hKc hKk, fun _ hp _ hq _ _ ha hb hab => by
    simpa only [smul_eq_mul] using gfun_ineq hn hKc hKk hp hq ha hb hab⟩

lemma prof_eq (hn : 2 ≤ n) (hKk : IsCompact K) (p : P) :
    prof K P o p = if p ∈ supp K P o then ENNReal.ofReal (gfun K P o p) ^ (n - 2) else 0 := by
  split_ifs with hp
  · by_cases hk : n - 2 = 0
    · rw [hk, pow_zero]
      exact volume_eq_one_of_finrank_zero (by rw [finrank_H hn]; exact hk) (nonempty_of_pos hp)
    · rw [gfun, ← ENNReal.ofReal_pow (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hk,
        ENNReal.ofReal_toReal (prof_lt_top hKk p).ne]
  · exact le_antisymm (not_lt.1 hp) bot_le

lemma supp_bdd (hKk : IsCompact K) (x : P) (hx : x ≠ 0) :
    ∃ R : ℝ, ∀ s : ℝ, R < s → s • x ∉ supp K P o := by
  obtain ⟨M, hM⟩ := hKk.isBounded.subset_closedBall 0
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine ⟨M / ‖x‖, fun s hs hmem => ?_⟩
  obtain ⟨h, hh⟩ := nonempty_of_pos hmem
  have h1 := hM hh
  rw [mem_closedBall_zero_iff] at h1
  have h2 := norm_le_norm_add_orth (o.rightAngleRotation (s • x)).2 h.2
  have h3 : ‖(o.rightAngleRotation (s • x) : P)‖ = |s| * ‖x‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs]
  have h2' : ‖(o.rightAngleRotation (s • x) : P)‖ ≤
      ‖((o.rightAngleRotation (s • x) : P) : E n) + (h : E n)‖ := h2
  rw [div_lt_iff₀ hxn] at hs
  have : s * ‖x‖ ≤ |s| * ‖x‖ := mul_le_mul_of_nonneg_right (le_abs_self s) hxn.le
  have h4 : ((o.rightAngleRotation (s • x) : P) : E n) + (h : E n) ∈ K := hh
  linarith

/-- For a unit vector `u` of `P`, `u` and `J u` span `P`. -/
lemma span_pair_eq (u : P) (hu : ‖u‖ = 1) :
    Submodule.span ℝ {(u : E n), ((o.rightAngleRotation u : P) : E n)} = P := by
  set w : E n := (u : E n)
  set w' : E n := ((o.rightAngleRotation u : P) : E n)
  have hw0 : w ≠ 0 := by
    intro h; have : ‖u‖ = 0 := (norm_eq_zero.2 h : ‖(u : E n)‖ = 0)
    rw [hu] at this; exact one_ne_zero this
  have hw'1 : ‖w'‖ = 1 := by
    show ‖(o.rightAngleRotation u : P)‖ = 1
    rw [LinearIsometryEquiv.norm_map, hu]
  have hww : inner ℝ w w' = 0 := by
    have := o.inner_rightAngleRotation_self u
    rw [real_inner_comm] at this; exact this
  have hli : LinearIndependent ℝ ![w, w'] := by
    rw [LinearIndependent.pair_iff' hw0]
    intro a ha
    have h1 : inner ℝ w w' = a * ‖w‖ ^ 2 := by
      rw [← ha, inner_smul_right, real_inner_self_eq_norm_sq]
    have hwn : ‖w‖ = 1 := hu
    rw [hww, hwn] at h1
    have ha0 : a = 0 := by linarith
    rw [ha0, zero_smul] at ha
    rw [← ha, norm_zero] at hw'1
    exact zero_ne_one hw'1
  have hrange : range ![w, w'] = {w, w'} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty]
    rfl
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact u.2
    · exact (o.rightAngleRotation u).2
  · rw [← hrange, finrank_span_eq_card hli, (Fact.out : Module.finrank ℝ P = 2)]
    simp

/-- **Link to B2.** For a unit vector `u` of `P`, `∫ A(s u) ds = |K ∩ u⊥|`. -/
lemma rayInt_prof (hKk : IsCompact K) (u : P) (hu : ‖u‖ = 1) :
    rayInt (prof K P o) u = volume (((↑) : (ℝ ∙ (u : E n))ᗮ → E n) ⁻¹' K) := by
  set w : E n := (u : E n)
  set w' : E n := ((o.rightAngleRotation u : P) : E n)
  have hw'1 : ‖w'‖ = 1 := by
    show ‖(o.rightAngleRotation u : P)‖ = 1
    rw [LinearIsometryEquiv.norm_map, hu]
  have hww : inner ℝ w w' = 0 := by
    have := o.inner_rightAngleRotation_self u
    rw [real_inner_comm] at this; exact this
  rw [section_volume_eq_lintegral hw'1 hww hKk.isClosed.measurableSet]
  unfold rayInt
  refine lintegral_congr fun s => ?_
  have hJ : ((o.rightAngleRotation (s • u) : P) : E n) = s • w' := by
    simp [w', map_smul]
  have hH : Pᗮ = H w w' := by
    rw [H, span_pair_eq u hu]
  have := volume_slice_congr K hH (s • w')
  rw [← this]
  unfold prof slice
  simp only [hJ]
  rfl

lemma radial_eq (hKk : IsCompact K) (u : P) (hu : ‖u‖ = 1) :
    radial K (u : E n) = (rayInt (prof K P o) u).toReal := by
  rw [rayInt_prof hKk u hu, radial]

lemma rayInt_ne_top (hKk : IsCompact K) (x : P) (hx : x ≠ 0) : rayInt (prof K P o) x ≠ ∞ := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u : P := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  have hxu : x = ‖x‖ • u := by
    rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
  rw [hxu, rayInt_smul _ _ hxn.ne', rayInt_prof hKk u hu]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  have hc := isCompact_preimage_add hKk (ℝ ∙ (u : E n))ᗮ 0
  simp only [zero_add] at hc
  exact hc.measure_lt_top.ne

/-- The planar profile satisfies the hypotheses of B3. -/
lemma profile (hn : 2 ≤ n) (hKc : Convex ℝ K) (hKk : IsCompact K) (hKs : ∀ x ∈ K, -x ∈ K) :
    Profile (n - 2) (prof K P o) (supp K P o) (gfun K P o) where
  convex := convex_supp hn hKc hKk
  symm x hx := by
    show 0 < prof K P o (-x)
    rw [prof_neg hKs]; exact hx
  concave := concaveOn_gfun hn hKc hKk
  pos _ hx := gfun_pos hKk hx
  eq := prof_eq hn hKk
  even := prof_neg hKs
  bdd := supp_bdd hKk
  fin := rayInt_ne_top hKk

end Facts

/-- **Busemann's theorem.** The intersection body of an origin-symmetric convex body is convex. -/
theorem main : A.Statement := by
  intro n hn K hKc hKk _ hKs'
  have hKs : ∀ x ∈ K, -x ∈ K := fun x hx => by
    rw [← hKs']; simpa using hx
  rintro _ ⟨u, hu, t, ht0, htr, rfl⟩ _ ⟨v, hv, t', ht0', htr', rfl⟩ a b ha hb hab
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨P, hP2, huP, hvP⟩ := exists_plane hn u v hu0
  have : Fact (Module.finrank ℝ P = 2) := ⟨hP2⟩
  have : Nontrivial P := Module.nontrivial_of_finrank_pos (by rw [hP2]; norm_num)
  let o : Orientation ℝ P (Fin 2) := (Module.finBasisOfFinrankEq ℝ P hP2).orientation
  have Pr := profile (o := o) hn hKc hKk hKs
  let U : P := ⟨u, huP⟩
  let V : P := ⟨v, hvP⟩
  have hU : ‖U‖ = 1 := hu
  have hV : ‖V‖ = 1 := hv
  have hx : t • U ∈ {x : P | ∃ w : P, ‖w‖ = 1 ∧ ∃ s : ℝ, 0 ≤ s ∧
      s ≤ (rayInt (prof K P o) w).toReal ∧ x = s • w} :=
    ⟨U, hU, t, ht0, by rw [← radial_eq hKk U hU]; exact htr, rfl⟩
  have hy : t' • V ∈ {x : P | ∃ w : P, ‖w‖ = 1 ∧ ∃ s : ℝ, 0 ≤ s ∧
      s ≤ (rayInt (prof K P o) w).toReal ∧ x = s • w} :=
    ⟨V, hV, t', ht0', by rw [← radial_eq hKk V hV]; exact htr', rfl⟩
  obtain ⟨w, hw, s, hs0, hsr, heq⟩ := Pr.convex_star_region hx hy ha hb hab
  refine ⟨(w : E n), hw, s, hs0, by rw [radial_eq hKk w hw]; exact hsr,
    ?_⟩
  have := congrArg (fun z : P => (z : E n)) heq
  simpa [U, V] using this

end TuriMath.Busemann
