import Mathlib
import Theorems.Busemann.Lemmas.B3Transport

/-!
# Lemma B3: Busemann's convexity lemma in the plane (Euler, issue #6)

**Pinned form** (`Profile.convex_star_region`, `Profile.convex_region`). Let `V` be a real vector
space (an inner product space for the star-region form), `k : ℕ` (take `k = n - 2`), `D ⊆ V` a
convex, origin-symmetric set, `g : V → ℝ` concave on `D` and positive on `D`, and
`A x = g x ^ k` for `x ∈ D`, `A x = 0` otherwise (so `A ^ (1/k)` is concave on its support `D`;
for `k = 0`, `A` is the indicator of `D`). Assume `A` is even, `D` is bounded along every line
through `0` (direction `u ≠ 0`), and `r u = ∫⁻_ℝ A (s u) ds` is finite for all `u ≠ 0`
(`Profile`). Then the set
`{x | x = 0 ∨ 1 ≤ r x}` is convex, and (inner product space, `Nontrivial V`) it equals
`{t u : ‖u‖ = 1, 0 ≤ t ≤ r u}`, which is therefore convex.

No planarity of `V` is used: the proof only looks at the plane spanned by two vectors. Method:
Kim–Yaskin–Zvavitch, arXiv:1006.1546, proof of Thm 2 (`p = 1`), i.e. mass transport between two
rays and a change of variables, with the Hölder step replaced by a tangent-plane inequality
(`B3Ineq`). The statement is not applied to the locked statements A, B, Equiv, nor changes them.
-/

namespace TuriMath.Busemann.Lemmas

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

section Ray

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The integral of `A` along the line through `0` in direction `x`. -/
noncomputable def rayInt (A : V → ℝ≥0∞) (x : V) : ℝ≥0∞ := ∫⁻ s : ℝ, A (s • x)

lemma rayInt_eq_two_mul (A : V → ℝ≥0∞) (hA : ∀ x, A (-x) = A x) (x : V) :
    rayInt A x = 2 * ∫⁻ s in Ioi (0 : ℝ), A (s • x) := by
  unfold rayInt
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0:ℝ))), two_mul]
  congr 1
  have hc : (Ioi (0:ℝ))ᶜ = Iic 0 := by ext; simp
  rw [hc, ← setLIntegral_congr Iio_ae_eq_Iic]
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ))
  have := hneg.setLIntegral_comp_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
    (fun s : ℝ => A (s • x)) (Ioi (0:ℝ))
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0:ℝ) = Iio 0 := by ext; simp
  rw [hpre] at this
  rw [← this]
  refine setLIntegral_congr_fun measurableSet_Iio fun s _ => ?_
  simp [neg_smul, hA]

lemma rayInt_smul (A : V → ℝ≥0∞) (x : V) {c : ℝ} (hc : c ≠ 0) :
    rayInt A (c • x) = ENNReal.ofReal |c⁻¹| * rayInt A x := by
  unfold rayInt
  have hemb := (Homeomorph.mulLeft₀ c hc).measurableEmbedding
  have hmap : Measure.map (fun s : ℝ => c * s) volume = ENNReal.ofReal |c⁻¹| • volume :=
    Real.map_volume_mul_left hc
  have := hemb.lintegral_map (μ := volume) (fun s : ℝ => A (s • x))
  have h2 : (⇑(Homeomorph.mulLeft₀ c hc)) = fun s : ℝ => c * s := rfl
  rw [h2, hmap, lintegral_smul_measure] at this
  simp only [smul_eq_mul] at this
  rw [this]
  refine lintegral_congr fun s => ?_
  rw [mul_smul, smul_comm]

/-- Hypotheses of Busemann's planar lemma, bundled. -/
structure Profile (k : ℕ) (A : V → ℝ≥0∞) (D : Set V) (g : V → ℝ) : Prop where
  convex : Convex ℝ D
  symm : ∀ x ∈ D, -x ∈ D
  concave : ConcaveOn ℝ D g
  pos : ∀ x ∈ D, 0 < g x
  eq : ∀ x, A x = if x ∈ D then ENNReal.ofReal (g x) ^ k else 0
  even : ∀ x, A (-x) = A x
  bdd : ∀ x : V, x ≠ 0 → ∃ R : ℝ, ∀ s : ℝ, R < s → s • x ∉ D
  fin : ∀ x, x ≠ 0 → rayInt A x ≠ ∞

variable {k : ℕ} {A : V → ℝ≥0∞} {D : Set V} {g : V → ℝ}

lemma Profile.zero_mem (P : Profile k A D g) {x : V} (hx : x ∈ D) : (0 : V) ∈ D := by
  have := P.convex hx (P.symm x hx) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  simpa using this

/-- Facts about `A` along the line through `0` in direction `u` (when its integral is nonzero). -/
lemma Profile.ray_facts (P : Profile k A D g) (u : V) (hu0 : u ≠ 0) (hu : 0 < rayInt A u) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ s : ℝ, |s| < ρ → s • u ∈ D) ∧ (∀ s : ℝ, ρ < s → A (s • u) = 0) ∧
      ContinuousOn (fun s : ℝ => g (s • u)) (Ioo 0 ρ) ∧
      IntegrableOn (fun s : ℝ => g (s • u) ^ k) (Ioo 0 ρ) ∧
      rayInt A u = ENNReal.ofReal (2 * ∫ s in Ioo 0 ρ, g (s • u) ^ k) := by
  set J : Set ℝ := {s | 0 < s ∧ s • u ∈ D} with hJ
  have hne : J.Nonempty := by
    by_contra hJe
    rw [not_nonempty_iff_eq_empty] at hJe
    have h0 : ∫⁻ s in Ioi (0:ℝ), A (s • u) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ≥0∞)) ?_]
      · simp
      · intro s hs
        have : s • u ∉ D := fun h => by
          have : s ∈ J := ⟨hs, h⟩
          rw [hJe] at this; exact this
        show A (s • u) = 0
        rw [P.eq, if_neg this]
    rw [rayInt_eq_two_mul A P.even, h0] at hu
    simp at hu
  have hne' := hne
  obtain ⟨s0, hs0, hs0D⟩ := hne
  have h0D : (0 : V) ∈ D := P.zero_mem hs0D
  obtain ⟨R, hR⟩ := P.bdd u hu0
  have hbdd : BddAbove J := ⟨R, fun s hs => by
    by_contra h; push Not at h; exact hR s h hs.2⟩
  set ρ := sSup J with hρ
  have hρpos : 0 < ρ := lt_of_lt_of_le hs0 (le_csSup hbdd ⟨hs0, hs0D⟩)
  have hdown : ∀ s : ℝ, 0 < s → s < ρ → s • u ∈ D := by
    intro s hs hsρ
    obtain ⟨s', hs'J, hss'⟩ := exists_lt_of_lt_csSup hne' hsρ
    have hmem := P.convex.smul_mem_of_zero_mem h0D hs'J.2
      (t := s / s') ⟨div_nonneg hs.le (hs'J.1.le), (div_le_one hs'J.1).2 hss'.le⟩
    rwa [smul_smul, div_mul_cancel₀ _ hs'J.1.ne'] at hmem
  have habs : ∀ s : ℝ, |s| < ρ → s • u ∈ D := by
    intro s hs
    rcases lt_trichotomy s 0 with h | h | h
    · have := hdown (-s) (by linarith) (by rw [abs_of_neg h] at hs; linarith)
      have h2 := P.symm _ this
      simpa [neg_smul] using h2
    · subst h; simpa using h0D
    · exact hdown s h (by rwa [abs_of_pos h] at hs)
  have hbeyond : ∀ s : ℝ, ρ < s → A (s • u) = 0 := by
    intro s hs
    have : s • u ∉ D := fun h => absurd (le_csSup hbdd ⟨hρpos.trans hs, h⟩) (not_le.2 hs)
    rw [P.eq, if_neg this]
  have hconc : ConcaveOn ℝ (Ioo (-ρ) ρ) (fun s : ℝ => g (s • u)) := by
    have := P.concave.comp_linearMap (LinearMap.toSpanSingleton ℝ V u)
    refine (this.subset ?_ (convex_Ioo _ _))
    intro s hs
    show s • u ∈ D
    exact habs s (abs_lt.2 hs)
  have hcont : ContinuousOn (fun s : ℝ => g (s • u)) (Ioo 0 ρ) :=
    (hconc.continuousOn isOpen_Ioo).mono (Ioo_subset_Ioo_left (by linarith))
  have hposg : ∀ s ∈ Ioo 0 ρ, 0 < g (s • u) := fun s hs => P.pos _ (hdown s hs.1 hs.2)
  have hAeq : ∀ s ∈ Ioo 0 ρ, A (s • u) = ENNReal.ofReal (g (s • u) ^ k) := by
    intro s hs
    rw [P.eq, if_pos (hdown s hs.1 hs.2), ENNReal.ofReal_pow (hposg s hs).le]
  have hhalf : ∫⁻ s in Ioi (0:ℝ), A (s • u) = ∫⁻ s in Ioo 0 ρ, ENNReal.ofReal (g (s • u) ^ k) := by
    rw [← Ioc_union_Ioi_eq_Ioi hρpos.le, lintegral_union measurableSet_Ioi
      (Ioc_disjoint_Ioi le_rfl)]
    have hz : ∫⁻ s in Ioi ρ, A (s • u) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ≥0∞)) ?_]
      · simp
      · intro s hs; exact hbeyond s hs
    rw [hz, add_zero, ← setLIntegral_congr Ioo_ae_eq_Ioc]
    exact setLIntegral_congr_fun measurableSet_Ioo hAeq
  have hfin : ∫⁻ s in Ioo 0 ρ, ENNReal.ofReal (g (s • u) ^ k) ≠ ∞ := by
    have := P.fin u hu0
    rw [rayInt_eq_two_mul A P.even, hhalf] at this
    intro h; rw [h] at this; simp at this
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 ρ)] fun s : ℝ => g (s • u) ^ k :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => (pow_pos (hposg s hs) k).le
  have hint : IntegrableOn (fun s : ℝ => g (s • u) ^ k) (Ioo 0 ρ) :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((hcont.pow k).aestronglyMeasurable measurableSet_Ioo) hnn).1 hfin
  refine ⟨ρ, hρpos, habs, hbeyond, hcont, hint, ?_⟩
  rw [rayInt_eq_two_mul A P.even, hhalf, ENNReal.ofReal_mul (by norm_num),
    ofReal_integral_eq_lintegral_ofReal hint hnn]
  simp


/-- **Subadditivity of `1/Φ`** along the line through `a` and `b` (the heart of B3): if `A`'s ray
integrals `Φ a, Φ b` are nonzero then `1/Φ(a+b) ≤ 1/Φ a + 1/Φ b`. -/
lemma Profile.inv_rayInt_add_le (P : Profile k A D g) (a b : V) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : 0 < rayInt A a) (hb : 0 < rayInt A b) :
    (rayInt A (a + b))⁻¹ ≤ (rayInt A a)⁻¹ + (rayInt A b)⁻¹ := by
  obtain ⟨ρa, hρa, hDa, -, hca, hia, hra⟩ := P.ray_facts a ha0 ha
  obtain ⟨ρb, hρb, hDb, -, hcb, hib, hrb⟩ := P.ray_facts b hb0 hb
  set ma := ∫ s in Ioo 0 ρa, g (s • a) ^ k with hma
  set mb := ∫ s in Ioo 0 ρb, g (s • b) ^ k with hmb
  have hma0 : 0 < ma := by
    have := ha; rw [hra, ENNReal.ofReal_pos] at this; linarith
  have hmb0 : 0 < mb := by
    have := hb; rw [hrb, ENNReal.ofReal_pos] at this; linarith
  have hposa : ∀ s ∈ Ioo 0 ρa, 0 < g (s • a) := fun s hs =>
    P.pos _ (hDa s (by rw [abs_of_pos hs.1]; exact hs.2))
  have hposb : ∀ s ∈ Ioo 0 ρb, 0 < g (s • b) := fun s hs =>
    P.pos _ (hDb s (by rw [abs_of_pos hs.1]; exact hs.2))
  have htr := transport k hρa hρb hca hcb hposa hposb hia hib
    (𝒜 := fun σ => A (σ • (a + b))) (by
      intro s₁ hs₁ s₂ hs₂
      have hp : s₁ • a ∈ D := hDa s₁ (by rw [abs_of_pos hs₁.1]; exact hs₁.2)
      have hq : s₂ • b ∈ D := hDb s₂ (by rw [abs_of_pos hs₂.1]; exact hs₂.2)
      have hsum : 0 < s₁ + s₂ := add_pos hs₁.1 hs₂.1
      have hθ1 : 0 ≤ s₂ / (s₁ + s₂) := div_nonneg hs₂.1.le hsum.le
      have hθ2 : 0 ≤ s₁ / (s₁ + s₂) := div_nonneg hs₁.1.le hsum.le
      have hθ : s₂ / (s₁ + s₂) + s₁ / (s₁ + s₂) = 1 := by field_simp; ring
      have hz : (s₂ / (s₁ + s₂)) • (s₁ • a) + (s₁ / (s₁ + s₂)) • (s₂ • b) =
          (s₁ * s₂ / (s₁ + s₂)) • (a + b) := by
        rw [smul_smul, smul_smul, smul_add]
        congr 2 <;> field_simp
      have hzD := P.convex hp hq hθ1 hθ2 hθ
      rw [hz] at hzD
      have hge := P.concave.2 hp hq hθ1 hθ2 hθ
      rw [hz] at hge
      have hX : 0 < s₂ / (s₁ + s₂) * g (s₁ • a) + s₁ / (s₁ + s₂) * g (s₂ • b) := by
        have h1 := hposa s₁ hs₁
        have h2 := hposb s₂ hs₂
        have : 0 < s₂ / (s₁ + s₂) := div_pos hs₂.1 hsum
        have : 0 < s₁ / (s₁ + s₂) := div_pos hs₁.1 hsum
        positivity
      simp only [smul_eq_mul] at hge
      show ENNReal.ofReal _ ≤ A _
      rw [P.eq, if_pos hzD, ← ENNReal.ofReal_pow (hX.le.trans hge)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hX.le hge k))
  set c := 1 / (1 / ma + 1 / mb) with hc
  have hcpos : 0 < c := by positivity
  have h1 : ENNReal.ofReal (2 * c) ≤ rayInt A (a + b) := by
    rw [rayInt_eq_two_mul A P.even, ENNReal.ofReal_mul (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]
    exact mul_le_mul_right htr _
  calc (rayInt A (a + b))⁻¹ ≤ (ENNReal.ofReal (2 * c))⁻¹ := ENNReal.inv_le_inv.2 h1
    _ = ENNReal.ofReal ((2 * c)⁻¹) := (ENNReal.ofReal_inv_of_pos (by positivity)).symm
    _ = ENNReal.ofReal ((2 * ma)⁻¹ + (2 * mb)⁻¹) := by
        congr 1; rw [hc]; field_simp
    _ = (rayInt A a)⁻¹ + (rayInt A b)⁻¹ := by
        rw [hra, hrb, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]

lemma Profile.inv_rayInt_add_le' (P : Profile k A D g) (a b : V) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (rayInt A (a + b))⁻¹ ≤ (rayInt A a)⁻¹ + (rayInt A b)⁻¹ := by
  rcases eq_or_ne (rayInt A a) 0 with h | h
  · rw [h]; simp
  rcases eq_or_ne (rayInt A b) 0 with h' | h'
  · rw [h']; simp
  exact P.inv_rayInt_add_le a b ha0 hb0 (pos_iff_ne_zero.2 h) (pos_iff_ne_zero.2 h')

/-- Scaling: `(Φ (c x))⁻¹ = |c| (Φ x)⁻¹`. -/
lemma Profile.inv_rayInt_smul (_P : Profile k A D g) (x : V) {c : ℝ} (hc : 0 < c) :
    (rayInt A (c • x))⁻¹ = ENNReal.ofReal c * (rayInt A x)⁻¹ := by
  rw [rayInt_smul A x hc.ne', abs_of_pos (inv_pos.2 hc),
    ENNReal.mul_inv (Or.inl (by simpa using hc)) (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_inv_of_pos hc, inv_inv]

/-- **Busemann's lemma in the plane (B3), abstract form.** The set `{x | x = 0 ∨ 1 ≤ ∫ A(s x) ds}`
is convex. -/
theorem Profile.convex_region (P : Profile k A D g) :
    Convex ℝ {x : V | x = 0 ∨ 1 ≤ rayInt A x} := by
  intro x hx y hy a b ha hb hab
  show a • x + b • y = 0 ∨ 1 ≤ rayInt A (a • x + b • y)
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; simpa using hy
  rcases hb.eq_or_lt with rfl | hb'
  · have : a = 1 := by linarith
    subst this; simpa using hx
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have scale : ∀ (z : V) (c : ℝ), 0 < c → c ≤ 1 → 1 ≤ rayInt A z → 1 ≤ rayInt A (c • z) := by
    intro z c hc hc1 hz
    rw [rayInt_smul A z hc.ne', abs_of_pos (inv_pos.2 hc)]
    calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal c⁻¹ * 1 := by
          rw [mul_one, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (one_le_inv₀ hc |>.2 hc1)
      _ ≤ _ := mul_le_mul_right hz _
  replace hx : x = 0 ∨ (x ≠ 0 ∧ 1 ≤ rayInt A x) := by
    by_cases h : x = 0
    · exact Or.inl h
    · exact Or.inr ⟨h, hx.resolve_left h⟩
  replace hy : y = 0 ∨ (y ≠ 0 ∧ 1 ≤ rayInt A y) := by
    by_cases h : y = 0
    · exact Or.inl h
    · exact Or.inr ⟨h, hy.resolve_left h⟩
  rcases hx with rfl | ⟨hx0, hx⟩
  · rcases hy with rfl | ⟨-, hy⟩
    · left; simp
    · right; simpa using scale y b hb' hb1 hy
  rcases hy with rfl | ⟨hy0, hy⟩
  · right; simpa using scale x a ha' ha1 hx
  right
  have hxpos : 0 < rayInt A (a • x) := by
    have := scale x a ha' ha1 hx; exact lt_of_lt_of_le one_pos this
  have hypos : 0 < rayInt A (b • y) := by
    have := scale y b hb' hb1 hy; exact lt_of_lt_of_le one_pos this
  have key := P.inv_rayInt_add_le (a • x) (b • y) (smul_ne_zero ha'.ne' hx0)
    (smul_ne_zero hb'.ne' hy0) hxpos hypos
  rw [Profile.inv_rayInt_smul P x ha', Profile.inv_rayInt_smul P y hb'] at key
  have h1 : (rayInt A x)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hx
  have h2 : (rayInt A y)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hy
  have : (rayInt A (a • x + b • y))⁻¹ ≤ 1 := by
    calc _ ≤ _ := key
      _ ≤ ENNReal.ofReal a * 1 + ENNReal.ofReal b * 1 :=
          add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)
      _ = 1 := by
          rw [mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  exact ENNReal.inv_le_one.1 this

end Ray

section Star

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]
variable {k : ℕ} {A : V → ℝ≥0∞} {D : Set V} {g : V → ℝ}

/-- The star region `{t u : ‖u‖ = 1, 0 ≤ t ≤ r(u)}` with `r u = ∫ A(s u) ds` equals
`{x | x = 0 ∨ 1 ≤ ∫ A(s x) ds}`. -/
lemma star_region_eq (P : Profile k A D g) :
    {x : V | ∃ u : V, ‖u‖ = 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ (rayInt A u).toReal ∧ x = t • u} =
      {x : V | x = 0 ∨ 1 ≤ rayInt A x} := by
  ext x
  constructor
  · rintro ⟨u, hu, t, ht0, htr, rfl⟩
    rcases ht0.eq_or_lt with rfl | ht
    · left; simp
    · right
      rw [rayInt_smul A u ht.ne', abs_of_pos (inv_pos.2 ht)]
      have hle : ENNReal.ofReal t ≤ rayInt A u :=
        (ENNReal.ofReal_le_iff_le_toReal
          (P.fin u (by rintro rfl; simp at hu))).2 htr
      calc (1 : ℝ≥0∞) = ENNReal.ofReal t⁻¹ * ENNReal.ofReal t := by
            rw [← ENNReal.ofReal_mul (inv_pos.2 ht).le, inv_mul_cancel₀ ht.ne',
              ENNReal.ofReal_one]
        _ ≤ _ := mul_le_mul_right hle _
  · intro h
    by_cases hx0 : x = 0
    · subst hx0
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨(‖v‖⁻¹) • v, ?_, 0, le_rfl, ENNReal.toReal_nonneg, by simp⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    · have hx : 1 ≤ rayInt A x := h.resolve_left hx0
      have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      refine ⟨(‖x‖⁻¹) • x, ?_, ‖x‖, hn.le, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      · rw [rayInt_smul A x (inv_pos.2 hn).ne', inv_inv, abs_of_pos hn]
        have : ENNReal.ofReal ‖x‖ ≤ ENNReal.ofReal ‖x‖ * rayInt A x := by
          calc _ = ENNReal.ofReal ‖x‖ * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_right hx _
        refine (ENNReal.ofReal_le_iff_le_toReal ?_).1 this
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P.fin x hx0)
      · rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- **Busemann's convexity lemma in the plane (B3).** Pinned form: see the module docstring. The
region `{t u : ‖u‖ = 1, 0 ≤ t ≤ r(u)}`, `r(u) = ∫_ℝ A(s u) ds`, is convex. -/
theorem Profile.convex_star_region (P : Profile k A D g) :
    Convex ℝ {x : V | ∃ u : V, ‖u‖ = 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ (rayInt A u).toReal ∧ x = t • u} := by
  rw [star_region_eq P]
  exact P.convex_region

end Star

end TuriMath.Busemann.Lemmas
