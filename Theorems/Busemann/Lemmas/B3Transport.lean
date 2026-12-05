import Mathlib
import Theorems.Busemann.Lemmas.B3Ineq

/-!
# B3, the mass-transport step (Euler)

One-variable analysis behind Busemann's lemma (Kim–Yaskin–Zvavitch, arXiv:1006.1546, Thm 2 with
`p = 1`): two positive continuous profiles `a_i = g_i ^ k` on `(0, ρ_i)` are matched by equal
mass fraction `t ∈ (0,1)`, the harmonic combination `r = r₁ r₂ /(r₁ + r₂)` is integrated by change
of variables, and the scalar inequality `key_ineq` bounds the integrand below by a constant.
-/

namespace TuriMath.Busemann.Lemmas

open MeasureTheory Set Filter Topology

/-- Quantile function of the profile `g ^ k` on `(0, ρ)`: it matches mass fraction `t` with a point
`r t`, `StrictMonoOn`, with derivative `m / g (r t) ^ k`, where `m = ∫_{(0,ρ)} g ^ k`. -/
theorem ray_inverse (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {g : ℝ → ℝ}
    (hc : ContinuousOn g (Ioo 0 ρ)) (hp : ∀ s ∈ Ioo 0 ρ, 0 < g s)
    (hi : IntegrableOn (fun s => g s ^ k) (Ioo 0 ρ)) :
    0 < ∫ s in Ioo 0 ρ, g s ^ k ∧
    ∃ r : ℝ → ℝ, (∀ t ∈ Ioo (0 : ℝ) 1, r t ∈ Ioo 0 ρ) ∧ StrictMonoOn r (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt r ((∫ s in Ioo 0 ρ, g s ^ k) / g (r t) ^ k) t := by
  set a : ℝ → ℝ := fun s => g s ^ k with ha
  have hac : ContinuousOn a (Ioo 0 ρ) := hc.pow k
  have hap : ∀ s ∈ Ioo 0 ρ, 0 < a s := fun s hs => pow_pos (hp s hs) k
  set m : ℝ := ∫ s in Ioo 0 ρ, a s with hm
  have hmpos : 0 < m := by
    rw [hm, setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => (hap s hs).le)) hi]
    have : Function.support a ∩ Ioo 0 ρ = Ioo 0 ρ := by
      ext s; constructor
      · exact fun h => h.2
      · exact fun h => ⟨(hap s h).ne', h⟩
    rw [this]; simp [hρ]
  refine ⟨hmpos, ?_⟩
  have hIoc : IntegrableOn a (Ioc 0 ρ) := (integrableOn_Ioc_iff_integrableOn_Ioo).2 hi
  have hIcc : IntegrableOn a (Icc 0 ρ) := (integrableOn_Icc_iff_integrableOn_Ioo).2 hi
  have hII : ∀ s ∈ Icc 0 ρ, IntervalIntegrable a volume 0 s := by
    intro s hs
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
    exact hIoc.mono_set (Ioc_subset_Ioc_right hs.2)
  set N : ℝ → ℝ := fun x => (∫ t in (0 : ℝ)..x, a t) / m with hN
  have hNd : ∀ s ∈ Ioo 0 ρ, HasDerivAt N (a s / m) s := by
    intro s hs
    have h1 := intervalIntegral.integral_hasDerivAt_right (hII s ⟨hs.1.le, hs.2.le⟩)
      (hac.stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hac.continuousAt (Ioo_mem_nhds hs.1 hs.2))
    exact h1.div_const m
  have hNc : ContinuousOn N (Icc 0 ρ) := by
    have := intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn a (uIcc 0 ρ) from by rwa [uIcc_of_le hρ.le])
    rw [uIcc_of_le hρ.le] at this
    exact this.div_const m
  have hNmono : StrictMonoOn N (Icc 0 ρ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 ρ) hNc ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hNd x hx).deriv]
    exact div_pos (hap x hx) hmpos
  have hN0 : N 0 = 0 := by simp [hN]
  have hNρ : N ρ = 1 := by
    simp only [hN]
    rw [intervalIntegral.integral_of_le hρ.le, integral_Ioc_eq_integral_Ioo, ← hm]
    exact div_self hmpos.ne'
  have hsurj : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo 0 ρ, N s = t := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hρ.le hNc
      (show t ∈ Icc (N 0) (N ρ) from ⟨by rw [hN0]; exact ht.1.le, by rw [hNρ]; exact ht.2.le⟩)
    refine ⟨s, ⟨?_, ?_⟩, hst⟩
    · rcases hs.1.eq_or_lt with h | h
      · exfalso; rw [← h, hN0] at hst; linarith [ht.1]
      · exact h
    · rcases hs.2.eq_or_lt with h | h
      · exfalso; rw [h, hNρ] at hst; linarith [ht.2]
      · exact h
  have hinj : InjOn N (Ioo 0 ρ) := hNmono.injOn.mono Ioo_subset_Icc_self
  set r : ℝ → ℝ := Function.invFunOn N (Ioo 0 ρ) with hr
  have hr1 : ∀ t ∈ Ioo (0 : ℝ) 1, r t ∈ Ioo 0 ρ ∧ N (r t) = t := fun t ht =>
    Function.invFunOn_pos (hsurj t ht)
  have hrmono : StrictMonoOn r (Ioo 0 1) := by
    intro t ht t' ht' htt'
    by_contra hcon
    push Not at hcon
    have := hNmono.monotoneOn (Ioo_subset_Icc_self (hr1 t' ht').1)
      (Ioo_subset_Icc_self (hr1 t ht).1) hcon
    rw [(hr1 t ht).2, (hr1 t' ht').2] at this
    linarith
  have hrange : r '' Ioo 0 1 = Ioo 0 ρ := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩; exact (hr1 t ht).1
    · intro hs
      have hs' : s ∈ Icc 0 ρ := Ioo_subset_Icc_self hs
      have h0 : N 0 < N s := hNmono ⟨le_rfl, hρ.le⟩ hs' hs.1
      have h1 : N s < N ρ := hNmono hs' ⟨hρ.le, le_rfl⟩ hs.2
      rw [hN0] at h0; rw [hNρ] at h1
      refine ⟨N s, ⟨h0, h1⟩, ?_⟩
      exact hinj (hr1 _ ⟨h0, h1⟩).1 hs (hr1 _ ⟨h0, h1⟩).2
  refine ⟨r, fun t ht => (hr1 t ht).1, hrmono, ?_⟩
  intro t ht
  have hcont : ContinuousAt r t :=
    continuousAt_of_monotoneOn_of_image_mem_nhds hrmono.monotoneOn
      (Ioo_mem_nhds ht.1 ht.2) (by rw [hrange]; exact isOpen_Ioo.mem_nhds (hr1 t ht).1)
  have hev : ∀ᶠ y in 𝓝 t, N (r y) = y := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy using (hr1 y hy).2
  have hd := HasDerivAt.of_local_left_inverse hcont (hNd _ (hr1 t ht).1)
    (div_pos (hap _ (hr1 t ht).1) hmpos).ne' hev
  rw [inv_div] at hd
  exact hd

open scoped ENNReal in
/-- **Transport step.** Let `g₁, g₂` be positive and continuous on `(0,ρ₁)`, `(0,ρ₂)` with
integrable `k`-th powers, of masses `m₁, m₂`. If `G` dominates the weighted means
`θ₁ g₁(s₁) + θ₂ g₂(s₂)` at the harmonic point `s₁ s₂/(s₁+s₂)` (weights `θ₁ = s₂/(s₁+s₂)`,
`θ₂ = s₁/(s₁+s₂)`), then `∫_{(0,∞)} G ^ k ≥ 1/(1/m₁+1/m₂)`. -/
theorem transport (k : ℕ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) {g₁ g₂ : ℝ → ℝ} {𝒜 : ℝ → ℝ≥0∞}
    (hc₁ : ContinuousOn g₁ (Ioo 0 ρ₁)) (hc₂ : ContinuousOn g₂ (Ioo 0 ρ₂))
    (hp₁ : ∀ s ∈ Ioo 0 ρ₁, 0 < g₁ s) (hp₂ : ∀ s ∈ Ioo 0 ρ₂, 0 < g₂ s)
    (hi₁ : IntegrableOn (fun s => g₁ s ^ k) (Ioo 0 ρ₁))
    (hi₂ : IntegrableOn (fun s => g₂ s ^ k) (Ioo 0 ρ₂))
    (h𝒜 : ∀ s₁ ∈ Ioo 0 ρ₁, ∀ s₂ ∈ Ioo 0 ρ₂,
      ENNReal.ofReal ((s₂ / (s₁ + s₂) * g₁ s₁ + s₁ / (s₁ + s₂) * g₂ s₂) ^ k) ≤
        𝒜 (s₁ * s₂ / (s₁ + s₂))) :
    ENNReal.ofReal (1 / (1 / (∫ s in Ioo 0 ρ₁, g₁ s ^ k) + 1 / ∫ s in Ioo 0 ρ₂, g₂ s ^ k)) ≤
      ∫⁻ σ in Ioi (0 : ℝ), 𝒜 σ := by
  obtain ⟨hm₁, r₁, hr₁, hmono₁, hd₁⟩ := ray_inverse k hρ₁ hc₁ hp₁ hi₁
  obtain ⟨hm₂, r₂, hr₂, hmono₂, hd₂⟩ := ray_inverse k hρ₂ hc₂ hp₂ hi₂
  set m₁ := ∫ s in Ioo 0 ρ₁, g₁ s ^ k with hm₁def
  set m₂ := ∫ s in Ioo 0 ρ₂, g₂ s ^ k with hm₂def
  set r : ℝ → ℝ := fun t => r₁ t * r₂ t / (r₁ t + r₂ t) with hr
  set r' : ℝ → ℝ := fun t =>
    (r₂ t / (r₁ t + r₂ t)) ^ 2 * (m₁ / g₁ (r₁ t) ^ k) +
      (r₁ t / (r₁ t + r₂ t)) ^ 2 * (m₂ / g₂ (r₂ t) ^ k) with hr'
  have hpos₁ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < r₁ t := fun t ht => (hr₁ t ht).1
  have hpos₂ : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < r₂ t := fun t ht => (hr₂ t ht).1
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt r (r' t) t := by
    intro t ht
    have h1 := hd₁ t ht
    have h2 := hd₂ t ht
    have hs : r₁ t + r₂ t ≠ 0 := (add_pos (hpos₁ t ht) (hpos₂ t ht)).ne'
    have := ((h1.mul h2).div (h1.add h2) hs)
    refine this.congr_deriv ?_
    simp only [hr', Pi.mul_apply, Pi.add_apply]
    field_simp
    ring
  have hr'pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < r' t := by
    intro t ht
    have a1 := hpos₁ t ht
    have a2 := hpos₂ t ht
    have b1 : 0 < g₁ (r₁ t) := hp₁ _ (hr₁ t ht)
    have b2 : 0 < g₂ (r₂ t) := hp₂ _ (hr₂ t ht)
    simp only [hr']
    positivity
  have hrmono : StrictMonoOn r (Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hderiv t ht).deriv]
      exact hr'pos t ht
  have hCV := lintegral_image_eq_lintegral_abs_deriv_mul (f := r) (f' := r')
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hrmono.injOn
    𝒜
  have himg : r '' Ioo 0 1 ⊆ Ioi 0 := by
    rintro _ ⟨t, ht, rfl⟩
    have e1 := hpos₁ t ht
    have e2 := hpos₂ t ht
    exact div_pos (mul_pos e1 e2) (add_pos e1 e2)
  show ENNReal.ofReal (1 / (1 / m₁ + 1 / m₂)) ≤ _
  calc ENNReal.ofReal (1 / (1 / m₁ + 1 / m₂))
      = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 / m₁ + 1 / m₂)) := by
        simp
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |r' t| * 𝒜 (r t) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        have a1 := hpos₁ t ht
        have a2 := hpos₂ t ht
        have h1 : g₁ (r₁ t) ∈ Ioi (0:ℝ) := hp₁ _ (hr₁ t ht)
        have h2 : g₂ (r₂ t) ∈ Ioi (0:ℝ) := hp₂ _ (hr₂ t ht)
        have hθsum : r₂ t / (r₁ t + r₂ t) + r₁ t / (r₁ t + r₂ t) = 1 := by
          field_simp; ring
        have hX : 0 < r₂ t / (r₁ t + r₂ t) * g₁ (r₁ t) + r₁ t / (r₁ t + r₂ t) * g₂ (r₂ t) := by
          have h1' : (0:ℝ) < g₁ (r₁ t) := h1
          have h2' : (0:ℝ) < g₂ (r₂ t) := h2
          positivity
        have hA := h𝒜 (r₁ t) (hr₁ t ht) (r₂ t) (hr₂ t ht)
        have key := key_ineq k (θ₁ := r₂ t / (r₁ t + r₂ t)) (θ₂ := r₁ t / (r₁ t + r₂ t))
          (α₁ := g₁ (r₁ t)) (α₂ := g₂ (r₂ t)) (m₁ := m₁) (m₂ := m₂) (by positivity)
          (by positivity) hθsum h1 h2 hm₁ hm₂
        rw [abs_of_pos (hr'pos t ht)]
        calc ENNReal.ofReal (1 / (1 / m₁ + 1 / m₂))
            ≤ ENNReal.ofReal (r' t * (r₂ t / (r₁ t + r₂ t) * g₁ (r₁ t) +
                r₁ t / (r₁ t + r₂ t) * g₂ (r₂ t)) ^ k) := by
              apply ENNReal.ofReal_le_ofReal
              refine key.trans (le_of_eq ?_)
              simp only [hr']; ring
          _ = ENNReal.ofReal (r' t) * ENNReal.ofReal ((r₂ t / (r₁ t + r₂ t) * g₁ (r₁ t) +
                r₁ t / (r₁ t + r₂ t) * g₂ (r₂ t)) ^ k) := ENNReal.ofReal_mul (hr'pos t ht).le
          _ ≤ ENNReal.ofReal (r' t) * 𝒜 (r t) := mul_le_mul_right hA _
    _ = ∫⁻ σ in r '' Ioo 0 1, 𝒜 σ := hCV.symm
    _ ≤ ∫⁻ σ in Ioi (0 : ℝ), 𝒜 σ := lintegral_mono_set himg

end TuriMath.Busemann.Lemmas
