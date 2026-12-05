import Mathlib

/-!
# B3, scalar inequality (Euler)

Pointwise inequality behind Busemann's lemma (Kim–Yaskin–Zvavitch, arXiv:1006.1546, Thm 2, `p = 1`),
proved by a tangent-plane argument instead of Hölder.
-/

namespace TuriMath.Busemann.Lemmas

/-- One term: `m θ^(k+2) β^(-k) ≥ m ((k+2) c θ − k c β − c²)`. Stated multiplied out in `z = θ/β`. -/
lemma tangent_aux (k : ℕ) {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w) :
    (k + 2) * w * z - k * w - w ^ 2 ≤ z ^ (k + 2) := by
  set q : ℝ := z ^ (((k : ℝ) + 2) / 2) with hq
  have hq2 : q ^ 2 = z ^ (k + 2) := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    have : (((k : ℝ) + 2) / 2 * ((2 : ℕ) : ℝ)) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have hb : 1 + (((k : ℝ) + 2) / 2) * (z - 1) ≤ q := by
    have := one_add_mul_self_le_rpow_one_add (s := z - 1) (by linarith)
      (p := ((k : ℝ) + 2) / 2) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    simpa [hq] using this
  nlinarith [sq_nonneg (w - q), mul_le_mul_of_nonneg_left hb hw]

/-- Scalar inequality with `θ, β > 0`, `c ≥ 0`. -/
lemma tangent_ineq (k : ℕ) {θ β c : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hc : 0 ≤ c) :
    (k + 2) * c * θ - k * c * β - c ^ 2 ≤ θ ^ (k + 2) / β ^ k := by
  have h := tangent_aux k (z := θ / β) (w := c / β) (div_pos hθ hβ) (div_nonneg hc hβ.le)
  have hβk : 0 < β ^ k := pow_pos hβ k
  rw [le_div_iff₀ hβk]
  have e : (θ / β) ^ (k + 2) = θ ^ (k + 2) / β ^ k / β ^ 2 := by
    rw [div_pow]; field_simp; ring
  have := mul_le_mul_of_nonneg_left h (sq_nonneg β)
  have e2 : β ^ 2 * (((k:ℝ) + 2) * (c / β) * (θ / β) - k * (c / β) - (c / β) ^ 2)
      = (k + 2) * c * θ - k * c * β - c ^ 2 := by field_simp
  rw [e2, e] at this
  have e3 : β ^ 2 * (θ ^ (k + 2) / β ^ k / β ^ 2) = θ ^ (k + 2) / β ^ k := by
    field_simp
  rw [e3] at this
  rwa [le_div_iff₀ hβk] at this

/-- The key inequality: for `θ₁+θ₂ = 1`, `α_i > 0`, `m_i > 0`,
`(θ₁α₁+θ₂α₂)^k (θ₁² m₁/α₁^k + θ₂² m₂/α₂^k) ≥ 1/(1/m₁+1/m₂)`. -/
lemma key_ineq (k : ℕ) {θ₁ θ₂ α₁ α₂ m₁ m₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hθ : θ₁ + θ₂ = 1) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    1 / (1 / m₁ + 1 / m₂) ≤
      (θ₁ * α₁ + θ₂ * α₂) ^ k * (θ₁ ^ 2 * (m₁ / α₁ ^ k) + θ₂ ^ 2 * (m₂ / α₂ ^ k)) := by
  set X := θ₁ * α₁ + θ₂ * α₂ with hX
  have hXpos : 0 < X := by positivity
  set β₁ := θ₁ * α₁ / X
  set β₂ := θ₂ * α₂ / X
  have hβ₁ : 0 < β₁ := by positivity
  have hβ₂ : 0 < β₂ := by positivity
  have hβ : β₁ + β₂ = 1 := by
    simp only [β₁, β₂]; rw [← add_div, ← hX, div_self hXpos.ne']
  set S := 1 / m₁ + 1 / m₂ with hS
  have hSpos : 0 < S := by positivity
  set c₁ := 1 / (m₁ * S)
  set c₂ := 1 / (m₂ * S)
  have h1 := tangent_ineq k hθ₁ hβ₁ (c := c₁) (by positivity)
  have h2 := tangent_ineq k hθ₂ hβ₂ (c := c₂) (by positivity)
  -- rewrite the right-hand side as `m₁ θ₁^(k+2)/β₁^k + m₂ θ₂^(k+2)/β₂^k`
  have hrhs : (θ₁ * α₁ + θ₂ * α₂) ^ k * (θ₁ ^ 2 * (m₁ / α₁ ^ k) + θ₂ ^ 2 * (m₂ / α₂ ^ k))
      = m₁ * (θ₁ ^ (k + 2) / β₁ ^ k) + m₂ * (θ₂ ^ (k + 2) / β₂ ^ k) := by
    have e1 : α₁ = β₁ * X / θ₁ := by simp only [β₁]; field_simp
    have e2 : α₂ = β₂ * X / θ₂ := by simp only [β₂]; field_simp
    have t1 : X ^ k * (θ₁ ^ 2 * (m₁ / α₁ ^ k)) = m₁ * (θ₁ ^ (k + 2) / β₁ ^ k) := by
      rw [e1, div_pow, mul_pow]; field_simp; ring
    have t2 : X ^ k * (θ₂ ^ 2 * (m₂ / α₂ ^ k)) = m₂ * (θ₂ ^ (k + 2) / β₂ ^ k) := by
      rw [e2, div_pow, mul_pow]; field_simp; ring
    rw [← hX, mul_add, t1, t2]
  rw [hrhs]
  have hm1c : m₁ * c₁ = 1 / S := by simp only [c₁]; field_simp
  have hm2c : m₂ * c₂ = 1 / S := by simp only [c₂]; field_simp
  have s1 := mul_le_mul_of_nonneg_left h1 hm₁.le
  have s2 := mul_le_mul_of_nonneg_left h2 hm₂.le
  have hsum : m₁ * ((k + 2) * c₁ * θ₁ - k * c₁ * β₁ - c₁ ^ 2)
      + m₂ * ((k + 2) * c₂ * θ₂ - k * c₂ * β₂ - c₂ ^ 2) = 1 / S := by
    have a1 : m₁ * ((k + 2) * c₁ * θ₁ - k * c₁ * β₁ - c₁ ^ 2)
        = (1 / S) * ((k + 2) * θ₁ - k * β₁) - (1 / S) * c₁ := by
      rw [← hm1c]; ring
    have a2 : m₂ * ((k + 2) * c₂ * θ₂ - k * c₂ * β₂ - c₂ ^ 2)
        = (1 / S) * ((k + 2) * θ₂ - k * β₂) - (1 / S) * c₂ := by
      rw [← hm2c]; ring
    rw [a1, a2]
    have : c₁ + c₂ = 1 := by
      simp only [c₁, c₂]; rw [hS]; field_simp
    have hh : (1 / S) * ((k + 2) * θ₁ - k * β₁) + (1 / S) * ((k + 2) * θ₂ - k * β₂)
        = 2 * (1 / S) := by
      have : (k + 2) * θ₁ - k * β₁ + ((k + 2) * θ₂ - k * β₂) = 2 := by
        have : ((k:ℝ) + 2) * (θ₁ + θ₂) - k * (β₁ + β₂) = 2 := by rw [hθ, hβ]; ring
        linarith
      calc _ = (1 / S) * ((k + 2) * θ₁ - k * β₁ + ((k + 2) * θ₂ - k * β₂)) := by ring
        _ = _ := by rw [this]; ring
    have hc : (1 / S) * c₁ + (1 / S) * c₂ = 1 / S := by
      rw [← mul_add, this, mul_one]
    linarith
  calc 1 / (1 / m₁ + 1 / m₂) = 1 / S := rfl
    _ ≤ _ := by linarith
