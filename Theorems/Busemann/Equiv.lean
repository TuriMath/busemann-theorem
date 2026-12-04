import Theorems.Busemann.A
import Theorems.Busemann.B

/-!
# Busemann: A ↔ B (Euler)

Matching, hypothesis by hypothesis:
* `u⊥`: A uses `(ℝ ∙ u)ᗮ`, B uses `ker ⟪u, ·⟫`; these are the same submodule (`B.perp_eq`),
  so the radial functions agree (`radial_eq`) and hence the two intersection bodies agree.
* origin symmetry: A's `-K = K` ↔ B's `∀ x ∈ K, -x ∈ K` (`symm_iff`).
* convexity: A's `Convex ℝ` is B's spelled-out convex-combination condition (definitional).
-/

namespace TuriMath.Busemann

open MeasureTheory Pointwise

private lemma vol_congr {n : ℕ} (K : Set (A.E n)) {V W : Submodule ℝ (A.E n)} (h : V = W) :
    (volume (((↑) : V → A.E n) ⁻¹' K)).toReal = (volume (((↑) : W → A.E n) ⁻¹' K)).toReal := by
  subst h; rfl

private lemma radial_eq {n : ℕ} (K : Set (A.E n)) (u : A.E n) : B.ρ K u = A.radial K u := by
  exact vol_congr K (B.perp_eq u)

private lemma body_eq {n : ℕ} (K : Set (A.E n)) : B.IK K = A.intersectionBody K := by
  ext x
  simp only [B.IK, A.intersectionBody, radial_eq]

private lemma symm_iff {n : ℕ} (K : Set (A.E n)) : -K = K ↔ ∀ x, x ∈ K → -x ∈ K := by
  constructor
  · intro h x hx
    rw [← h]
    simpa using hx
  · intro h
    apply Set.Subset.antisymm
    · intro x hx
      simpa using h (-x) (Set.mem_neg.1 hx)
    · intro x hx
      exact Set.mem_neg.2 (h x hx)

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA n hn K hc hk hi hs
    have hconv := hA n hn K hc hk hi ((symm_iff K).2 hs)
    rw [← body_eq] at hconv
    intro x hx y hy a b ha hb hab
    exact hconv hx hy ha hb hab
  · intro hB n hn K hc hk hi hs
    have h := hB n hn K hc hk hi ((symm_iff K).1 hs)
    rw [← body_eq]
    intro x hx y hy a b ha hb hab
    exact h x hx y hy a b ha hb hab

end TuriMath.Busemann
