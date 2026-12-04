import Theorems.Busemann.A
import Theorems.Busemann.B

/-!
# Busemann: A ↔ B (Euler)

A phrases "convex body in S⊥ with boundary C" through the subtype `Sᗮ` (interior/frontier of the
preimage `P`); B phrases it through subsets of `E n` with elementary ε-conditions relative to `Sᗮ`.
The definitions of `r`, the curve and the region agree definitionally, and the topological
conditions are matched by `key` below, which is used in both directions.
-/

namespace TuriMath.Busemann

open MeasureTheory

section key

variable {n : ℕ}

private lemma key (V : Submodule ℝ (A.E n)) (L C : Set (A.E n)) (hL : L ⊆ V) (hC : C ⊆ V) :
    (Convex ℝ (((↑) : V → A.E n) ⁻¹' L) ∧ IsCompact (((↑) : V → A.E n) ⁻¹' L) ∧
      (interior (((↑) : V → A.E n) ⁻¹' L)).Nonempty ∧
      frontier (((↑) : V → A.E n) ⁻¹' L) = ((↑) : V → A.E n) ⁻¹' C) ↔
    (Convex ℝ L ∧ IsCompact L ∧ (∃ x ∈ L, ∃ ε > 0, ∀ y ∈ V, dist y x < ε → y ∈ L) ∧
      {x | x ∈ V ∧ ∀ ε > 0, (∃ y ∈ L, dist x y < ε) ∧ (∃ y ∈ V, y ∉ L ∧ dist x y < ε)} = C) := by
  set P : Set V := ((↑) : V → A.E n) ⁻¹' L with hP
  have himg : ((↑) : V → A.E n) '' P = L := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hL hx⟩, hx, rfl⟩
  have h1 : Convex ℝ P ↔ Convex ℝ L := by
    constructor
    · intro h; rw [← himg]; exact h.is_linear_image (f := V.subtype) (by exact V.subtype.isLinear)
    · intro h; exact h.linear_preimage V.subtype
  have h2 : IsCompact P ↔ IsCompact L := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himg]
  have h3 : (interior P).Nonempty ↔ ∃ x ∈ L, ∃ ε > 0, ∀ y ∈ V, dist y x < ε → y ∈ L := by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
      refine ⟨x, (interior_subset hx : x ∈ P), ε, hε, fun y hy hd => ?_⟩
      exact hb (show (⟨y, hy⟩ : V) ∈ Metric.ball x ε by
        rw [Metric.mem_ball, Subtype.dist_eq]; exact hd)
    · rintro ⟨x, hxL, ε, hε, hb⟩
      have hxV : x ∈ V := hL hxL
      refine ⟨⟨x, hxV⟩, mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨ε, hε, ?_⟩)⟩
      intro y hy
      rw [Metric.mem_ball, Subtype.dist_eq] at hy
      exact hb y y.2 hy
  have h4 : frontier P = ((↑) : V → A.E n) ⁻¹' C ↔
      {x | x ∈ V ∧ ∀ ε > 0, (∃ y ∈ L, dist x y < ε) ∧ (∃ y ∈ V, y ∉ L ∧ dist x y < ε)} = C := by
    have hchar : ∀ x : V, x ∈ frontier P ↔
        ∀ ε > 0, (∃ y ∈ L, dist (x : A.E n) y < ε) ∧ (∃ y ∈ V, y ∉ L ∧ dist (x : A.E n) y < ε) := by
      intro x
      rw [frontier, Set.mem_diff, Metric.mem_closure_iff, mem_interior_iff_mem_nhds]
      constructor
      · rintro ⟨hcl, hni⟩ ε hε
        refine ⟨?_, ?_⟩
        · obtain ⟨y, hy, hd⟩ := hcl ε hε
          exact ⟨y, hy, by rw [← Subtype.dist_eq] at *; exact hd⟩
        · by_contra hne
          push_neg at hne
          apply hni
          refine Metric.mem_nhds_iff.2 ⟨ε, hε, fun y hy => ?_⟩
          rw [Metric.mem_ball] at hy
          by_contra hyP
          exact absurd (hne y y.2 hyP) (by rw [Subtype.dist_eq, dist_comm] at hy; exact not_le.2 hy)
      · intro h
        refine ⟨fun ε hε => ?_, fun hn => ?_⟩
        · obtain ⟨⟨y, hy, hd⟩, _⟩ := h ε hε
          exact ⟨⟨y, hL hy⟩, hy, hd⟩
        · obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hn
          obtain ⟨_, y, hyV, hyL, hd⟩ := h ε hε
          exact hyL (hb (show (⟨y, hyV⟩ : V) ∈ Metric.ball x ε by
            rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]; exact hd))
    constructor
    · intro h
      ext x
      constructor
      · rintro ⟨hxV, hx⟩
        have : (⟨x, hxV⟩ : V) ∈ frontier P := (hchar _).2 hx
        rw [h] at this; exact this
      · intro hx
        have hxV := hC hx
        refine ⟨hxV, (hchar ⟨x, hxV⟩).1 ?_⟩
        rw [h]; exact hx
    · intro h
      ext x
      rw [hchar, Set.mem_preimage, ← h]
      simp only [Set.mem_setOf_eq]
      exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩
  rw [h1, h2, h3, h4]

end key

open A in
private lemma region_sub {n : ℕ} (K : Set (E n)) (S : Submodule ℝ (E n)) :
    A.region K S ⊆ (Sᗮ : Set (E n)) := by
  rintro x ⟨θ, hθ, -, t, -, -, rfl⟩
  exact Sᗮ.smul_mem t hθ

open A in
private lemma curve_sub {n : ℕ} (K : Set (E n)) (S : Submodule ℝ (E n)) :
    A.curve K S ⊆ (Sᗮ : Set (E n)) := by
  rintro x ⟨θ, hθ, -, rfl⟩
  exact Sᗮ.smul_mem _ hθ

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA n hn K hc hk h0 S hS
    have h := hA n hn K hc hk h0 S hS
    have hk' := (key Sᗮ (A.region K S) (A.curve K S) (region_sub K S) (curve_sub K S)).1 h
    exact ⟨region_sub K S, hk'⟩
  · intro hB n hn K hc hk h0 S hS
    obtain ⟨hsub, h⟩ := hB n hn K hc hk h0 S hS
    exact (key Sᗮ (A.region K S) (A.curve K S) (region_sub K S) (curve_sub K S)).2 h

end TuriMath.Busemann
