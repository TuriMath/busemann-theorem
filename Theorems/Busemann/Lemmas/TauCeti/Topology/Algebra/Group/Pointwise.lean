/-
Ported (only `IsCompact.exists_isOpen_superset_mul_subset` and its additive form) from TauCeti
(https://github.com/TauCetiProject/TauCeti), file `TauCeti/Topology/Algebra/Group/Pointwise.lean`,
commit 15a322d8e1ac9657578c0abc731ce496cae099d1. TauCeti is licensed under Apache-2.0
(Copyright (c) 2026 The Tau Ceti contributors); this is a derivative work under the same license,
adapted to Lean v4.36.0 / Mathlib fc4f59e.
-/
import Mathlib.Topology.Algebra.Group.Pointwise

open Set Pointwise

/-- If `A * K` lies in an open set `U` and `K` is compact, then so does `V * K` for an open
superset `V` of `A`, namely the complement of the closed set `Uᶜ * K⁻¹`. The set `A` is
arbitrary. -/
@[to_additive /-- If `A + K` lies in an open set `U` and `K` is compact, then so does `V + K` for
an open superset `V` of `A`, namely the complement of the closed set `Uᶜ + -K`. The set `A` is
arbitrary. -/]
theorem IsCompact.exists_isOpen_superset_mul_subset {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {A K U : Set G} (hK : IsCompact K) (hU : IsOpen U) (h : A * K ⊆ U) :
    ∃ V, IsOpen V ∧ A ⊆ V ∧ V * K ⊆ U := by
  refine ⟨(Uᶜ * K⁻¹)ᶜ, (hU.isClosed_compl.mul_right_of_isCompact hK.inv).isOpen_compl, ?_, ?_⟩
  · -- If `x = u * k` with `u ∉ U` and `k⁻¹ ∈ K`, then `u = x * k⁻¹ ∈ A * K ⊆ U`.
    rintro x hx ⟨u, hu, k, hk, rfl⟩
    exact hu (h ⟨u * k, hx, k⁻¹, hk, mul_inv_cancel_right u k⟩)
  · -- If `v * k ∉ U`, then `v = (v * k) * k⁻¹ ∈ Uᶜ * K⁻¹`.
    rintro _ ⟨v, hv, k, hk, rfl⟩
    by_contra hvk
    exact hv ⟨v * k, hvk, k⁻¹, inv_mem_inv.2 hk, mul_inv_cancel_right v k⟩
