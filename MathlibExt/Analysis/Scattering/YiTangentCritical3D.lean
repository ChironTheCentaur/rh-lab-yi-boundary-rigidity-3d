/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiTheorem1Assembly3D

/-!
# Prop 3.4's conclusion without charts (BR3, wiring rung W3a)

PARTIAL. Yi, arXiv 2612.02842, Prop 3.4 ends with: for every interior `x`, every boundary point
`p` is a critical point of `R(x, F x, ·)` on `Σ`. The assembly `yi_theorem1_interior` takes this
in the chart form `YiCriticalEverywhere` (every `C³` chart into `Σ`). This file reduces it to one
chart-free statement at each boundary point.

* `YiTangentCritical`: for every interior `x` and `p ∈ Σ = ∂M`, the derivative of `R(x, F x, ·)`
  at `p` vanishes on the tangent cone of `Σ` at `p` (Mathlib's `tangentConeAt`; for an embedded
  surface it is `T_pΣ`).
* `yiCriticalEverywhere_of_tangentCritical`: it implies `YiCriticalEverywhere` (chain rule; a
  chart's differential maps into the tangent cone of its image).
* `yi_theorem1_interior_tangent`: `yi_theorem1_interior` with the chart-free hypothesis.
* `YiOnMatchedRays`, `yiTangentCritical_of_onMatchedRays`: Yi's Prop 3.2 conclusion over all of
  `Σ` (`F x` lies on the matched ray from every boundary point) gives `YiTangentCritical`.

This is part of a machine check of Yi's Theorem 1 under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

variable {d : ℕ}

section Tangent

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)
  {R : ℝ} (hR : 0 < R)

/-- **Prop 3.4's conclusion, chart-free** (named input): for every interior `x` and every
`p ∈ ∂M`, `D_p R(x, F x, ·)` vanishes on the tangent cone of `∂M` at `p`. -/
def YiTangentCritical (U M : Set (Ed d)) (F : Ed d → Ed d) : Prop :=
  ∀ x ∈ interior M, ∀ p ∈ frontier M, ∀ v ∈ tangentConeAt ℝ (frontier M) p,
    fderiv ℝ (yiR hG1 hG2 hR U x (F x)) p v = 0

include hG1 hG2 in
/-- **Chart-free criticality gives criticality in every chart.** -/
theorem yiCriticalEverywhere_of_tangentCritical {U M : Set (Ed d)}
    (hU1 : IsMetricSimpleOn hG1 hR U) (hU2 : IsMetricSimpleOn hG2 hR U) (hMc : IsCompact M)
    (hMU : M ⊆ U) {F : Ed d → Ed d} (hF : ∀ x ∈ interior M, F x ∈ interior M)
    (h : YiTangentCritical hG1 hG2 hR U M F) : YiCriticalEverywhere hG1 hG2 hR U M F := by
  intro x hx φ hφ V hV hφV
  have hfrM : frontier M ⊆ M := hMc.isClosed.frontier_subset
  have hxp : ∀ z ∈ interior M, ∀ p ∈ frontier M, z ≠ p := fun z hz p hp h => hp.2 (h ▸ hz)
  -- the derivative of `R(x, F x, ·)` at a point of the chart's image
  have hR' : ∀ w ∈ V, HasFDerivAt (yiR hG1 hG2 hR U x (F x))
      (fderiv ℝ (yiR hG1 hG2 hR U x (F x)) (φ w)) (φ w) := by
    intro w hw
    have hpw : φ w ∈ frontier M := hφV ⟨w, hw, rfl⟩
    exact (hasFDerivAt_yiR hG1 hG2 hR hU1 hU2 (hMU (hfrM hpw)) (hMU (interior_subset hx))
      (hMU (interior_subset (hF x hx))) (hxp x hx _ hpw) (hxp _ (hF x hx) _ hpw)).differentiableAt
      |>.hasFDerivAt
  have hcomp : ∀ w ∈ V, HasFDerivAt (fun w' => yiR hG1 hG2 hR U x (F x) (φ w'))
      ((fderiv ℝ (yiR hG1 hG2 hR U x (F x)) (φ w)).comp (fderiv ℝ φ w)) w := fun w hw =>
    (hR' w hw).comp w ((hφ.differentiable (by norm_num)) w).hasFDerivAt
  refine ⟨fun w hw => (hcomp w hw).differentiableAt.differentiableWithinAt, fun w hw => ?_⟩
  rw [(hcomp w hw).fderiv]
  ext u
  simp only [ContinuousLinearMap.comp_apply, zero_apply]
  have hpw : φ w ∈ frontier M := hφV ⟨w, hw, rfl⟩
  have hu : u ∈ tangentConeAt ℝ V w := by
    rw [tangentConeAt_of_mem_nhds (hV.mem_nhds hw)]; exact mem_univ u
  have hmaps := ((hφ.differentiable (by norm_num)) w).hasFDerivAt.hasFDerivWithinAt
    (s := V) |>.mapsTo_tangent_cone hu
  exact h x hx _ hpw _ (tangentConeAt_mono hφV hmaps)

include hG1 hG2 in
/-- **`yi_theorem1_interior` with the chart-free form of Prop 3.4's conclusion.** -/
theorem yi_theorem1_interior_tangent {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hMc : IsCompact M) (hMU : M ⊆ U)
    (hM1 : IsMetricConvexIn hG1 hR U M) (hM2 : IsMetricConvexIn hG2 hR U M)
    {g1 g2 : AnisoMatR d} (hg1 : ∀ x v, (g1 x).mulVec (G1 x v).ofLp = v.ofLp)
    (hg2 : ∀ x v, (g2 x).mulVec (G2 x v).ofLp = v.ofLp)
    (hΩc : IsPreconnected (interior M)) (hS : IsPreconnected (frontier M))
    (hcov : IsChartCovered (frontier M)) {p0 : Ed d} (hp0 : p0 ∈ frontier M)
    {F : Ed d → Ed d} (hF : ∀ x ∈ interior M, F x ∈ interior M)
    (hFd : ∀ x ∈ interior M, DifferentiableAt ℝ F x)
    (hcrit : YiTangentCritical hG1 hG2 hR U M F) (hcol : YiCollar hG1 hG2 hR U M F p0) :
    (∀ x ∈ interior M, ∀ p ∈ frontier M,
        metricPolarCalib hG2 hR U p (F x) = metricPolarCalib hG1 hR U p x) ∧
      (∀ x ∈ interior M, ∀ α, metricNorm G1 x (ContinuousLinearMap.adjoint (fderiv ℝ F x) α) =
        metricNorm G2 (F x) α) ∧
      (∀ x ∈ interior M, ∀ x' ∈ interior M, x ≠ x' →
        F x ≠ F x' ∧ metricPolarCalib hG2 hR U (F x') (F x) = metricPolarCalib hG1 hR U x' x) :=
  yi_theorem1_interior hG1 hG2 hR hU1 hU2 hMc hMU hM1 hM2 hg1 hg2 hΩc hS hcov hp0 hF hFd
    (yiCriticalEverywhere_of_tangentCritical hG1 hG2 hR hU1 hU2 hMc hMU hF hcrit) hcol


/-- **Yi's Prop 3.2 conclusion, all of `Σ`** (named input): for every interior `x` and `p ∈ ∂M`,
`F x` lies on the matched ray from `p`: `F x = exp₂_p(s ξ₂)` for a unit `G2`-covector `ξ₂` at `p`
with the same tangential part as `θ₁_p(x)` on the tangent cone of `∂M` at `p`. -/
def YiOnMatchedRays (U M : Set (Ed d)) (F : Ed d → Ed d) : Prop :=
  ∀ x ∈ interior M, ∀ p ∈ frontier M, ∃ ξ2 : Ed d, metricHam G2 (p, ξ2) = 1 / 2 ∧
    (∀ w ∈ tangentConeAt ℝ (frontier M) p, ⟪metricInitCovector hG1 hR U p x - ξ2, w⟫ = 0) ∧
    ∃ s : ℝ, 0 < s ∧ s • ξ2 ∈ metricPolarDomain hG2 hR p U ∧
      F x = metricExp hG2 hR p (s • ξ2)

include hG1 hG2 in
/-- **Lying on the matched rays gives chart-free criticality** (Yi §3.1). -/
theorem yiTangentCritical_of_onMatchedRays {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hMc : IsCompact M) (hMU : M ⊆ U) {F : Ed d → Ed d}
    (h : YiOnMatchedRays hG1 hG2 hR U M F) : YiTangentCritical hG1 hG2 hR U M F := by
  intro x hx p hp v hv
  obtain ⟨ξ2, hξ2, hmatch, s, hs, hsξ, hFx⟩ := h x hx p hp
  have hpU : p ∈ U := hMU (hMc.isClosed.frontier_subset hp)
  have hxp : x ≠ p := fun h' => hp.2 (h' ▸ hx)
  have key := yiR_critical_along_matchedRay hG1 hG2 hR hU1 hU2 hpU (hMU (interior_subset hx)) hxp
    hξ2 (T := tangentConeAt ℝ (frontier M) p) hmatch hs hsξ
  have hv' := key.2 v hv
  generalize hy : metricExp hG2 hR p (s • ξ2) = y at hv'
  rw [hFx, hy]
  exact hv'

end Tangent

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
