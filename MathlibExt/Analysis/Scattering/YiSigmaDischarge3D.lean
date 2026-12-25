/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiMatchedRaysGlobal3D

/-!
# The per-point and per-chart inputs of Prop 3.2 over `Σ` (BR3, W3b step 3, inputs)

PARTIAL. `yi_onMatchedRays_yiF` (YiMatchedRaysGlobal3D) takes the per-point data `YiSigmaData`
and, in every immersed chart, Yi's Prop 3.1 dichotomy and the relative openness of the focus set.
This file discharges the first two from Yi's standing hypotheses, with the shared convention

  `N p = ∇h(p)`,   `ξ x p = matchedCovector G2 p (N p) (θ₁_p(x))`   (`yiN`, `yiXi`),

so that `ξ x p₀ = yiLaunch … φ₀ (N p₀) x` by definition.

* `inner_yiN`, `metricHam_metricInitCovector` (`θ₁_p(x)` is `G1`-unit).
* `yiSigmaData_of`: `YiSigmaData` from: equal induced boundary metrics on `ker Dh` (Yi's standing
  hypothesis), `θ₁_p(x)` and `θ₂_p(y₀)` inward (transversality), the ray `τ p • ξ p` in the polar
  domain, and `d₂(p, y₀) < τ p`.
* `yiChartDichotomy_of`: the Prop 3.1 dichotomy in every immersed chart, from Yi's condition (ii)
  in that chart (`YiCondII`) and the matched ray staying in `M` before `τ p`.
* `yi_onMatchedRays_yiF_std`: `YiOnMatchedRays` for `yiF` with only the openness of the focus set
  (Prop 3.2 steps (b)-(d), per chart) left as a named per-chart input.

This is part of a machine check of Yi's Theorem 1 under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Calculus.FocusTime
open MathlibExt.Analysis.Calculus.DefiningFunction

variable {d : ℕ}

/-- The gradient of the defining function, `N p = ∇h(p)`. -/
noncomputable def yiN (h : Ed d → ℝ) (p : Ed d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm (fderiv ℝ h p)

lemma inner_yiN (h : Ed d → ℝ) (p u : Ed d) : ⟪yiN h p, u⟫ = fderiv ℝ h p u := by
  simp [yiN, InnerProductSpace.toDual_symm_apply]

lemma yiN_ne_zero {h : Ed d → ℝ} {p : Ed d} (hL : fderiv ℝ h p ≠ 0) : yiN h p ≠ 0 := by
  intro h0
  apply hL
  ext u
  rw [← inner_yiN, h0, inner_zero_left]; rfl

section Discharge

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

include hG1 in
/-- The `G1`-initial covector toward `x ≠ p` is `G1`-unit. -/
lemma metricHam_metricInitCovector {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    {p x : Ed d} (hp : p ∈ U) (hx : x ∈ U) (hxp : x ≠ p) :
    metricHam G1 (p, metricInitCovector hG1 hR U p x) = 1 / 2 := by
  obtain ⟨ζ, hζ, hζe⟩ := (hU1.bijOn p hp).surjOn ⟨hx, hxp⟩
  rw [metricInitCovector, ← hζe, (hU1.bijOn p hp).injOn.leftInvOn_invFunOn hζ]
  exact metricHam_metricDir hG1 hζ.1

variable (G2) in
/-- **The shared matched covector family**: `ξ x p = matched(θ₁_p(x))` with conormal `∇h(p)`. -/
noncomputable def yiXi (U : Set (Ed d)) (h : Ed d → ℝ) (x p : Ed d) : Ed d :=
  matchedCovector G2 p (yiN h p) (metricInitCovector hG1 hR U p x)

lemma yiXi_eq_yiLaunch (U : Set (Ed d)) (h : Ed d → ℝ) (φ0 : Ed 2 → Ed d) (x : Ed d) :
    yiXi G2 hG1 hR U h x (φ0 0) = yiLaunch G2 hG1 hR U φ0 (yiN h (φ0 0)) x := rfl

include hG2 in
/-- **`YiSigmaData` from Yi's standing hypotheses** for the shared covector family. -/
theorem yiSigmaData_of {U Sig : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U) {h : Ed d → ℝ}
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {x y0 : Ed d} (hSU : Sig ⊆ U) (hx : x ∈ U)
    (hxS : x ∉ Sig)
    (hbd : ∀ p ∈ Sig, ∀ u, fderiv ℝ h p u = 0 →
      ⟪(cometricEquiv hG1 p).symm u, u⟫ = ⟪(cometricEquiv hG2 p).symm u, u⟫)
    (hin1 : ∀ p ∈ Sig, 0 < ⟪yiN h p, G1 p (metricInitCovector hG1 hR U p x)⟫)
    (hin2 : ∀ p ∈ Sig, 0 < ⟪yiN h p, G2 p (metricInitCovector hG2 hR U p y0)⟫)
    {τ : Ed d → ℝ} (hτpos : ∀ p ∈ Sig, 0 < τ p)
    (hτdom : ∀ p ∈ Sig, τ p • yiXi G2 hG1 hR U h x p ∈ metricPolarDomain hG2 hR p U)
    (hτ : ∀ p ∈ Sig, metricPolarCalib hG2 hR U p y0 < τ p) :
    YiSigmaData hG1 hG2 hR U Sig h (yiN h) (yiXi G2 hG1 hR U h x) τ x y0 := by
  have hspec : ∀ p ∈ Sig, _ := fun p hp =>
    matchedCovector_spec hG1 hG2 (yiN_ne_zero (hhL p hp))
      (fun u hu => hbd p hp u (by rw [← inner_yiN]; exact hu))
      (metricHam_metricInitCovector hG1 hR hU1 (hSU hp) hx (fun e => hxS (e ▸ hp))) (hin1 p hp)
  refine ⟨fun p _ u => inner_yiN h p u, fun p hp => (hspec p hp).2.1, ?_, fun p hp =>
    (hspec p hp).2.2, hin2, ?_, hτ⟩
  · intro p hp u hu
    have := matchedCovector_tangential (G2 := G2) p (yiN h p) (metricInitCovector hG1 hR U p x)
      (u := u) (by rw [inner_yiN]; exact hu)
    rw [yiXi, ← neg_sub, inner_neg_left, this, neg_zero]
  · intro p hp s hs
    have h := smul_mem_metricPolarDomain hG2 hR (hτdom p hp) (r := s / τ p)
      ⟨div_pos hs.1 (hτpos p hp), (div_le_one (hτpos p hp)).2 hs.2.le⟩
    rwa [smul_smul, div_mul_cancel₀ _ (hτpos p hp).ne'] at h

/-- **Prop 3.1 dichotomy in every immersed chart**, from Yi's condition (ii) in the chart
(`YiCondII`) and the matched ray from `p` staying in `M` on `(0, τ p)`. -/
theorem yiChartDichotomy_of {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {M Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {x y0 : Ed d} (hSU : Sig ⊆ U) (hx : x ∈ U)
    (hxM : x ∈ M) (hxS : x ∉ Sig) {N ξ : Ed d → Ed d} {τ : Ed d → ℝ}
    (hD : YiSigmaData hG1 hG2 hR U Sig h N ξ τ x y0) (hτpos : ∀ p ∈ Sig, 0 < τ p)
    (hτdom : ∀ p ∈ Sig, τ p • ξ p ∈ metricPolarDomain hG2 hR p U)
    (hrayM : ∀ p ∈ Sig, ∀ s ∈ Ioo 0 (τ p), (metricFlow hG2 hR s (p, ξ p)).1 ∈ M)
    {φ : Ed 2 → Ed d} {V : Set (Ed 2)} (hφ : IsImmersedChartOn Sig φ V)
    (hII : YiCondII hG1 hG2 hR U M φ V) :
    ∀ w ∈ V, YiChartDichotomy hG1 hG2 hR U φ ξ τ x w := by
  intro w hw
  obtain ⟨hrange, -, hmatch', -⟩ := yi_chart_local hG1 hG2 hR hd hh hh0 hhL hD hφ hw
  have hφ' := hφ
  obtain ⟨hφc, -, hφV, hinj⟩ := hφ'
  set p := φ w
  have hpS : p ∈ Sig := hφV ⟨w, hw, rfl⟩
  have hpU := hSU hpS
  have hxp : x ≠ p := fun e => hxS (e ▸ hpS)
  have hunit := hD.hξ1 p hpS
  have hT := hτpos p hpS
  have hTθ := hτdom p hpS
  have hyr : ∀ s ∈ Ioc 0 (τ p), s • ξ p ∈ metricPolarDomain hG2 hR p U ∧
      (metricFlow hG2 hR s (p, ξ p)).1 ∈ U ∧ (metricFlow hG2 hR s (p, ξ p)).1 ≠ p :=
    fun s hs => ray_mem hG2 hR hU2 hpU hunit hT hTθ hs
  have hmatchR : ∀ u ∈ range (fderiv ℝ φ w),
      ⟪metricInitCovector hG1 hR U p x - ξ p, u⟫ = 0 := by
    rintro _ ⟨v, rfl⟩; exact hmatch' v
  have hcrit : ∀ s ∈ Ioc 0 (τ p), ∀ v, fderiv ℝ (yiR hG1 hG2 hR U x
      (metricFlow hG2 hR s (p, ξ p)).1) p (fderiv ℝ φ w v) = 0 := by
    intro s hs v
    have h' := (yiR_critical_along_matchedRay hG1 hG2 hR hU1 hU2 hpU hx hxp
      hunit hmatchR hs.1 (hyr s hs).1).2 _ ⟨v, rfl⟩
    rwa [metricExp_smul_unit hG2 hR hunit hs.1] at h'
  have hφw := contDiff_shiftChart hφc w
  have hsemi : ∀ s ∈ Ioo 0 (τ p),
      (∀ v, 0 ≤ yiQ hG1 hG2 hR U (shiftChart φ w) p (ξ p) x s v) ∨
        (∀ v, yiQ hG1 hG2 hR U (shiftChart φ w) p (ξ p) x s v ≤ 0) := by
    intro s hs
    have hy := hyr s ⟨hs.1, hs.2.le⟩
    have hH := fun v => chartHess_yiR_eq_yiQ hG1 hG2 hR hU1 hU2 hφw (shiftChart_zero φ w) hpU
      hx hxp hy.2.1 hy.2.2 v
    rcases hII w hw x hxM _ (hrayM p hpS s hs) hxp hy.2.2 (hcrit s ⟨hs.1, hs.2.le⟩) with h' | h'
    · exact Or.inl fun v => (hH v) ▸ h' v
    · exact Or.inr fun v => (hH v) ▸ h' v
  have htr : ∀ v, v ≠ 0 → fderiv ℝ (shiftChart φ w) 0 v ∉ Submodule.span ℝ {G2 p (ξ p)} := by
    intro v hv hmem
    rw [fderiv_shiftChart_zero] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have hk : fderiv ℝ h p (fderiv ℝ φ w v) = 0 := by
      have : fderiv ℝ φ w v ∈ LinearMap.ker (fderiv ℝ h p : Ed d →ₗ[ℝ] ℝ) :=
        hrange ▸ ⟨v, rfl⟩
      simpa using this
    have h0 : ⟪N p, fderiv ℝ φ w v⟫ = 0 := by rw [hD.hN p hpS]; exact hk
    rw [← hc, real_inner_smul_right] at h0
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact h1
      · exact absurd h1 (hD.hin p hpS).ne'
    apply hv
    apply hinj w hw
    rw [map_zero, ← hc, hc0, zero_smul]
  exact yi_prop31_focus_dichotomy hG1 hG2 hR hU2 hφw (shiftChart_zero φ w) hpU hunit hT hTθ
    htr hsemi

/-- **`YiOnMatchedRays` for Yi's `F` from Yi's standing hypotheses**, with the shared covector
family. Left named: the relative openness of the focus set in every immersed chart (`hopen`,
Prop 3.2 steps (b)-(d)); the transversality facts `hin1`, `hin2`; the ray bound `τ` (`hτdom`,
`hτ`, `hrayM`); and Yi's (ii) in every immersed chart (`hII`). -/
theorem yi_onMatchedRays_yiF_std {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {M : Set (Ed d)}
    (hSU : frontier M ⊆ U) (hIU : interior M ⊆ U) (hS : IsPreconnected (frontier M))
    (hcov : IsImmersedChartCovered (frontier M)) {h : Ed d → ℝ}
    (hh : ∀ p ∈ frontier M, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ frontier M, h p = 0)
    (hhL : ∀ p ∈ frontier M, fderiv ℝ h p ≠ 0)
    (hbd : ∀ p ∈ frontier M, ∀ u, fderiv ℝ h p u = 0 →
      ⟪(cometricEquiv hG1 p).symm u, u⟫ = ⟪(cometricEquiv hG2 p).symm u, u⟫)
    (hII : ∀ φ V, IsImmersedChartOn (frontier M) φ V → YiCondII hG1 hG2 hR U M φ V)
    {φ0 : Ed 2 → Ed d} {V0 : Set (Ed 2)}
    (hφ0 : IsImmersedChartOn (frontier M) φ0 V0) (h00 : (0 : Ed 2) ∈ V0)
    (hfoc : ∀ x ∈ interior M, ∃ s, IsYiFocusTime hG1 hG2 hR U φ0 (yiN h (φ0 0)) x s)
    (hFU : ∀ x ∈ interior M, yiF hG1 hG2 hR U φ0 (yiN h (φ0 0)) x ∈ U)
    (hFS : ∀ x ∈ interior M, yiF hG1 hG2 hR U φ0 (yiN h (φ0 0)) x ∉ frontier M)
    (hin1 : ∀ x ∈ interior M, ∀ p ∈ frontier M,
      0 < ⟪yiN h p, G1 p (metricInitCovector hG1 hR U p x)⟫)
    (hin2 : ∀ x ∈ interior M, ∀ p ∈ frontier M, 0 < ⟪yiN h p,
      G2 p (metricInitCovector hG2 hR U p (yiF hG1 hG2 hR U φ0 (yiN h (φ0 0)) x))⟫)
    {τ : Ed d → Ed d → ℝ} (hτpos : ∀ x ∈ interior M, ∀ p ∈ frontier M, 0 < τ x p)
    (hτdom : ∀ x ∈ interior M, ∀ p ∈ frontier M,
      τ x p • yiXi G2 hG1 hR U h x p ∈ metricPolarDomain hG2 hR p U)
    (hτ : ∀ x ∈ interior M, ∀ p ∈ frontier M,
      metricPolarCalib hG2 hR U p (yiF hG1 hG2 hR U φ0 (yiN h (φ0 0)) x) < τ x p)
    (hrayM : ∀ x ∈ interior M, ∀ p ∈ frontier M, ∀ s ∈ Ioo 0 (τ x p),
      (metricFlow hG2 hR s (p, yiXi G2 hG1 hR U h x p)).1 ∈ M)
    (hopen : ∀ x ∈ interior M, ∀ φ V, IsImmersedChartOn (frontier M) φ V → IsPreconnected V →
      ∀ w ∈ V, YiChartFocus hG1 hG2 hR U φ (yiXi G2 hG1 hR U h x) (τ x) x
          (yiF hG1 hG2 hR U φ0 (yiN h (φ0 0)) x) w →
        ∃ W ∈ 𝓝 w, ∀ w' ∈ W ∩ V, YiChartFocus hG1 hG2 hR U φ (yiXi G2 hG1 hR U h x) (τ x) x
          (yiF hG1 hG2 hR U φ0 (yiN h (φ0 0)) x) w') :
    YiOnMatchedRays hG1 hG2 hR U M (yiF hG1 hG2 hR U φ0 (yiN h (φ0 0))) := by
  have hD : ∀ x ∈ interior M, YiSigmaData hG1 hG2 hR U (frontier M) h (yiN h)
      (yiXi G2 hG1 hR U h x) (τ x) x (yiF hG1 hG2 hR U φ0 (yiN h (φ0 0)) x) := fun x hx =>
    yiSigmaData_of hG1 hG2 hR hU1 hhL hSU (hIU hx) (fun h' => h'.2 hx) hbd (hin1 x hx)
      (hin2 x hx) (hτpos x hx) (hτdom x hx) (hτ x hx)
  exact yi_onMatchedRays_yiF hG1 hG2 hR hU1 hU2 hd hSU hIU hS hcov hh hh0 hhL hφ0 h00
    (fun x _ => yiXi_eq_yiLaunch hG1 hR U h φ0 x) hfoc hFU hFS hD
    (fun x hx φ V hφ => yiChartDichotomy_of hG1 hG2 hR hU1 hU2 hd hh hh0 hhL hSU (hIU hx)
      (interior_subset hx) (fun h' => h'.2 hx) (hD x hx) (hτpos x hx) (hτdom x hx)
      (hrayM x hx) hφ (hII φ V hφ))
    hopen

end Discharge

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
