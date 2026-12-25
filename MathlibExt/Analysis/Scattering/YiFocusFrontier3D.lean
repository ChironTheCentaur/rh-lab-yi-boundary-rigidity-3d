/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusExists3D
public import MathlibExt.Analysis.Scattering.YiMatchedRaysGlobal3D

/-!
# Foci do not accumulate on the boundary (BR3, W3b, Yi's `y ∈ Σ` case)

Yi, arXiv 2612.02842, proof of Prop 3.4, closedness step (p. 14): "If y belongs to Σ, fix p = y.
By Proposition 3.2, each yj is the focus from p for xj. Its travel time is sj = d2(yj, p) → 0
... This proves that y ∈ M2°." This file is that argument.

`yi_focusAvoidsFrontier`: let `x_j → x ∈ M°` have foci from `p₀` with focus points
`y_j → y ∈ ∂M`, `y_j ∈ M°`. Re-launch from `p = y`: by Prop 3.2 over `Σ = ∂M`
(`yi_prop32_on_sigma`, seeded at `p₀` by the focus there) and the chart transfer
(`yiChartFocus_iff_lagrange`), `y_j` is the focus from `y` for `x_j`, in an immersed chart at `y`.
Lemma 3.1 at the launch point `y` (`yi_prop34_focus_avoids_pole_local`) says foci from `y` of
points near `x` stay out of a neighbourhood of `y`. Contradiction. This discharges the input
`hfr : YiFocusAvoidsFrontier` of `yi_focus_exists`.

Inputs beyond those of `yi_onMatchedRays_yiF` (Prop 3.2 over `Σ`, step 3): the covector family is
the matched launch at every boundary point (`hξ`), and Yi's standing conditions hold at every
boundary point, not only at `p₀`: equal induced metrics (`hbd`) and strict convexity for `g₁`
(`hin1`). The families `hD`, `hdich`, `hopen` are needed only for interior `x` with a focus from
`p₀` whose point is interior.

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

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)
  {R : ℝ} (hR : 0 < R)

/-- **Yi's `y ∈ Σ` case of the closedness step of Prop 3.4.** Foci from `p₀ = φ₀ 0` with
interior focus points do not accumulate on `∂M` over an interior point. -/
theorem yi_focusAvoidsFrontier {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {M : Set (Ed d)}
    (hSU : frontier M ⊆ U) (hIU : interior M ⊆ U) (hS : IsPreconnected (frontier M))
    (hcov : IsImmersedChartCovered (frontier M)) {h : Ed d → ℝ}
    (hh : ∀ p ∈ frontier M, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ frontier M, h p = 0)
    (hhL : ∀ p ∈ frontier M, fderiv ℝ h p ≠ 0) {N : Ed d → Ed d} {ξ : Ed d → Ed d → Ed d}
    {τ : Ed d → Ed d → ℝ} {φ0 : Ed 2 → Ed d} {V0 : Set (Ed 2)}
    (hφ0 : IsImmersedChartOn (frontier M) φ0 V0) (h00 : (0 : Ed 2) ∈ V0)
    (hN : ∀ p ∈ frontier M, ∀ u, ⟪N p, u⟫ = fderiv ℝ h p u)
    (hξ : ∀ x ∈ interior M, ∀ p ∈ frontier M,
      ξ x p = matchedCovector G2 p (N p) (metricInitCovector hG1 hR U p x))
    (hbd : ∀ p ∈ frontier M, ∀ u, ⟪N p, u⟫ = 0 →
      ⟪(cometricEquiv hG1 p).symm u, u⟫ = ⟪(cometricEquiv hG2 p).symm u, u⟫)
    (hin1 : ∀ p ∈ frontier M, ∀ x ∈ interior M,
      0 < ⟪N p, G1 p (metricInitCovector hG1 hR U p x)⟫)
    (hD : ∀ x ∈ interior M, ∀ s, IsYiFocusTime hG1 hG2 hR U φ0 (N (φ0 0)) x s →
      (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)).1 ∈ interior M →
      YiSigmaData hG1 hG2 hR U (frontier M) h N (ξ x) (τ x) x
        (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)).1)
    (hdich : ∀ x ∈ interior M, ∀ s, IsYiFocusTime hG1 hG2 hR U φ0 (N (φ0 0)) x s →
      (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)).1 ∈ interior M →
      ∀ φ V, IsImmersedChartOn (frontier M) φ V → ∀ w ∈ V,
        YiChartDichotomy hG1 hG2 hR U φ (ξ x) (τ x) x w)
    (hopen : ∀ x ∈ interior M, ∀ s, IsYiFocusTime hG1 hG2 hR U φ0 (N (φ0 0)) x s →
      (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)).1 ∈ interior M →
      ∀ φ V, IsImmersedChartOn (frontier M) φ V → IsPreconnected V → ∀ w ∈ V,
        YiChartFocus hG1 hG2 hR U φ (ξ x) (τ x) x
          (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)).1 w →
        ∃ W ∈ 𝓝 w, ∀ w' ∈ W ∩ V, YiChartFocus hG1 hG2 hR U φ (ξ x) (τ x) x
          (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)).1 w') :
    YiFocusAvoidsFrontier hG1 hG2 hR U M φ0 (N (φ0 0)) := by
  intro S Fm hSM hFm x hx y hy hcl
  have hxU := hIU hx
  have hyU := hSU hy
  have hxS : x ∉ frontier M := fun h' => h'.2 hx
  -- an immersed chart at `y`
  obtain ⟨φ, V, hφ, hVc, w0, hw0, hφw0, -⟩ := hcov y hy
  subst hφw0
  have hxy : x ≠ φ w0 := fun e => hxS (e ▸ hy)
  have hφc : ContDiff ℝ 3 φ := hφ.1
  set ψ := shiftChart φ w0 with hψ_def
  have hψc : ContDiff ℝ 3 ψ := contDiff_shiftChart hφc w0
  have hψ0 : ψ 0 = φ w0 := shiftChart_zero φ w0
  have hDψ : fderiv ℝ ψ 0 = fderiv ℝ φ w0 := fderiv_shiftChart_zero φ w0
  -- the conormal at `y`
  have hn : N (φ w0) ≠ 0 := by
    intro h0
    apply hhL _ hy
    ext u
    rw [← hN _ hy u, h0, inner_zero_left]
    rfl
  have hcon : ∀ u, ⟪N (φ w0), fderiv ℝ ψ 0 u⟫ = 0 := by
    intro u
    rw [hDψ, hN _ hy]
    have hφd : DifferentiableAt ℝ φ w0 := (hφc.differentiable (by norm_num)) w0
    have hhd : DifferentiableAt ℝ h (φ w0) := (hh _ hy).differentiableAt (by norm_num)
    have h0 : ∀ᶠ w' in 𝓝 w0, h (φ w') = 0 := by
      filter_upwards [hφ.2.1.mem_nhds hw0] with w' hw' using hh0 _ (hφ.2.2.1 ⟨w', hw', rfl⟩)
    have hle := range_fderiv_le_ker hφd hhd h0
    have hmem : fderiv ℝ φ w0 u ∈ LinearMap.ker (fderiv ℝ h (φ w0) : Ed d →ₗ[ℝ] ℝ) :=
      hle ⟨u, rfl⟩
    simpa using hmem
  have hinj : ∀ v, v ≠ 0 → fderiv ℝ ψ 0 v ≠ 0 := by
    intro v hv h0
    rw [hDψ] at h0
    exact hv (hφ.2.2.2 w0 hw0 (by rw [h0, map_zero]))
  -- the launch from `y`
  set Θ : Ed d → Ed d := fun x' =>
    matchedCovector G2 (φ w0) (N (φ w0)) (metricInitCovector hG1 hR U (φ w0) x') with hΘ_def
  have hΩo : IsOpen (interior M) := isOpen_interior
  have hunit1 : ∀ᶠ x' in 𝓝 x,
      metricHam G1 (φ w0, metricInitCovector hG1 hR U (φ w0) x') = 1 / 2 := by
    filter_upwards [hΩo.mem_nhds hx] with x' hx'
    exact metricHam_initCovector hG1 hR hU1 hyU (hIU hx') fun e => (e ▸ hy).2 hx'
  obtain ⟨hΘc, hΘev⟩ := yi_launch_contDiffAt hG1 hG2 hR hU1 hyU hxU hxy hn (hbd _ hy) hunit1
    (hin1 _ hy x hx)
  have hunit : ∀ᶠ x' in 𝓝 x, metricHam G2 (φ w0, Θ x') = 1 / 2 :=
    hΘev.mono fun x' hx' => hx'.1
  have htr : ∀ᶠ x' in 𝓝 x, ∀ v, v ≠ 0 →
      fderiv ℝ ψ 0 v ∉ Submodule.span ℝ {G2 (φ w0) (Θ x')} :=
    hΘev.mono fun x' hx' => yi_launch_transverse hcon hinj hx'.2.1
  -- Lemma 3.1 at the launch point `y`: foci from `y` of points near `x` avoid a neighbourhood
  obtain ⟨W, hW, hev⟩ := yi_prop34_focus_avoids_pole_local hG1 hG2 hR hU1 hU2 hψc hψ0 hyU hΘc
    hxU hxy hunit htr
  have hNb : {x' | ∀ s, 0 < s → s • Θ x' ∈ metricPolarDomain hG2 hR (φ w0) U →
      (∃ v, v ≠ 0 ∧ yiQ hG1 hG2 hR U ψ (φ w0) (Θ x') x' s v = 0) →
      (metricFlow hG2 hR s (φ w0, Θ x')).1 ∉ W} ×ˢ W ∈ 𝓝 (x, φ w0) := prod_mem_nhds hev hW
  obtain ⟨_, ⟨hz1, hz2⟩, x', hx'S, rfl⟩ := mem_closure_iff_nhds.1 hcl _ hNb
  -- the focus of `x'` from `p₀` and its point `y'`
  have hx' : x' ∈ interior M := hSM hx'S
  obtain ⟨hy'i, s', hfoc, hFe⟩ := hFm x' hx'S
  set y' := (metricFlow hG2 hR s' (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x')).1 with hy'_def
  have hy'i' : y' ∈ interior M := hFe ▸ hy'i
  have hDx := hD x' hx' s' hfoc hy'i'
  have hx'U := hIU hx'
  have hy'U := hIU hy'i'
  have hx'S : x' ∉ frontier M := fun h' => h'.2 hx'
  have hy'S : y' ∉ frontier M := fun h' => h'.2 hy'i'
  -- the seed of Prop 3.2 at `p₀`
  have hseed : IsLagrangeCriticalZero (yiR hG1 hG2 hR U x' y') h (φ0 0) := by
    obtain ⟨hrange, h0, hmatch', -⟩ :=
      yi_chart_local hG1 hG2 hR hd hh hh0 hhL hDx hφ0 h00
    obtain ⟨hφ0c, -, hφ0V, -⟩ := hφ0
    have hpS : φ0 0 ∈ frontier M := hφ0V ⟨0, h00, rfl⟩
    have hpU := hSU hpS
    have hxp : x' ≠ φ0 0 := fun e => hx'S (e ▸ hpS)
    have hyp : y' ≠ φ0 0 := fun e => hy'S (by rw [e]; exact hpS)
    have hξ0 : ξ x' (φ0 0) = yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x' := hξ x' hx' _ hpS
    have hsd := hfoc.2.1
    have hsQ := hfoc.2.2
    rw [← hξ0] at hsd hsQ
    have hsh : shiftChart φ0 0 = φ0 := shiftChart_zero_eq φ0
    have hcz := yi_prop32_criticalZero_of_focus hG1 hG2 hR hU1 hU2 hφ0c hpU hx'U hxp
      (hDx.hξ1 _ hpS) hmatch' hfoc.1 hsd (by rw [hsh]; exact hsQ)
    have hyF : (metricFlow hG2 hR s' (φ0 0, ξ x' (φ0 0))).1 = y' := by rw [hξ0]
    rw [hyF] at hcz
    have hfc : ContDiffAt ℝ 2 (yiR hG1 hG2 hR U x' y') (φ0 0) :=
      ((contDiffAt_polarCalib_base hG2 hR hU2 hpU hy'U hyp).sub
        (contDiffAt_polarCalib_base hG1 hR hU1 hpU hx'U hxp)).of_le (by norm_num)
    exact (isCriticalZero_comp_iff hfc (hh _ hpS) (hφ0c.contDiffAt.of_le (by norm_num)) h0
      (hhL _ hpS) hrange).1 hcz
  -- Prop 3.2 over `Σ`: `y'` is the focus from `y` for `x'`, in the chart `φ` at `w0`
  have hall := yi_prop32_on_sigma hG1 hG2 hR hU1 hU2 hd hS hcov hh hh0 hhL hSU hx'U hy'U
    hx'S hy'S hDx (hdich x' hx' s' hfoc hy'i') (hopen x' hx' s' hfoc hy'i')
    (hφ0.2.2.1 ⟨0, h00, rfl⟩) hseed
  obtain ⟨s1, hs1, hQ, hreach⟩ := (yiChartFocus_iff_lagrange hG1 hG2 hR hU1 hU2 hd hh hh0 hhL
    hSU hx'U hy'U hx'S hy'S hDx hφ (hdich x' hx' s' hfoc hy'i' φ V hφ) hw0).2 (hall _ hy).1
  have hξy : ξ x' (φ w0) = Θ x' := hξ x' hx' _ hy
  rw [hξy] at hQ hreach
  have hdom : s1 • Θ x' ∈ metricPolarDomain hG2 hR (φ w0) U := hξy ▸ hDx.hdom _ hy s1 hs1
  obtain ⟨v, hv⟩ := exists_ne (0 : Ed 2)
  refine hz1 s1 hs1.1 hdom ⟨v, hv, hQ v hv⟩ ?_
  rw [hreach]
  convert hz2 using 1

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
