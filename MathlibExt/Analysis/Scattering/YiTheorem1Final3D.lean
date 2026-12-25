/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusExists3D
public import MathlibExt.Analysis.Scattering.YiCollar3D
public import MathlibExt.Analysis.Scattering.YiTheorem1Extend3D
public import MathlibExt.Analysis.Scattering.YiMatchedRaysGlobal3D
public import MathlibExt.Analysis.Scattering.YiFocusFrontier3D
public import MathlibExt.Analysis.Scattering.YiSigmaDischarge3D
public import MathlibExt.Analysis.Scattering.YiRayBound3D
public import MathlibExt.Analysis.Scattering.YiFocusOpen3D

/-!
# Yi's Theorem 1, (ii) ⇒ (i), for Yi's map `F` (BR3, final join)

PARTIAL. Yi, arXiv 2612.02842, Theorem 1: for two simple metrics on `M` with the same induced
boundary metric, if the boundary Hessian of `R(x, y, ·)` is semidefinite at every critical point
(Yi's condition (ii)), the metrics are isometric by a map fixing the boundary.

`yi_theorem1_yiF` runs the whole chain for the map `F = yiF` built from one boundary point
`p₀ = φ₀ 0` (`YiFocusPoint3D`):
* `F` maps `M°` into `M°` and is `C¹` there (`yi_focus_all`, `yi_focus_contDiffAt`, Prop 3.4);
* the collar estimate at `p₀` (`yi_collar`, Prop 3.3);
* (9), (10), `dc = 0`, `c = 0`, Lemma 2.1, Lemma 2.2, surjectivity and extension
  (`yi_theorem1_full`).

Its conclusion: `F` preserves the boundary distance functions, `dF` is a linear isometry, `F` is
injective and distance-preserving on `M°`, `F '' M° = M°`, and its extension by the identity on
`∂M` is continuous on `M`, fixes `∂M` and is a bijection of `M`.

`yi_theorem1_main` discharges `YiOnMatchedRays` by `yi_onMatchedRays_yiF_std` (Prop 3.2 over all
of `Σ`, with `YiSigmaData` and the chart dichotomy from Yi's standing hypotheses), and Yi's
boundary case of Prop 3.4 (`YiFocusAvoidsFrontier`) by `yi_focusAvoidsFrontier` (re-launch from
the boundary point, Prop 3.2 + Lemma 3.1 there), with `N = ∇h` for a defining function `h` of `Σ`.

The ray bound of Prop 3.2 is `τ = yiTau` (`YiRayBound3D`), needed and proved only at critical
points. The chart-wise openness of the focus set (Prop 3.2 steps (b)-(d)) is
`yi_chartFocus_open` (`YiFocusOpen3D`). No named input is left: every hypothesis of
`yi_theorem1_main` is a standing condition of Yi's setting
(equal boundary metrics, strict convexity, condition (ii) in every chart, convexity,
connectedness, charts, a `C²` defining function of `Σ`, the inward normal geodesics at `p₀`).

This is a machine check of Yi's Theorem 1 under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Calculus.DefiningFunction

variable {d : ℕ}

section Final

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)
  {R : ℝ} (hR : 0 < R)

/-- **Yi's Theorem 1, (ii) ⇒ (i), for `F = yiF`.** -/
theorem yi_theorem1_yiF {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hMc : IsCompact M) (hMU : M ⊆ U)
    (hM1 : IsMetricConvexIn hG1 hR U M) (hM2 : IsMetricConvexIn hG2 hR U M)
    {g1 g2 : AnisoMatR d} (hg1 : ∀ x v, (g1 x).mulVec (G1 x v).ofLp = v.ofLp)
    (hg2 : ∀ x v, (g2 x).mulVec (G2 x v).ofLp = v.ofLp)
    (hΩc : IsPreconnected (interior M)) (hS : IsPreconnected (frontier M))
    (hcov : IsChartCovered (frontier M))
    {φ0 : Ed 2 → Ed d} (hφ0 : ContDiff ℝ 3 φ0) (hp0 : φ0 0 ∈ frontier M) {n : Ed d} (hn : n ≠ 0)
    (hcon : ∀ u, ⟪n, fderiv ℝ φ0 0 u⟫ = 0) (hinj : ∀ v, v ≠ 0 → fderiv ℝ φ0 0 v ≠ 0)
    (hnorm : ∀ v, (∀ u, ⟪v, fderiv ℝ φ0 0 u⟫ = 0) → ∃ c : ℝ, v = c • n)
    (hbd : ∀ u, ⟪n, u⟫ = 0 →
      ⟪(cometricEquiv hG1 (φ0 0)).symm u, u⟫ = ⟪(cometricEquiv hG2 (φ0 0)).symm u, u⟫)
    (hin1 : ∀ x ∈ M, x ≠ φ0 0 → 0 < ⟪n, G1 (φ0 0) (metricInitCovector hG1 hR U (φ0 0) x)⟫)
    (hin2 : ∀ y ∈ M, y ≠ φ0 0 → 0 < ⟪n, G2 (φ0 0) (metricInitCovector hG2 hR U (φ0 0) y)⟫)
    (hII : YiCondII hG1 hG2 hR U M φ0 {0})
    (hfr : YiFocusAvoidsFrontier hG1 hG2 hR U M φ0 n)
    {ν1 ν2 : Ed d} (hν1 : metricHam G1 (φ0 0, ν1) = 1 / 2) (hν2 : metricHam G2 (φ0 0, ν2) = 1 / 2)
    (hcon1 : ∀ u, ⟪ν1, fderiv ℝ φ0 0 u⟫ = 0) (hcon2 : ∀ u, ⟪ν2, fderiv ℝ φ0 0 u⟫ = 0)
    (hν1in : 0 < ⟪n, G1 (φ0 0) ν1⟫) (hν2in : 0 < ⟪n, G2 (φ0 0) ν2⟫)
    (hMray : ∃ τM > 0, ∀ s ∈ Ioc 0 τM,
      (metricFlow hG1 hR s (φ0 0, ν1)).1 ∈ interior M ∧
        (metricFlow hG2 hR s (φ0 0, ν2)).1 ∈ interior M)
    (hcrit : YiOnMatchedRays hG1 hG2 hR U M (yiF hG1 hG2 hR U φ0 n)) :
    let F := yiF hG1 hG2 hR U φ0 n
    (∀ x ∈ interior M, ∀ p ∈ frontier M,
        metricPolarCalib hG2 hR U p (F x) = metricPolarCalib hG1 hR U p x) ∧
      (∀ x ∈ interior M, ∀ α, metricNorm G1 x (ContinuousLinearMap.adjoint (fderiv ℝ F x) α) =
        metricNorm G2 (F x) α) ∧
      (∀ x ∈ interior M, ∀ x' ∈ interior M, x ≠ x' →
        F x ≠ F x' ∧ metricPolarCalib hG2 hR U (F x') (F x) = metricPolarCalib hG1 hR U x' x) ∧
      F '' interior M = interior M ∧ ContinuousOn (yiExtend M F) M ∧
      (∀ p ∈ frontier M, yiExtend M F p = p) ∧ BijOn (yiExtend M F) M M := by
  intro F
  have hp0U : φ0 0 ∈ U := hMU (hMc.isClosed.frontier_subset hp0)
  have hall := yi_focus_all hG1 hG2 hR hU1 hU2 hMc hMU hM2 hΩc hφ0 hp0 hn hcon hinj hnorm hbd
    hin1 hin2 hII hfr hν1 hν2 hcon1 hcon2 hν1in hν2in hMray
  have hsm := yi_focus_contDiffAt hG1 hG2 hR hU1 hU2 hMc hMU hM2 hΩc hφ0 hp0 hn hcon hinj hnorm
    hbd hin1 hin2 hII hfr hν1 hν2 hcon1 hcon2 hν1in hν2in hMray
  have hF : ∀ x ∈ interior M, F x ∈ interior M := fun x hx => (hall x hx).2.2
  have hFd : ∀ x ∈ interior M, DifferentiableAt ℝ F x := fun x hx =>
    (hsm x hx).differentiableAt (by norm_num)
  obtain ⟨τM, hτM, hMr⟩ := hMray
  have hspan : ∀ ν : Ed d, (∀ u, ⟪ν, fderiv ℝ φ0 0 u⟫ = 0) → ν ∈ Submodule.span ℝ {n} := by
    intro ν hν
    obtain ⟨c, hc⟩ := hnorm ν hν
    exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  have hcol : YiCollar hG1 hG2 hR U M F (φ0 0) :=
    yi_collar hG1 hG2 hR hU1 hU2 hφ0 (ν1 := fun _ => ν1) (ν2 := fun _ => ν2) contDiff_const
      contDiff_const isCompact_singleton (mem_singleton 0)
      (by rintro w rfl; exact hp0U) (by rintro w rfl; exact hν1) (by rintro w rfl; exact hν2)
      (by rintro w rfl; exact hcon1) (by rintro w rfl; exact hcon2) (by rintro w rfl; exact hinj)
      (by rintro w rfl v; exact hbd _ (hcon v))
      ⟨τM, hτM, fun w hw s hs => by
        obtain rfl := hw
        exact ⟨interior_subset (hMr s hs).1, interior_subset (hMr s hs).2⟩⟩
      ⟨τM, hτM, fun s hs => (hMr s hs).1⟩ hII hn hbd (hspan ν1 hcon1) (hspan ν2 hcon2)
      hν1in hν2in
  exact yi_theorem1_full hG1 hG2 hR hU1 hU2 hMc hMU hM1 hM2 hg1 hg2 hΩc hS hcov hp0 hF hFd hcrit
    hcol

/-- **Yi's Theorem 1, (ii) ⇒ (i), for `F = yiF`, with Prop 3.2 over `Σ` and Yi's boundary case
discharged.** `Σ = ∂M = {h = 0}`, conormal `N = ∇h` (`yiN`), covectors `yiXi`; `F` is built at
`p₀ = φ₀ 0` with `n = N p₀`. The hypotheses are Yi's standing ones: equal induced boundary metrics
(`hbd`), strict convexity at every boundary point (`hin1`, `hin2`), Yi's condition (ii) in every
immersed chart (`hII`), the normal geodesics at `p₀` (`hMray`). The chart-wise openness of the
focus set (Prop 3.2 steps (b)-(d)) is proved (`yi_chartFocus_open`). -/
theorem yi_theorem1_main {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) (hMc : IsCompact M) (hMU : M ⊆ U)
    (hM1 : IsMetricConvexIn hG1 hR U M) (hM2 : IsMetricConvexIn hG2 hR U M)
    {g1 g2 : AnisoMatR d} (hg1 : ∀ x v, (g1 x).mulVec (G1 x v).ofLp = v.ofLp)
    (hg2 : ∀ x v, (g2 x).mulVec (G2 x v).ofLp = v.ofLp)
    (hΩc : IsPreconnected (interior M)) (hS : IsPreconnected (frontier M))
    (hcovI : IsImmersedChartCovered (frontier M)) {h : Ed d → ℝ}
    (hh : ∀ p ∈ frontier M, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ frontier M, h p = 0)
    (hhL : ∀ p ∈ frontier M, fderiv ℝ h p ≠ 0) {φ0 : Ed 2 → Ed d} {V0 : Set (Ed 2)}
    (hφ0 : IsImmersedChartOn (frontier M) φ0 V0) (h00 : (0 : Ed 2) ∈ V0)
    (hnorm : ∀ v, (∀ u, ⟪v, fderiv ℝ φ0 0 u⟫ = 0) → ∃ c : ℝ, v = c • yiN h (φ0 0))
    (hbd : ∀ p ∈ frontier M, ∀ u, fderiv ℝ h p u = 0 →
      ⟪(cometricEquiv hG1 p).symm u, u⟫ = ⟪(cometricEquiv hG2 p).symm u, u⟫)
    (hin1 : ∀ p ∈ frontier M, ∀ x ∈ M, x ≠ p →
      0 < ⟪yiN h p, G1 p (metricInitCovector hG1 hR U p x)⟫)
    (hin2 : ∀ p ∈ frontier M, ∀ y ∈ M, y ≠ p →
      0 < ⟪yiN h p, G2 p (metricInitCovector hG2 hR U p y)⟫)
    (hII : ∀ φ V, IsImmersedChartOn (frontier M) φ V → YiCondII hG1 hG2 hR U M φ V)
    {ν1 ν2 : Ed d} (hν1 : metricHam G1 (φ0 0, ν1) = 1 / 2) (hν2 : metricHam G2 (φ0 0, ν2) = 1 / 2)
    (hcon1 : ∀ u, ⟪ν1, fderiv ℝ φ0 0 u⟫ = 0) (hcon2 : ∀ u, ⟪ν2, fderiv ℝ φ0 0 u⟫ = 0)
    (hν1in : 0 < ⟪yiN h (φ0 0), G1 (φ0 0) ν1⟫) (hν2in : 0 < ⟪yiN h (φ0 0), G2 (φ0 0) ν2⟫)
    (hMray : ∃ τM > 0, ∀ s ∈ Ioc 0 τM,
      (metricFlow hG1 hR s (φ0 0, ν1)).1 ∈ interior M ∧
        (metricFlow hG2 hR s (φ0 0, ν2)).1 ∈ interior M) :
    let F := yiF hG1 hG2 hR U φ0 (yiN h (φ0 0))
    (∀ x ∈ interior M, ∀ p ∈ frontier M,
        metricPolarCalib hG2 hR U p (F x) = metricPolarCalib hG1 hR U p x) ∧
      (∀ x ∈ interior M, ∀ α, metricNorm G1 x (ContinuousLinearMap.adjoint (fderiv ℝ F x) α) =
        metricNorm G2 (F x) α) ∧
      (∀ x ∈ interior M, ∀ x' ∈ interior M, x ≠ x' →
        F x ≠ F x' ∧ metricPolarCalib hG2 hR U (F x') (F x) = metricPolarCalib hG1 hR U x' x) ∧
      F '' interior M = interior M ∧ ContinuousOn (yiExtend M F) M ∧
      (∀ p ∈ frontier M, yiExtend M F p = p) ∧ BijOn (yiExtend M F) M M := by
  -- Prop 3.2 steps (b)-(d) in every immersed chart (`YiFocusOpen3D`)
  have hopen : ∀ x ∈ interior M,
      IsYiFocusTime hG1 hG2 hR U φ0 (yiN h (φ0 0)) x
        (yiFocusTime hG1 hG2 hR U φ0 (yiN h (φ0 0)) x) →
      yiF hG1 hG2 hR U φ0 (yiN h (φ0 0)) x ∈ interior M →
      ∀ φ V, IsImmersedChartOn (frontier M) φ V → IsPreconnected V →
      ∀ w ∈ V, YiChartFocus hG1 hG2 hR U φ (yiXi G2 hG1 hR U h x)
          (yiTau hG1 hG2 hR U M h (yiF hG1 hG2 hR U φ0 (yiN h (φ0 0)) x) x) x
          (yiF hG1 hG2 hR U φ0 (yiN h (φ0 0)) x) w →
        ∃ W ∈ 𝓝 w, ∀ w' ∈ W ∩ V, YiChartFocus hG1 hG2 hR U φ (yiXi G2 hG1 hR U h x)
          (yiTau hG1 hG2 hR U M h (yiF hG1 hG2 hR U φ0 (yiN h (φ0 0)) x) x) x
          (yiF hG1 hG2 hR U φ0 (yiN h (φ0 0)) x) w' :=
    fun x hx _ hyi φ V hφ _ w hw hf => yi_chartFocus_open hG1 hG2 hR hU1 hU2 hd hMc hMU hM2 hcovI
      hh hh0 hhL hbd hin1 hin2 hx hyi hφ (hII φ V hφ) hw hf
  set n := yiN h (φ0 0) with hn_def
  have hp0 : φ0 0 ∈ frontier M := hφ0.2.2.1 ⟨0, h00, rfl⟩
  have hSU : frontier M ⊆ U := (hMc.isClosed.frontier_subset).trans hMU
  have hIU : interior M ⊆ U := interior_subset.trans hMU
  have hp0U : φ0 0 ∈ U := hSU hp0
  have hinj : ∀ v, v ≠ 0 → fderiv ℝ φ0 0 v ≠ 0 := fun v hv h' =>
    hv ((hφ0.2.2.2 0 h00) (h'.trans (map_zero _).symm))
  have hn : n ≠ 0 := yiN_ne_zero (hhL _ hp0)
  have hcon : ∀ u, ⟪n, fderiv ℝ φ0 0 u⟫ = 0 := by
    intro u
    rw [hn_def, inner_yiN]
    have hφd : DifferentiableAt ℝ φ0 0 := (hφ0.1.differentiable (by norm_num)) 0
    have hhd : DifferentiableAt ℝ h (φ0 0) := (hh _ hp0).differentiableAt (by norm_num)
    have h0 : ∀ᶠ w' in 𝓝 (0 : Ed 2), h (φ0 w') = 0 := by
      filter_upwards [hφ0.2.1.mem_nhds h00] with w' hw' using hh0 _ (hφ0.2.2.1 ⟨w', hw', rfl⟩)
    have hmem : fderiv ℝ φ0 0 u ∈ LinearMap.ker (fderiv ℝ h (φ0 0) : Ed d →ₗ[ℝ] ℝ) :=
      MathlibExt.Analysis.Calculus.DefiningFunction.range_fderiv_le_ker hφd hhd h0 ⟨u, rfl⟩
    simpa using hmem
  have hbdN : ∀ p ∈ frontier M, ∀ u, ⟪yiN h p, u⟫ = 0 →
      ⟪(cometricEquiv hG1 p).symm u, u⟫ = ⟪(cometricEquiv hG2 p).symm u, u⟫ :=
    fun p hp u hu => hbd p hp u (by rw [← inner_yiN]; exact hu)
  have hII0 : YiCondII hG1 hG2 hR U M φ0 {0} := by
    rintro w rfl; exact hII φ0 V0 hφ0 0 h00
  -- the focus time from `p₀` is unique, so a focus time is `yiFocusTime`
  have hfs : ∀ x ∈ interior M, ∀ s, IsYiFocusTime hG1 hG2 hR U φ0 n x s →
      s = yiFocusTime hG1 hG2 hR U φ0 n x ∧
        IsYiFocusTime hG1 hG2 hR U φ0 n x (yiFocusTime hG1 hG2 hR U φ0 n x) := by
    intro x hx s hs
    have hne : x ≠ φ0 0 := fun e => hp0.2 (e ▸ hx)
    have hspec := matchedCovector_spec hG1 hG2 hn (hbdN _ hp0)
      (metricHam_initCovector hG1 hR hU1 hp0U (hIU hx) hne)
      (hin1 _ hp0 x (interior_subset hx) hne)
    have hs' := yiFocusTime_spec hG1 hG2 hR ⟨s, hs⟩
    exact ⟨yi_focusTime_unique hG1 hG2 hR hU2 hφ0.1 hp0U hspec.2.1
      (yi_launch_transverse hcon hinj hspec.2.2) hs hs', hs'⟩
  set τ : Ed d → Ed d → ℝ := fun x => yiTau hG1 hG2 hR U M h (yiF hG1 hG2 hR U φ0 n x) x
    with hτ_def
  have hSM : frontier M ⊆ M := hMc.isClosed.frontier_subset
  -- the per-point data and the dichotomy at critical points, for `τ = yiTau`
  have hDc : ∀ x ∈ interior M, yiF hG1 hG2 hR U φ0 n x ∈ interior M →
      YiSigmaDataCrit hG1 hG2 hR U (frontier M) h (yiN h) (yiXi G2 hG1 hR U h x) (τ x) x
        (yiF hG1 hG2 hR U φ0 n x) := fun x hx hyi =>
    yiSigmaDataCrit_of hG1 hG2 hR hU1 hU2 hd hM2 hcovI hh hh0 hhL hSU hSM hMU (hIU hx)
      (fun h' => h'.2 hx) hyi (fun h' => h'.2 hyi) hbd
      (fun p hp => hin1 p hp x (interior_subset hx) fun e => (e ▸ hp).2 hx)
      (fun p hp => hin2 p hp _ (interior_subset hyi) fun e => (e ▸ hp).2 hyi)
  have hdc : ∀ x ∈ interior M, yiF hG1 hG2 hR U φ0 n x ∈ interior M →
      ∀ φ V, IsImmersedChartOn (frontier M) φ V → ∀ w ∈ V,
        IsLagrangeCriticalZero (yiR hG1 hG2 hR U x (yiF hG1 hG2 hR U φ0 n x)) h (φ w) →
        YiChartDichotomy hG1 hG2 hR U φ (yiXi G2 hG1 hR U h x) (τ x) x w :=
    fun x hx hyi φ V hφ => yiChartDichotomy_crit_of hG1 hG2 hR hU1 hU2 hd hM2 hcovI hh hh0 hhL
      hSU hSM hMU (hIU hx) (interior_subset hx) (fun h' => h'.2 hx) hyi (fun h' => h'.2 hyi) hbd
      (fun p hp => hin1 p hp x (interior_subset hx) fun e => (e ▸ hp).2 hx)
      (fun p hp => hin2 p hp _ (interior_subset hyi) fun e => (e ▸ hp).2 hyi) hφ (hII φ V hφ)
  -- Yi's `y ∈ Σ` case
  have hfr : YiFocusAvoidsFrontier hG1 hG2 hR U M φ0 n := by
    refine yi_focusAvoidsFrontier_crit hG1 hG2 hR hU1 hU2 hd hSU hIU hS hcovI hh hh0 hhL hφ0 h00
      (fun p _ u => inner_yiN h p u) (ξ := yiXi G2 hG1 hR U h) (τ := τ) (fun x _ p _ => rfl)
      hbdN (fun p hp x hx => hin1 p hp x (interior_subset hx) fun e => (e ▸ hp).2 hx) ?_ ?_ ?_
    · intro x hx s hs hyi
      obtain ⟨heq, -⟩ := hfs x hx s hs
      rw [heq] at hyi ⊢
      exact hDc x hx hyi
    · intro x hx s hs hyi
      obtain ⟨heq, -⟩ := hfs x hx s hs
      rw [heq] at hyi ⊢
      exact hdc x hx hyi
    · intro x hx s hs hyi
      obtain ⟨heq, hspec⟩ := hfs x hx s hs
      rw [heq] at hyi ⊢
      exact hopen x hx hspec hyi
  have hall := yi_focus_all hG1 hG2 hR hU1 hU2 hMc hMU hM2 hΩc hφ0.1 hp0 hn hcon hinj hnorm
    (hbdN _ hp0) (hin1 _ hp0) (hin2 _ hp0) hII0 hfr hν1 hν2 hcon1 hcon2 hν1in hν2in hMray
  have hcrit := yi_onMatchedRays_yiF_crit hG1 hG2 hR hU1 hU2 hd hSU hIU hS hcovI hh hh0 hhL
    (N := yiN h) (ξ := yiXi G2 hG1 hR U h) (τ := τ) hφ0 h00
    (fun x _ => yiXi_eq_yiLaunch hG1 hR U h φ0 x) (fun x hx => ⟨_, (hall x hx).1⟩)
    (fun x hx => hIU (hall x hx).2.2) (fun x hx h' => h'.2 (hall x hx).2.2)
    (fun x hx => hDc x hx (hall x hx).2.2) (fun x hx => hdc x hx (hall x hx).2.2)
    (fun x hx => hopen x hx (hall x hx).1 (hall x hx).2.2)
  exact yi_theorem1_yiF hG1 hG2 hR hU1 hU2 hMc hMU hM1 hM2 hg1 hg2 hΩc hS
    hcovI.isChartCovered hφ0.1 hp0 hn hcon hinj hnorm (hbdN _ hp0) (hin1 _ hp0) (hin2 _ hp0) hII0
    hfr
    hν1 hν2 hcon1 hcon2 hν1in hν2in hMray hcrit

end Final

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
