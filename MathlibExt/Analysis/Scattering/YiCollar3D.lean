/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusPoint3D

/-!
# Yi's collar estimate for the map `F` (BR3, wiring rung W4)

Yi, arXiv 2612.02842, Proposition 3.3 and the end of §3: near the boundary point `p₀`, the map
`F` of `YiFocusPoint3D` sends the point `x = x_{p₀}(t)` at time `t` on the inward `G1`-normal
ray to the point `y(s₀)` on the inward `G2`-normal ray with `s₀ ∈ (t/2, 2t)`. This is the
hypothesis `YiCollar` of `yi_theorem1_interior` (used there to show `c = 0`).

* `yiQ_strictAntiOn_ray`: Yi's Lemma 3.2 along a whole ray in the polar domain, up to and
  including its end: for `v ≠ 0`, `s ↦ yiQ s v` is strictly decreasing on `(0, τ]`. No use of
  condition (ii).
* `isYiFocusTime_unique_of_dichotomy`: a focus time `s₀` with `yiQ` positive definite on
  `(0, s₀)` is the only focus time of `x` (any `s` with `s • Θ` in the polar domain).
* `yi_collar_focusTime`: on the normal ray at `p₀ = φ₀ 0`, the focus time of `x_{p₀}(t)` exists,
  is unique, lies in `(t/2, 2t)`, and `F x = y(s₀)`.
* `yi_collar`: `YiCollar` for `F = yiF`.

Named inputs, as in `yi_prop33_focus`: `C³` normal fields `ν1`, `ν2` over a compact `K ∋ 0`,
unit and conormal; Yi's condition (ii) on `K`; the normal rays stay in `M` (`hMray`); and, new
here, the `G1`-normal ray at `p₀` enters `interior M` (`hMint`). The conormal `n` of `yiF` is
tied to the normals by `ν1 0, ν2 0 ∈ span {n}`, both inward (`0 < ⟪n, G p ν⟫`), and the induced
boundary metrics agree on `n⊥` (`hbdn`, the hypothesis of `matchedCovector_spec`).

This is part of a machine check of Yi's Theorem 1 under Yi's condition. It proves nothing about
which metrics satisfy the condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open EikonalHessian MathlibExt.Analysis.Calculus.FocusTime

variable {d m : ℕ}

section Collar

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)
  {R : ℝ} (hR : 0 < R)

/-- **Yi's Lemma 3.2 on a closed-at-the-end ray.** If the unit `G2`-ray from `(p, θ)` is in the
polar domain up to `τ` and the chart `φ` (with `φ 0 = p`) is transverse to it, then for `v ≠ 0`
the boundary Hessian `yiQ s v` is strictly decreasing in `s` on `(0, τ]`. -/
theorem yiQ_strictAntiOn_ray {U : Set (Ed d)} (hU2 : IsMetricSimpleOn hG2 hR U)
    {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ) {p θ x : Ed d} (hp : φ 0 = p) (hpU : p ∈ U)
    (hθ : metricHam G2 (p, θ) = 1 / 2) {τ : ℝ} (hτ : 0 < τ)
    (hτθ : τ • θ ∈ metricPolarDomain hG2 hR p U)
    (htr : ∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p θ}) {v : Ed m} (hv : v ≠ 0) :
    StrictAntiOn (fun s => yiQ hG1 hG2 hR U φ p θ x s v) (Ioc 0 τ) := by
  set y : ℝ → Ed d := fun s => (metricFlow hG2 hR s (p, θ)).1 with hydef
  have hφ0U : φ 0 ∈ U := by rw [hp]; exact hpU
  have hray : ∀ s ∈ Ioc 0 τ, s • θ ∈ metricPolarDomain hG2 hR p U ∧ y s ∈ U ∧ y s ≠ p :=
    fun s hs => ray_mem hG2 hR hU2 hpU hθ hτ hτθ hs
  have hqC : ContDiff ℝ 3 (fun a : ℝ => φ (a • v)) := hφ.comp (contDiff_id.smul contDiff_const)
  have hq0 : (fun a : ℝ => φ (a • v)) 0 = p := by simp [hp]
  have hu : deriv (fun a : ℝ => φ (a • v)) 0 ∉ Submodule.span ℝ {G2 p θ} := by
    rw [deriv_comp_smul_zero hφ]; exact htr v hv
  -- near every `s ∈ (0, τ]` the chart Hessian is the parameter Hessian of `polarFamily`
  have hev : ∀ s ∈ Ioc 0 τ,
      (fun s' => da (da (polarFamily hG2 hR U (fun a => φ (a • v)))) (y s', 0)) =ᶠ[𝓝 s]
        fun s' => chartHess hG2 hR U φ (y s') v := by
    intro s hs
    have hc : ContinuousAt y s :=
      ((contDiff_metricFlow_fst hG2 hR 0).continuous.comp
        ((continuous_const (y := (p, θ))).prodMk continuous_id)).continuousAt
    have hnear : ∀ᶠ s' in 𝓝 s, y s' ∈ U ∧ y s' ≠ p :=
      (hc.eventually (hU2.isOpen.mem_nhds (hray s hs).2.1)).and
        (hc.eventually (isOpen_ne.mem_nhds (hray s hs).2.2))
    filter_upwards [hnear] with s' hs'
    exact da_da_polarFamily_eq_chartHess hG2 hR hU2 hφ hφ0U hs'.1 (by rw [hp]; exact hs'.2) v
  have hder : ∀ s ∈ Ioc 0 τ, ∃ D < 0,
      HasDerivAt (fun s' => yiQ hG1 hG2 hR U φ p θ x s' v) D s := by
    intro s hs
    obtain ⟨D, hD, hdD⟩ := hasDerivAt_hessian_metricPolarCalib_neg hG2 hR hU2 hqC hpU hq0 hθ
      hs.1 (hray s hs).1 hu
    refine ⟨D, hD, ?_⟩
    have h := (hdD.congr_of_eventuallyEq (hev s hs).symm).sub_const
      (chartHess hG1 hR U φ x v)
    simpa only [yiQ, sub_zero] using h
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 τ) (fun s hs => ?_) fun s hs => ?_
  · obtain ⟨D, -, hdD⟩ := hder s hs
    exact hdD.continuousAt.continuousWithinAt
  · rw [interior_Ioc] at hs
    obtain ⟨D, hD, hdD⟩ := hder s ⟨hs.1, hs.2.le⟩
    rw [hdD.deriv]; exact hD

/-- **Uniqueness of the focus time.** Let `s₀ > 0` be a focus time of `x` along the unit
`G2`-ray from `(p, θ)` with `yiQ` positive definite on `(0, s₀)`. Then any `s > 0` with
`s • θ` in the polar domain at which `yiQ s` vanishes on some `v ≠ 0` equals `s₀`. -/
theorem focusTime_unique_of_posDef [Nontrivial (Ed m)] {U : Set (Ed d)}
    (hU2 : IsMetricSimpleOn hG2 hR U)
    {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ) {p θ x : Ed d} (hp : φ 0 = p) (hpU : p ∈ U)
    (hθ : metricHam G2 (p, θ) = 1 / 2)
    (htr : ∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p θ}) {s₀ : ℝ}
    (hz₀ : ∀ v, v ≠ 0 → yiQ hG1 hG2 hR U φ p θ x s₀ v = 0)
    (hpd : ∀ s ∈ Ioo 0 s₀, PosDef (yiQ hG1 hG2 hR U φ p θ x s)) (hs₀ : 0 < s₀)
    {s : ℝ} (hs : 0 < s) (hsθ : s • θ ∈ metricPolarDomain hG2 hR p U)
    (hz : ∀ v, v ≠ 0 → yiQ hG1 hG2 hR U φ p θ x s v = 0) : s = s₀ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : Ed m)
  rcases lt_trichotomy s s₀ with h | h | h
  · have := hpd s ⟨hs, h⟩ v hv
    rw [hz v hv] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have hanti := yiQ_strictAntiOn_ray hG1 hG2 hR (x := x) hU2 hφ hp hpU hθ hs hsθ htr hv
    have := hanti ⟨hs₀, h.le⟩ ⟨hs, le_rfl⟩ h
    simp only at this
    rw [hz v hv, hz₀ v hv] at this
    exact absurd this (lt_irrefl _)

/-- **Yi's collar, focus-time form.** On the inward normal ray at `p₀ = φ₀ 0`, for small `t > 0`
the point `x = x_{p₀}(t)` lies in `interior M`, `r1_{p₀}(x) = t`, its launch covector from `p₀` is
the `G2`-normal `ν2 0`, it has exactly one focus time `s₀`, `s₀ ∈ (t/2, 2t)`,
`F x = y(s₀)` and `r2_{p₀}(F x) = s₀`. -/
theorem yi_collar_focusTime {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ0 : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ0)
    {ν1 ν2 : Ed 2 → Ed d} (hν1 : ContDiff ℝ 3 ν1) (hν2 : ContDiff ℝ 3 ν2)
    {K : Set (Ed 2)} (hK : IsCompact K) (h0K : (0 : Ed 2) ∈ K) (hKU : ∀ w ∈ K, φ0 w ∈ U)
    (hunit1 : ∀ w ∈ K, metricHam G1 (φ0 w, ν1 w) = 1 / 2)
    (hunit2 : ∀ w ∈ K, metricHam G2 (φ0 w, ν2 w) = 1 / 2)
    (hcon1 : ∀ w ∈ K, ∀ v, ⟪ν1 w, fderiv ℝ φ0 w v⟫ = 0)
    (hcon2 : ∀ w ∈ K, ∀ v, ⟪ν2 w, fderiv ℝ φ0 w v⟫ = 0)
    (hinj : ∀ w ∈ K, ∀ v, v ≠ 0 → fderiv ℝ φ0 w v ≠ 0)
    (hbdry : ∀ w ∈ K, ∀ v,
      ⟪(cometricEquiv hG1 (φ0 w)).symm (fderiv ℝ φ0 w v), fderiv ℝ φ0 w v⟫ =
        ⟪(cometricEquiv hG2 (φ0 w)).symm (fderiv ℝ φ0 w v), fderiv ℝ φ0 w v⟫)
    (hMray : ∃ τM > 0, ∀ w ∈ K, ∀ s ∈ Ioc 0 τM,
      (metricFlow hG1 hR s (φ0 w, ν1 w)).1 ∈ M ∧ (metricFlow hG2 hR s (φ0 w, ν2 w)).1 ∈ M)
    (hMint : ∃ τI > 0, ∀ s ∈ Ioc 0 τI, (metricFlow hG1 hR s (φ0 0, ν1 0)).1 ∈ interior M)
    (hII : YiCondII hG1 hG2 hR U M φ0 K)
    {n : Ed d} (hn : n ≠ 0)
    (hbdn : ∀ u, ⟪n, u⟫ = 0 →
      ⟪(cometricEquiv hG1 (φ0 0)).symm u, u⟫ = ⟪(cometricEquiv hG2 (φ0 0)).symm u, u⟫)
    (hν1n : ν1 0 ∈ Submodule.span ℝ {n}) (hν2n : ν2 0 ∈ Submodule.span ℝ {n})
    (hin1 : 0 < ⟪n, G1 (φ0 0) (ν1 0)⟫) (hin2 : 0 < ⟪n, G2 (φ0 0) (ν2 0)⟫) :
    ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀,
      (metricFlow hG1 hR t (φ0 0, ν1 0)).1 ∈ interior M ∧
      metricPolarCalib hG1 hR U (φ0 0) (metricFlow hG1 hR t (φ0 0, ν1 0)).1 = t ∧
      yiLaunch G2 hG1 hR U φ0 n (metricFlow hG1 hR t (φ0 0, ν1 0)).1 = ν2 0 ∧
      ∃ s₀ ∈ Ioo (t / 2) (2 * t),
        IsYiFocusTime hG1 hG2 hR U φ0 n (metricFlow hG1 hR t (φ0 0, ν1 0)).1 s₀ ∧
        (∀ s, IsYiFocusTime hG1 hG2 hR U φ0 n (metricFlow hG1 hR t (φ0 0, ν1 0)).1 s →
          s = s₀) ∧
        yiF hG1 hG2 hR U φ0 n (metricFlow hG1 hR t (φ0 0, ν1 0)).1 =
          (metricFlow hG2 hR s₀ (φ0 0, ν2 0)).1 ∧
        metricPolarCalib hG2 hR U (φ0 0)
          (yiF hG1 hG2 hR U φ0 n (metricFlow hG1 hR t (φ0 0, ν1 0)).1) = s₀ := by
  set p := φ0 0 with hpdef
  have hpU : p ∈ U := hKU 0 h0K
  have hu1 := hunit1 0 h0K
  have hu2 := hunit2 0 h0K
  obtain ⟨t1, ht1, hP⟩ := yi_prop33_focus hG1 hG2 hR (m := 2) (by norm_num) hU1 hU2 hφ hν1 hν2
    hK hKU hunit1 hunit2 hcon1 hcon2 hinj hbdry hMray hII
  obtain ⟨τ1, hτ1, hτ1U⟩ := exists_flow_mem_open hG1 hR hU1.isOpen (isCompact_singleton (x := 0))
    (f := fun w : Ed 2 => (φ0 w, ν1 w)) (hφ.continuous.prodMk hν1.continuous)
    (fun w hw => by rw [mem_singleton_iff.1 hw]; exact hpU)
  obtain ⟨τ2, hτ2, hτ2U⟩ := exists_flow_mem_open hG2 hR hU2.isOpen (isCompact_singleton (x := 0))
    (f := fun w : Ed 2 => (φ0 w, ν2 w)) (hφ.continuous.prodMk hν2.continuous)
    (fun w hw => by rw [mem_singleton_iff.1 hw]; exact hpU)
  have hτ1θ : τ1 • ν1 0 ∈ metricPolarDomain hG1 hR p U :=
    smul_mem_metricPolarDomain_of_flow hG1 hR hu1 hτ1 (hτ1U 0 rfl)
  have hτ2θ : τ2 • ν2 0 ∈ metricPolarDomain hG2 hR p U :=
    smul_mem_metricPolarDomain_of_flow hG2 hR hu2 hτ2 (hτ2U 0 rfl)
  obtain ⟨τI, hτI, hIM⟩ := hMint
  refine ⟨min (min t1 τI) (min τ1 (τ2 / 2)), by positivity, fun t ht => ?_⟩
  have ht0 := ht.1
  have htt1 : t < t1 := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htI : t < τI := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htτ1 : t < τ1 := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htτ2 : t < τ2 / 2 := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set x := (metricFlow hG1 hR t (p, ν1 0)).1 with hxdef
  have hxr := ray_mem hG1 hR hU1 hpU hu1 hτ1 hτ1θ (s := t) ⟨ht0, htτ1.le⟩
  -- the launch covector of `x` is `ν2 0`
  have hinit : metricInitCovector hG1 hR U p x = ν1 0 := by
    have := metricInitCovector_ray hG1 hR hU1 hpU hu1 ht0 hxr.1
    rwa [metricExp_smul_unit hG1 hR hu1 ht0] at this
  have hlaunch : yiLaunch G2 hG1 hR U φ0 n x = ν2 0 := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hν1n
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hν2n
    obtain ⟨-, hm1, hmin⟩ := matchedCovector_spec hG1 hG2 hn hbdn hu1 hin1
    have hν2' : ν2 0 = ν1 0 + (b - a) • n := by rw [← ha, ← hb, ← add_smul]; congr 1; ring
    have hc := matched_covector_unique hG2 (p := p) (n := n) (ξ := ν1 0)
      (c := matchedCoeff G2 p n (ν1 0)) (c' := b - a) hm1 hmin (hν2' ▸ hu2) (hν2' ▸ hin2)
    rw [yiLaunch, hinit, matchedCovector, hc, ← hν2']
  -- Prop 3.3 at `w = 0`
  obtain ⟨-, s₀, hs₀, hz, hbefore, -⟩ := hP 0 h0K t ⟨ht0, htt1⟩
  rw [shiftChart_zero_eq] at hz hbefore
  have hs₀pos : 0 < s₀ := by linarith [hs₀.1]
  have hs₀τ : s₀ ≤ τ2 := by linarith [hs₀.2]
  have hyr := ray_mem hG2 hR hU2 hpU hu2 hτ2 hτ2θ (s := s₀) ⟨hs₀pos, hs₀τ⟩
  have htr : ∀ v, v ≠ 0 → fderiv ℝ φ0 0 v ∉ Submodule.span ℝ {G2 p (ν2 0)} := by
    intro v hv hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have h1 : ⟪ν2 0, G2 p (ν2 0)⟫ = 1 := by
      have := hu2; simp only [metricHam] at this; linarith
    have h0 := hcon2 0 h0K v
    rw [← hc, real_inner_smul_right, h1, mul_one] at h0
    apply hinj 0 h0K v hv
    rw [← hc, h0, zero_smul]
  have hfoc : IsYiFocusTime hG1 hG2 hR U φ0 n x s₀ := by
    refine ⟨hs₀pos, ?_, ?_⟩
    · rw [hlaunch]; exact hyr.1
    · intro v hv; rw [hlaunch]; exact hz v hv
  have huniq : ∀ s, IsYiFocusTime hG1 hG2 hR U φ0 n x s → s = s₀ := by
    rintro s ⟨hs, hsθ, hzs⟩
    rw [hlaunch] at hsθ hzs
    exact focusTime_unique_of_posDef hG1 hG2 hR hU2 hφ rfl hpU hu2 htr hz hbefore hs₀pos hs hsθ
      hzs
  have hF : yiF hG1 hG2 hR U φ0 n x = (metricFlow hG2 hR s₀ (p, ν2 0)).1 := by
    rw [yiF_eq_of_focus hG1 hG2 hR hfoc huniq, hlaunch]
  refine ⟨hIM t ⟨ht0, htI.le⟩, ?_, hlaunch, s₀, hs₀, hfoc, huniq, hF, ?_⟩
  · exact metricPolarCalib_ray hG1 hR hU1 hpU hu1 ht0 hxr.1
  · rw [hF]; exact metricPolarCalib_ray hG2 hR hU2 hpU hu2 hs₀pos hyr.1

/-- **Yi's collar estimate (`YiCollar`) for `F = yiF`.** Under the hypotheses of
`yi_collar_focusTime`, the hypothesis `hcol` of `yi_theorem1_interior` holds for Yi's map `F`
from `p₀ = φ₀ 0`. -/
theorem yi_collar {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ0 : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ0)
    {ν1 ν2 : Ed 2 → Ed d} (hν1 : ContDiff ℝ 3 ν1) (hν2 : ContDiff ℝ 3 ν2)
    {K : Set (Ed 2)} (hK : IsCompact K) (h0K : (0 : Ed 2) ∈ K) (hKU : ∀ w ∈ K, φ0 w ∈ U)
    (hunit1 : ∀ w ∈ K, metricHam G1 (φ0 w, ν1 w) = 1 / 2)
    (hunit2 : ∀ w ∈ K, metricHam G2 (φ0 w, ν2 w) = 1 / 2)
    (hcon1 : ∀ w ∈ K, ∀ v, ⟪ν1 w, fderiv ℝ φ0 w v⟫ = 0)
    (hcon2 : ∀ w ∈ K, ∀ v, ⟪ν2 w, fderiv ℝ φ0 w v⟫ = 0)
    (hinj : ∀ w ∈ K, ∀ v, v ≠ 0 → fderiv ℝ φ0 w v ≠ 0)
    (hbdry : ∀ w ∈ K, ∀ v,
      ⟪(cometricEquiv hG1 (φ0 w)).symm (fderiv ℝ φ0 w v), fderiv ℝ φ0 w v⟫ =
        ⟪(cometricEquiv hG2 (φ0 w)).symm (fderiv ℝ φ0 w v), fderiv ℝ φ0 w v⟫)
    (hMray : ∃ τM > 0, ∀ w ∈ K, ∀ s ∈ Ioc 0 τM,
      (metricFlow hG1 hR s (φ0 w, ν1 w)).1 ∈ M ∧ (metricFlow hG2 hR s (φ0 w, ν2 w)).1 ∈ M)
    (hMint : ∃ τI > 0, ∀ s ∈ Ioc 0 τI, (metricFlow hG1 hR s (φ0 0, ν1 0)).1 ∈ interior M)
    (hII : YiCondII hG1 hG2 hR U M φ0 K)
    {n : Ed d} (hn : n ≠ 0)
    (hbdn : ∀ u, ⟪n, u⟫ = 0 →
      ⟪(cometricEquiv hG1 (φ0 0)).symm u, u⟫ = ⟪(cometricEquiv hG2 (φ0 0)).symm u, u⟫)
    (hν1n : ν1 0 ∈ Submodule.span ℝ {n}) (hν2n : ν2 0 ∈ Submodule.span ℝ {n})
    (hin1 : 0 < ⟪n, G1 (φ0 0) (ν1 0)⟫) (hin2 : 0 < ⟪n, G2 (φ0 0) (ν2 0)⟫) :
    YiCollar hG1 hG2 hR U M (yiF hG1 hG2 hR U φ0 n) (φ0 0) := by
  obtain ⟨t₀, ht₀, h⟩ := yi_collar_focusTime hG1 hG2 hR hU1 hU2 hφ hν1 hν2 hK h0K hKU hunit1
    hunit2 hcon1 hcon2 hinj hbdry hMray hMint hII hn hbdn hν1n hν2n hin1 hin2
  refine ⟨t₀, ht₀, fun t ht => ?_⟩
  obtain ⟨hxM, hr1, -, s₀, hs₀, -, -, -, hr2⟩ := h t ht
  exact ⟨_, hxM, hr1, hr2 ▸ hs₀.1, hr2 ▸ hs₀.2⟩

end Collar

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
