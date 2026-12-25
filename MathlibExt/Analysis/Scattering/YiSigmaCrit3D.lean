/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiSigmaDischarge3D
public import MathlibExt.Analysis.Scattering.YiFocusExists3D

/-!
# Prop 3.2 over `Σ` with the ray bound only at critical points (BR3, W3b, ray bound)

PARTIAL. `yi_prop32_on_sigma` (YiMatchedRaysGlobal3D) asks the ray bound `d₂(p, y₀) < τ p` and the
Prop 3.1 dichotomy along the matched ray at **every** `p ∈ Σ`. Before Prop 3.2 is known these
cannot be proved at a point `p` that is not yet a critical zero of `R(x, y₀, ·)`: the matched ray
from such a `p` need not reach `y₀`. Yi uses them only at critical points (proof of Prop 3.2, the
closedness step), and so does the Lean clopen argument (`yi_prop32_focus_eq_on_chart` uses `hτ` and
`hdich` only at its closedness point, a chart critical zero).

This file restates the chain with `hτ` and the dichotomy required only at Lagrange critical zeros:
* `YiSigmaDataCrit`, `yi_chart_local_crit`, `yi_chart_criticalZero_iff`;
* `yi_prop32_focus_eq_on_chart_crit`, `yiChartFocus_iff_lagrange_crit`, `yi_prop32_chart_all_crit`,
  `yi_prop32_on_sigma_crit`.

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

section Crit

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- `YiSigmaData` with the ray bound `hτ` asked only at Lagrange critical zeros of `R(x, y₀, ·)`. -/
structure YiSigmaDataCrit (U Sig : Set (Ed d)) (h : Ed d → ℝ) (N ξ : Ed d → Ed d) (τ : Ed d → ℝ)
    (x y0 : Ed d) : Prop where
  hN : ∀ p ∈ Sig, ∀ u, ⟪N p, u⟫ = fderiv ℝ h p u
  hξ1 : ∀ p ∈ Sig, metricHam G2 (p, ξ p) = 1 / 2
  hmatch : ∀ p ∈ Sig, ∀ u, fderiv ℝ h p u = 0 → ⟪metricInitCovector hG1 hR U p x - ξ p, u⟫ = 0
  hin : ∀ p ∈ Sig, 0 < ⟪N p, G2 p (ξ p)⟫
  hin2 : ∀ p ∈ Sig, 0 < ⟪N p, G2 p (metricInitCovector hG2 hR U p y0)⟫
  hdom : ∀ p ∈ Sig, ∀ s ∈ Ioo 0 (τ p), s • ξ p ∈ metricPolarDomain hG2 hR p U
  hτ : ∀ p ∈ Sig, IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h p →
    metricPolarCalib hG2 hR U p y0 < τ p

/-- In an immersed chart of `Σ = {h = 0}` (`d = 3`): `range Dφ(w) = ker Dh(φ w)` and `h ∘ φ = 0`
near `w`. -/
theorem yi_chart_range (hd : d = 3) {Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {φ : Ed 2 → Ed d} {V : Set (Ed 2)}
    (hφ : IsImmersedChartOn Sig φ V) {w : Ed 2} (hw : w ∈ V) :
    LinearMap.range (fderiv ℝ φ w : Ed 2 →ₗ[ℝ] Ed d) =
        LinearMap.ker (fderiv ℝ h (φ w) : Ed d →ₗ[ℝ] ℝ) ∧
      ∀ᶠ w' in 𝓝 w, h (φ w') = 0 := by
  obtain ⟨hφc, hVo, hφV, hinj⟩ := hφ
  have hpS : φ w ∈ Sig := hφV ⟨w, hw, rfl⟩
  have hφd : DifferentiableAt ℝ φ w := (hφc.differentiable (by norm_num)) w
  have h0 : ∀ᶠ w' in 𝓝 w, h (φ w') = 0 := by
    filter_upwards [hVo.mem_nhds hw] with w' hw' using hh0 _ (hφV ⟨w', hw', rfl⟩)
  have hdim : Module.finrank ℝ (Ed 2) + 1 = Module.finrank ℝ (Ed d) := by
    subst hd; simp
  have hhd : DifferentiableAt ℝ h (φ w) := (hh _ hpS).differentiableAt (by norm_num)
  exact ⟨range_eq_ker_of_finrank (hinj w hw) (hhL _ hpS) hdim (range_fderiv_le_ker hφd hhd h0),
    h0⟩

/-- `yi_chart_local` from the fields `hN`, `hmatch` only. -/
theorem yi_chart_local_crit (hd : d = 3) {U Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {x : Ed d} {N ξ : Ed d → Ed d}
    (hN : ∀ p ∈ Sig, ∀ u, ⟪N p, u⟫ = fderiv ℝ h p u)
    (hmatch : ∀ p ∈ Sig, ∀ u, fderiv ℝ h p u = 0 →
      ⟪metricInitCovector hG1 hR U p x - ξ p, u⟫ = 0) {φ : Ed 2 → Ed d} {V : Set (Ed 2)}
    (hφ : IsImmersedChartOn Sig φ V) {w : Ed 2} (hw : w ∈ V) :
    LinearMap.range (fderiv ℝ φ w : Ed 2 →ₗ[ℝ] Ed d) =
        LinearMap.ker (fderiv ℝ h (φ w) : Ed d →ₗ[ℝ] ℝ) ∧
      (∀ᶠ w' in 𝓝 w, h (φ w') = 0) ∧
      (∀ u, ⟪metricInitCovector hG1 hR U (φ w) x - ξ (φ w), fderiv ℝ φ w u⟫ = 0) ∧
      ∀ v, (∀ u, ⟪v, fderiv ℝ φ w u⟫ = 0) → ∃ c : ℝ, v = c • N (φ w) := by
  obtain ⟨hrange, h0⟩ := yi_chart_range hd hh hh0 hhL hφ hw
  have hpS : φ w ∈ Sig := hφ.2.2.1 ⟨w, hw, rfl⟩
  have hker : ∀ u, fderiv ℝ h (φ w) (fderiv ℝ φ w u) = 0 := fun u => by
    have : fderiv ℝ φ w u ∈ LinearMap.ker (fderiv ℝ h (φ w) : Ed d →ₗ[ℝ] ℝ) :=
      hrange ▸ ⟨u, rfl⟩
    simpa using this
  refine ⟨hrange, h0, fun u => hmatch _ hpS _ (hker u), ?_⟩
  intro v hv
  have hL : innerSL ℝ (N (φ w)) ≠ 0 := by
    intro h'
    apply hhL _ hpS
    ext u
    have := congrArg (fun T : Ed d →L[ℝ] ℝ => T u) h'
    simp only [innerSL_apply_apply] at this
    rw [← hN _ hpS u, this]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_ker_le (f := innerSL ℝ v) hL fun u hu => by
    have hu' : fderiv ℝ h (φ w) u = 0 := by
      rw [← hN _ hpS u]; simpa using hu
    have hmem : u ∈ LinearMap.range (fderiv ℝ φ w : Ed 2 →ₗ[ℝ] Ed d) := by
      rw [hrange]; exact hu'
    obtain ⟨u', rfl⟩ := hmem
    simpa using hv u'
  refine ⟨c, ext_inner_right ℝ fun u => ?_⟩
  have := congrArg (fun T : Ed d →L[ℝ] ℝ => T u) hc
  simpa [real_inner_smul_left] using this

/-- In an immersed chart, a chart critical zero of `R(x, y₀, φ ·)` is a Lagrange critical zero. -/
theorem yi_chart_criticalZero_iff {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {x y0 : Ed d} (hSU : Sig ⊆ U) (hx : x ∈ U)
    (hy0 : y0 ∈ U) (hxS : x ∉ Sig) (hyS : y0 ∉ Sig) {φ : Ed 2 → Ed d} {V : Set (Ed 2)}
    (hφ : IsImmersedChartOn Sig φ V) {w : Ed 2} (hw : w ∈ V) :
    IsCriticalZero (fun w' => yiR hG1 hG2 hR U x y0 (φ w')) w ↔
      IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h (φ w) := by
  obtain ⟨hrange, h0⟩ := yi_chart_range hd hh hh0 hhL hφ hw
  have hpS : φ w ∈ Sig := hφ.2.2.1 ⟨w, hw, rfl⟩
  have hpU : φ w ∈ U := hSU hpS
  have hxp : x ≠ φ w := fun e => hxS (e ▸ hpS)
  have hyp : y0 ≠ φ w := fun e => hyS (e ▸ hpS)
  have hfc : ContDiffAt ℝ 2 (yiR hG1 hG2 hR U x y0) (φ w) := by
    have hA := contDiffAt_polarCalib_base hG2 hR hU2 hpU hy0 hyp
    have hB := contDiffAt_polarCalib_base hG1 hR hU1 hpU hx hxp
    exact (hA.sub hB).of_le (by norm_num)
  exact isCriticalZero_comp_iff hfc (hh _ hpS) (hφ.1.contDiffAt.of_le (by norm_num)) h0
    (hhL _ hpS) hrange

/-- `yi_prop32_focus_eq_on_chart` with the ray bound `hτ` and the dichotomy `hdich` asked only at
chart critical zeros (the only places the clopen argument uses them). -/
theorem yi_prop32_focus_eq_on_chart_crit {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {V : Set (Ed 2)}
    (hV : IsPreconnected V) (hVU : ∀ w ∈ V, φ w ∈ U) {x y0 : Ed d} (hx : x ∈ U) (hy0 : y0 ∈ U)
    (hxV : ∀ w ∈ V, x ≠ φ w) (hyV : ∀ w ∈ V, y0 ≠ φ w) {ξ n : Ed 2 → Ed d} {τ : Ed 2 → ℝ}
    (hξ1 : ∀ w ∈ V, metricHam G2 (φ w, ξ w) = 1 / 2)
    (hmatch : ∀ w ∈ V, ∀ u, ⟪metricInitCovector hG1 hR U (φ w) x - ξ w, fderiv ℝ φ w u⟫ = 0)
    (hnorm : ∀ w ∈ V, ∀ v, (∀ u, ⟪v, fderiv ℝ φ w u⟫ = 0) → ∃ c : ℝ, v = c • n w)
    (hin : ∀ w ∈ V, 0 < ⟪n w, G2 (φ w) (ξ w)⟫)
    (hin2 : ∀ w ∈ V, 0 < ⟪n w, G2 (φ w) (metricInitCovector hG2 hR U (φ w) y0)⟫)
    (hdom : ∀ w ∈ V, ∀ s ∈ Ioo 0 (τ w), s • ξ w ∈ metricPolarDomain hG2 hR (φ w) U)
    (hτ : ∀ w ∈ V, IsCriticalZero (fun w' => yiR hG1 hG2 hR U x y0 (φ w')) w →
      metricPolarCalib hG2 hR U (φ w) y0 < τ w)
    (hdich : ∀ w ∈ V, IsCriticalZero (fun w' => yiR hG1 hG2 hR U x y0 (φ w')) w →
      (∀ s ∈ Ioo 0 (τ w), PosDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ w) x s)) ∨
      ∃ s1 ∈ Ioo 0 (τ w),
        (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ w) x s1 v = 0) ∧
        (∀ s ∈ Ioo 0 s1, PosDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ w) x s)) ∧
        ∀ s ∈ Ioo s1 (τ w), NegDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ w) x s))
    (hseed : ∃ w ∈ V, ∃ s1 ∈ Ioo 0 (τ w),
      (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ w) x s1 v = 0) ∧
        (metricFlow hG2 hR s1 (φ w, ξ w)).1 = y0)
    (hopen : ∀ w ∈ V, (∃ s1 ∈ Ioo 0 (τ w),
      (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ w) x s1 v = 0) ∧
        (metricFlow hG2 hR s1 (φ w, ξ w)).1 = y0) →
      ∃ W ∈ 𝓝 w, ∀ w' ∈ W ∩ V, ∃ s1 ∈ Ioo 0 (τ w'),
        (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U (shiftChart φ w') (φ w') (ξ w') x s1 v = 0) ∧
          (metricFlow hG2 hR s1 (φ w', ξ w')).1 = y0) :
    ∀ w ∈ V, ∃ s1 ∈ Ioo 0 (τ w),
      (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ w) x s1 v = 0) ∧
        (metricFlow hG2 hR s1 (φ w, ξ w)).1 = y0 := by
  set P : Ed 2 → Prop := fun w => ∃ s1 ∈ Ioo 0 (τ w),
    (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ w) x s1 v = 0) ∧
      (metricFlow hG2 hR s1 (φ w, ξ w)).1 = y0 with hP_def
  set C : Set (Ed 2) := {w | w ∈ V ∧ P w} with hC_def
  set g : Ed 2 → ℝ := fun w' => yiR hG1 hG2 hR U x y0 (φ w') with hg_def
  have hCcz : C ⊆ {w | IsCriticalZero g w} := by
    rintro w ⟨hwV, s1, hs1, hfoc, hy⟩
    have h := yi_prop32_criticalZero_of_focus hG1 hG2 hR hU1 hU2 hφ (hVU w hwV) hx (hxV w hwV)
      (hξ1 w hwV) (hmatch w hwV) hs1.1 (hdom w hwV s1 hs1) hfoc
    rw [hy] at h
    exact h
  have hsub := isPreconnected_subset_of_relClopen hV (C := C) (fun w hw => hw.1)
    (by obtain ⟨w, hw, h⟩ := hseed; exact ⟨w, hw, h⟩)
    (fun w hw => by
      obtain ⟨W, hW, hWC⟩ := hopen w hw.1 hw.2
      exact ⟨W, hW, fun w' hw' => ⟨hw'.2, hWC w' hw'⟩⟩)
    (fun w hwV hcl => by
      have hgc : ContDiffAt ℝ 2 g w :=
        ((contDiffAt_polarCalib_comp hG2 hR hU2 hφ (hVU w hwV) hy0 (hyV w hwV)).sub
          (contDiffAt_polarCalib_comp hG1 hR hU1 hφ (hVU w hwV) hx (hxV w hwV))).of_le
          (by norm_num)
      have hcz := isCriticalZero_of_mem_closure hgc (closure_mono hCcz hcl)
      obtain ⟨hℓpos, hreach, hzero⟩ := yi_reach_of_criticalZero hG1 hG2 hR hU1 hU2 hφ
        (hVU w hwV) hx hy0 (hxV w hwV) (hyV w hwV) hcz (hξ1 w hwV) (hmatch w hwV)
        (hnorm w hwV) (hin w hwV) (hin2 w hwV)
      refine ⟨hwV, ?_⟩
      rcases hdich w hwV hcz with hpd | ⟨s1, hs1, hfoc, hdi⟩
      · obtain ⟨v, hv⟩ := exists_ne (0 : Ed 2)
        have := hpd _ ⟨hℓpos, hτ w hwV hcz⟩ v hv
        rw [hzero v] at this
        exact absurd this (lt_irrefl _)
      · have hℓs := focus_time_unique hdi ⟨hℓpos, hτ w hwV hcz⟩ fun v _ => hzero v
        exact ⟨s1, hs1, hfoc, hℓs ▸ hreach⟩)
  intro w hw
  exact (hsub hw).2

/-- **Chart transfer.** In an immersed chart of `Σ = {h = 0}`, the chart focus property at `w`
is equivalent to the chart-free Lagrange critical zero of `R(x, y₀, ·)` at `φ w`. -/
theorem yiChartFocus_iff_lagrange_crit {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {x y0 : Ed d} (hSU : Sig ⊆ U) (hx : x ∈ U)
    (hy0 : y0 ∈ U) (hxS : x ∉ Sig) (hyS : y0 ∉ Sig) {N ξ : Ed d → Ed d} {τ : Ed d → ℝ}
    (hD : YiSigmaDataCrit hG1 hG2 hR U Sig h N ξ τ x y0) {φ : Ed 2 → Ed d} {V : Set (Ed 2)}
    (hφ : IsImmersedChartOn Sig φ V)
    (hdich : ∀ w ∈ V, IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h (φ w) →
      YiChartDichotomy hG1 hG2 hR U φ ξ τ x w) {w : Ed 2} (hw : w ∈ V) :
    YiChartFocus hG1 hG2 hR U φ ξ τ x y0 w ↔
      IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h (φ w) := by
  obtain ⟨hrange, h0, hmatch', hnorm⟩ :=
    yi_chart_local_crit hG1 hR hd hh hh0 hhL hD.hN hD.hmatch hφ hw
  obtain ⟨hφc, -, hφV, -⟩ := hφ
  have hpS : φ w ∈ Sig := hφV ⟨w, hw, rfl⟩
  have hpU : φ w ∈ U := hSU hpS
  have hxp : x ≠ φ w := fun e => hxS (e ▸ hpS)
  have hyp : y0 ≠ φ w := fun e => hyS (e ▸ hpS)
  -- the Lagrange form of a critical zero
  have hfc : ContDiffAt ℝ 2 (yiR hG1 hG2 hR U x y0) (φ w) := by
    have hA := contDiffAt_polarCalib_base hG2 hR hU2 hpU hy0 hyp
    have hB := contDiffAt_polarCalib_base hG1 hR hU1 hpU hx hxp
    exact (hA.sub hB).of_le (by norm_num)
  have hiff := isCriticalZero_comp_iff hfc (hh _ hpS) (hφc.contDiffAt.of_le (by norm_num)) h0
    (hhL _ hpS) hrange
  rw [← hiff]
  change YiChartFocus hG1 hG2 hR U φ ξ τ x y0 w ↔
    IsCriticalZero (fun w' => yiR hG1 hG2 hR U x y0 (φ w')) w
  constructor
  · rintro ⟨s1, hs1, hfoc, hy⟩
    have h := yi_prop32_criticalZero_of_focus hG1 hG2 hR hU1 hU2 hφc hpU hx hxp
      (hD.hξ1 _ hpS) hmatch' hs1.1 (hD.hdom _ hpS s1 hs1) hfoc
    rw [hy] at h
    exact h
  · intro hcz
    have hlag := hiff.1 hcz
    obtain ⟨hℓpos, hreach, hzero⟩ := yi_reach_of_criticalZero hG1 hG2 hR hU1 hU2 hφc hpU hx
      hy0 hxp hyp hcz (hD.hξ1 _ hpS) hmatch' hnorm (hD.hin _ hpS) (hD.hin2 _ hpS)
    rcases hdich w hw hlag with hpd | ⟨s1, hs1, hfoc, hdi⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : Ed 2)
      have := hpd _ ⟨hℓpos, hD.hτ _ hpS hlag⟩ v hv
      rw [hzero v] at this
      exact absurd this (lt_irrefl _)
    · have hℓs := focus_time_unique hdi ⟨hℓpos, hD.hτ _ hpS hlag⟩ fun v _ => hzero v
      exact ⟨s1, hs1, hfoc, hℓs ▸ hreach⟩

/-- **Prop 3.2 on one connected immersed chart, seeded chart-free.** If one point of the chart
is a Lagrange critical zero of `R(x, y₀, ·)`, every point of the chart has the focus property. -/
theorem yi_prop32_chart_all_crit {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {x y0 : Ed d} (hSU : Sig ⊆ U) (hx : x ∈ U)
    (hy0 : y0 ∈ U) (hxS : x ∉ Sig) (hyS : y0 ∉ Sig) {N ξ : Ed d → Ed d} {τ : Ed d → ℝ}
    (hD : YiSigmaDataCrit hG1 hG2 hR U Sig h N ξ τ x y0) {φ : Ed 2 → Ed d} {V : Set (Ed 2)}
    (hφ : IsImmersedChartOn Sig φ V) (hVc : IsPreconnected V)
    (hdich : ∀ w ∈ V, IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h (φ w) →
      YiChartDichotomy hG1 hG2 hR U φ ξ τ x w)
    (hopen : ∀ w ∈ V, YiChartFocus hG1 hG2 hR U φ ξ τ x y0 w →
      ∃ W ∈ 𝓝 w, ∀ w' ∈ W ∩ V, YiChartFocus hG1 hG2 hR U φ ξ τ x y0 w')
    (hseed : ∃ w ∈ V, IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h (φ w)) :
    ∀ w ∈ V, YiChartFocus hG1 hG2 hR U φ ξ τ x y0 w := by
  have htr := fun {w} (hw : w ∈ V) => yiChartFocus_iff_lagrange_crit hG1 hG2 hR hU1 hU2 hd hh hh0
    hhL hSU hx hy0 hxS hyS hD hφ hdich hw
  have hloc := fun {w} (hw : w ∈ V) =>
    yi_chart_local_crit hG1 hR hd hh hh0 hhL hD.hN hD.hmatch hφ hw
  have hcr := fun {w} (hw : w ∈ V) => yi_chart_criticalZero_iff hG1 hG2 hR hU1 hU2 hd hh hh0 hhL
    hSU hx hy0 hxS hyS hφ hw
  obtain ⟨hφc, -, hφV, -⟩ := hφ
  have hpS : ∀ w ∈ V, φ w ∈ Sig := fun w hw => hφV ⟨w, hw, rfl⟩
  exact yi_prop32_focus_eq_on_chart_crit hG1 hG2 hR hU1 hU2 hφc hVc
    (fun w hw => hSU (hpS w hw)) hx hy0 (fun w hw e => hxS (e ▸ hpS w hw))
    (fun w hw e => hyS (e ▸ hpS w hw)) (ξ := fun w => ξ (φ w)) (n := fun w => N (φ w))
    (τ := fun w => τ (φ w)) (fun w hw => hD.hξ1 _ (hpS w hw)) (fun w hw => (hloc hw).2.2.1)
    (fun w hw => (hloc hw).2.2.2)
    (fun w hw => hD.hin _ (hpS w hw)) (fun w hw => hD.hin2 _ (hpS w hw))
    (fun w hw => hD.hdom _ (hpS w hw)) (fun w hw hc => hD.hτ _ (hpS w hw) ((hcr hw).1 hc))
    (fun w hw hc => hdich w hw ((hcr hw).1 hc))
    (by obtain ⟨w, hw, hl⟩ := hseed; exact ⟨w, hw, (htr hw).2 hl⟩) hopen

/-- **Yi's Proposition 3.2 over all of `Σ`.** Let `Σ = {h = 0}` be connected and covered by
immersed charts, and let the Prop 3.1 dichotomy and the relative openness of the focus set hold in
every immersed chart. If one boundary point `p₀` is a Lagrange critical zero of `R(x, y₀, ·)`
(e.g. `y₀` is the focus point from `p₀`), then every `p ∈ Σ` is one, and the matched ray from `p`
reaches `y₀` at a time `s₁ ∈ (0, τ p)`. -/
theorem yi_prop32_on_sigma_crit {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {Sig : Set (Ed d)} (hS : IsPreconnected Sig)
    (hcov : IsImmersedChartCovered Sig) {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {x y0 : Ed d} (hSU : Sig ⊆ U) (hx : x ∈ U)
    (hy0 : y0 ∈ U) (hxS : x ∉ Sig) (hyS : y0 ∉ Sig) {N ξ : Ed d → Ed d} {τ : Ed d → ℝ}
    (hD : YiSigmaDataCrit hG1 hG2 hR U Sig h N ξ τ x y0)
    (hdich : ∀ φ V, IsImmersedChartOn Sig φ V → ∀ w ∈ V,
      IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h (φ w) →
        YiChartDichotomy hG1 hG2 hR U φ ξ τ x w)
    (hopen : ∀ φ V, IsImmersedChartOn Sig φ V → IsPreconnected V → ∀ w ∈ V,
      YiChartFocus hG1 hG2 hR U φ ξ τ x y0 w →
        ∃ W ∈ 𝓝 w, ∀ w' ∈ W ∩ V, YiChartFocus hG1 hG2 hR U φ ξ τ x y0 w')
    {p0 : Ed d} (hp0 : p0 ∈ Sig)
    (hseed : IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h p0) :
    ∀ p ∈ Sig, IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h p ∧
      ∃ s1 ∈ Ioo 0 (τ p), (metricFlow hG2 hR s1 (p, ξ p)).1 = y0 := by
  set C : Set (Ed d) := {p | p ∈ Sig ∧ IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h p}
  have hall := fun {φ} {V} (hφ : IsImmersedChartOn Sig φ V) (hVc : IsPreconnected V) =>
    yi_prop32_chart_all_crit hG1 hG2 hR hU1 hU2 hd hh hh0 hhL hSU hx hy0 hxS hyS hD hφ hVc
      (hdich φ V hφ) (hopen φ V hφ hVc)
  have htr := fun {φ} {V} (hφ : IsImmersedChartOn Sig φ V) {w} (hw : w ∈ V) =>
    yiChartFocus_iff_lagrange_crit hG1 hG2 hR hU1 hU2 hd hh hh0 hhL hSU hx hy0 hxS hyS hD hφ
      (hdich φ V hφ) hw
  have hsub : Sig ⊆ C := by
    refine isPreconnected_subset_of_relClopen hS (fun p hp => hp.1) ⟨p0, hp0, hseed⟩ ?_ ?_
    · rintro p ⟨hpS, hpl⟩
      obtain ⟨φ, V, hφ, hVc, w0, hw0, hφw0, W, hW, hWV⟩ := hcov p hpS
      have h1 := hall hφ hVc ⟨w0, hw0, hφw0 ▸ hpl⟩
      refine ⟨W, hW, fun q hq => ⟨hq.2, ?_⟩⟩
      obtain ⟨w, hw, rfl⟩ := hWV hq
      exact (htr hφ hw).1 (h1 w hw)
    · intro p hpS hcl
      obtain ⟨φ, V, hφ, hVc, w0, hw0, hφw0, W, hW, hWV⟩ := hcov p hpS
      obtain ⟨q, hqW, hqS, hql⟩ := mem_closure_iff_nhds.1 hcl W hW
      obtain ⟨w, hw, rfl⟩ := hWV ⟨hqW, hqS⟩
      have h1 := hall hφ hVc ⟨w, hw, hql⟩
      refine ⟨hpS, ?_⟩
      rw [← hφw0]
      exact (htr hφ hw0).1 (h1 w0 hw0)
  intro p hp
  refine ⟨(hsub hp).2, ?_⟩
  obtain ⟨φ, V, hφ, hVc, w0, hw0, hφw0, -⟩ := hcov p hp
  obtain ⟨s1, hs1, -, hy⟩ := hall hφ hVc ⟨w0, hw0, hφw0 ▸ (hsub hp).2⟩ w0 hw0
  rw [hφw0] at hs1 hy
  exact ⟨s1, hs1, hy⟩

end Crit

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
