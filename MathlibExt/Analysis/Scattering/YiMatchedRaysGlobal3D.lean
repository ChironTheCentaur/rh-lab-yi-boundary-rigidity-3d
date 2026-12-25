/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusPoint3D
public import MathlibExt.Analysis.Scattering.YiFocusClopen3D
public import MathlibExt.Analysis.Calculus.DefiningFunctionChart

/-!
# Yi's Proposition 3.2 over all of `Σ` (BR3, wiring rung W3b, step 3)

PARTIAL. Yi, arXiv 2612.02842, Prop 3.2: for a fixed interior `x` with focus point `y₀` from one
boundary point, the matched ray from EVERY boundary point `p` reaches `y₀` at its focus time.
`yi_prop32_focus_eq_on_chart` (YiFocusClopen3D) proves this on one connected chart domain. This
file passes from chart to chart and to all of `Σ`, and feeds the result into `YiOnMatchedRays`
for Yi's map `F = yiF` (YiFocusPoint3D).

`Σ` is given with a **defining function** `h` (`h = 0` on `Σ`, `Dh ≠ 0` on `Σ`; e.g.
`M = {h ≥ 0}`) and is covered by **immersed** `C³` charts (`IsImmersedChartCovered`). The defining
function does the two jobs that would otherwise need chart transition maps:

* the tangent cone of `Σ` lies in `ker Dh = range Dφ` (`tangentConeAt_subset_range_fderiv`,
  DefiningFunctionChart), so matching on a chart's range is matching on the tangent cone;
* a critical zero of `R(x, y₀, φ ·)` in a chart is the chart-free **Lagrange critical zero** of
  `R(x, y₀, ·)` on `{h = 0}` (`isCriticalZero_comp_iff`), so the focus property passes between
  overlapping charts (`yiChartFocus_iff_lagrange`).

* `yi_prop32_chart_all`: one Lagrange critical zero in a connected chart gives the focus property
  at every point of the chart.
* `yi_prop32_on_sigma`: Prop 3.2 over all of a connected `Σ` (the Lagrange critical zeros of
  `R(x, y₀, ·)` are relatively open and closed in `Σ`).
* `yi_onMatchedRays_of_sigma`, `yi_onMatchedRays_yiF`: the output is `YiOnMatchedRays` for Yi's `F`.

Named inputs (outputs of other rungs, not wired here): the Prop 3.1 dichotomy in every immersed
chart (`hdich`), relative openness of the focus set in every immersed chart (`hopen`, steps
(b)-(d) of Prop 3.2), the matched covector's unit length and inwardness, `θ₂_p(y₀)` inward, the
polar domain bound `τ`, and (for `yiF`) existence of the focus from `p₀` (W3b step (2)).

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

/-- An **immersed `C³` chart** of `Σ` on `V`: `C³`, `V` open, `φ '' V ⊆ Σ`, `Dφ` injective on
`V`. -/
def IsImmersedChartOn (Sig : Set (Ed d)) (φ : Ed 2 → Ed d) (V : Set (Ed 2)) : Prop :=
  ContDiff ℝ 3 φ ∧ IsOpen V ∧ φ '' V ⊆ Sig ∧ ∀ w ∈ V, Injective (fderiv ℝ φ w)

/-- `Σ` is covered by immersed `C³` charts on preconnected domains, each onto a relative
neighbourhood of its base point. -/
def IsImmersedChartCovered (Sig : Set (Ed d)) : Prop :=
  ∀ p ∈ Sig, ∃ φ : Ed 2 → Ed d, ∃ V : Set (Ed 2), IsImmersedChartOn Sig φ V ∧ IsPreconnected V ∧
    ∃ w0 ∈ V, φ w0 = p ∧ ∃ W ∈ 𝓝 p, W ∩ Sig ⊆ φ '' V

/-- An immersed chart cover is a chart cover in the sense of `IsChartCovered`. -/
theorem IsImmersedChartCovered.isChartCovered {Sig : Set (Ed d)} (h : IsImmersedChartCovered Sig) :
    IsChartCovered Sig := by
  intro p hp
  obtain ⟨φ, V, ⟨hφ, hVo, hφV, -⟩, hVc, w0, hw0, hφw0, W, hW, hWV⟩ := h p hp
  exact ⟨φ, hφ, V, hVo, hVc, w0, hw0, hφw0, hφV, W, hW, hWV⟩

section Sigma

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- **The chart focus property** at `w`: the matched ray from `φ w` (covector `ξ (φ w)`) has a
focus time `s₁ ∈ (0, τ(φ w))` in the chart `φ` (Yi's `Q` vanishes) and reaches `y₀` there. -/
def YiChartFocus (U : Set (Ed d)) (φ : Ed 2 → Ed d) (ξ : Ed d → Ed d) (τ : Ed d → ℝ)
    (x y0 : Ed d) (w : Ed 2) : Prop :=
  ∃ s1 ∈ Ioo 0 (τ (φ w)),
    (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ (φ w)) x s1 v = 0) ∧
      (metricFlow hG2 hR s1 (φ w, ξ (φ w))).1 = y0

/-- **Yi's Prop 3.1 dichotomy** along the matched ray from `φ w`, in the chart `φ`. -/
def YiChartDichotomy (U : Set (Ed d)) (φ : Ed 2 → Ed d) (ξ : Ed d → Ed d) (τ : Ed d → ℝ)
    (x : Ed d) (w : Ed 2) : Prop :=
  (∀ s ∈ Ioo 0 (τ (φ w)), PosDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ (φ w)) x s)) ∨
    ∃ s1 ∈ Ioo 0 (τ (φ w)),
      (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ (φ w)) x s1 v = 0) ∧
      (∀ s ∈ Ioo 0 s1, PosDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ (φ w)) x s)) ∧
      ∀ s ∈ Ioo s1 (τ (φ w)), NegDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ (φ w)) x s)

/-- The per-point data of Prop 3.2 for a fixed `(x, y₀)` on `Σ = {h = 0}`: `N p` is the gradient
of `h`, `ξ p` a `G2`-unit covector matched to `θ₁_p(x)` on `ker Dh(p)`, both `ξ p` and
`θ₂_p(y₀)` inward, the ray `s • ξ p` in the polar domain for `s < τ p`, and `d₂(p, y₀) < τ p`. -/
structure YiSigmaData (U Sig : Set (Ed d)) (h : Ed d → ℝ) (N ξ : Ed d → Ed d) (τ : Ed d → ℝ)
    (x y0 : Ed d) : Prop where
  hN : ∀ p ∈ Sig, ∀ u, ⟪N p, u⟫ = fderiv ℝ h p u
  hξ1 : ∀ p ∈ Sig, metricHam G2 (p, ξ p) = 1 / 2
  hmatch : ∀ p ∈ Sig, ∀ u, fderiv ℝ h p u = 0 → ⟪metricInitCovector hG1 hR U p x - ξ p, u⟫ = 0
  hin : ∀ p ∈ Sig, 0 < ⟪N p, G2 p (ξ p)⟫
  hin2 : ∀ p ∈ Sig, 0 < ⟪N p, G2 p (metricInitCovector hG2 hR U p y0)⟫
  hdom : ∀ p ∈ Sig, ∀ s ∈ Ioo 0 (τ p), s • ξ p ∈ metricPolarDomain hG2 hR p U
  hτ : ∀ p ∈ Sig, metricPolarCalib hG2 hR U p y0 < τ p

/-- **Chart-local forms.** In an immersed chart of `Σ = {h = 0}` (`d = 3`), at `w ∈ V`:
`range Dφ(w) = ker Dh(φ w)`, the matching holds on `range Dφ(w)`, and every covector vanishing on
`range Dφ(w)` is a multiple of `N (φ w)`. -/
theorem yi_chart_local (hd : d = 3) {U Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {x y0 : Ed d} {N ξ : Ed d → Ed d} {τ : Ed d → ℝ}
    (hD : YiSigmaData hG1 hG2 hR U Sig h N ξ τ x y0) {φ : Ed 2 → Ed d} {V : Set (Ed 2)}
    (hφ : IsImmersedChartOn Sig φ V) {w : Ed 2} (hw : w ∈ V) :
    LinearMap.range (fderiv ℝ φ w : Ed 2 →ₗ[ℝ] Ed d) =
        LinearMap.ker (fderiv ℝ h (φ w) : Ed d →ₗ[ℝ] ℝ) ∧
      (∀ᶠ w' in 𝓝 w, h (φ w') = 0) ∧
      (∀ u, ⟪metricInitCovector hG1 hR U (φ w) x - ξ (φ w), fderiv ℝ φ w u⟫ = 0) ∧
      ∀ v, (∀ u, ⟪v, fderiv ℝ φ w u⟫ = 0) → ∃ c : ℝ, v = c • N (φ w) := by
  obtain ⟨hφc, hVo, hφV, hinj⟩ := hφ
  have hpS : φ w ∈ Sig := hφV ⟨w, hw, rfl⟩
  have hφd : DifferentiableAt ℝ φ w := (hφc.differentiable (by norm_num)) w
  have h0 : ∀ᶠ w' in 𝓝 w, h (φ w') = 0 := by
    filter_upwards [hVo.mem_nhds hw] with w' hw' using hh0 _ (hφV ⟨w', hw', rfl⟩)
  have hdim : Module.finrank ℝ (Ed 2) + 1 = Module.finrank ℝ (Ed d) := by
    subst hd; simp
  have hhd : DifferentiableAt ℝ h (φ w) := (hh _ hpS).differentiableAt (by norm_num)
  have hrange := range_eq_ker_of_finrank (hinj w hw) (hhL _ hpS) hdim
    (range_fderiv_le_ker hφd hhd h0)
  have hker : ∀ u, fderiv ℝ h (φ w) (fderiv ℝ φ w u) = 0 := fun u => by
    have : fderiv ℝ φ w u ∈ LinearMap.ker (fderiv ℝ h (φ w) : Ed d →ₗ[ℝ] ℝ) :=
      hrange ▸ ⟨u, rfl⟩
    simpa using this
  refine ⟨hrange, h0, fun u => hD.hmatch _ hpS _ (hker u), ?_⟩
  intro v hv
  have hL : innerSL ℝ (N (φ w)) ≠ 0 := by
    intro h'
    apply hhL _ hpS
    ext u
    have := congrArg (fun T : Ed d →L[ℝ] ℝ => T u) h'
    simp only [innerSL_apply_apply] at this
    rw [← hD.hN _ hpS u, this]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_ker_le (f := innerSL ℝ v) hL fun u hu => by
    have hu' : fderiv ℝ h (φ w) u = 0 := by
      rw [← hD.hN _ hpS u]; simpa using hu
    have hmem : u ∈ LinearMap.range (fderiv ℝ φ w : Ed 2 →ₗ[ℝ] Ed d) := by
      rw [hrange]; exact hu'
    obtain ⟨u', rfl⟩ := hmem
    simpa using hv u'
  refine ⟨c, ext_inner_right ℝ fun u => ?_⟩
  have := congrArg (fun T : Ed d →L[ℝ] ℝ => T u) hc
  simpa [real_inner_smul_left] using this

/-- **Chart transfer.** In an immersed chart of `Σ = {h = 0}`, the chart focus property at `w`
is equivalent to the chart-free Lagrange critical zero of `R(x, y₀, ·)` at `φ w`. -/
theorem yiChartFocus_iff_lagrange {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {x y0 : Ed d} (hSU : Sig ⊆ U) (hx : x ∈ U)
    (hy0 : y0 ∈ U) (hxS : x ∉ Sig) (hyS : y0 ∉ Sig) {N ξ : Ed d → Ed d} {τ : Ed d → ℝ}
    (hD : YiSigmaData hG1 hG2 hR U Sig h N ξ τ x y0) {φ : Ed 2 → Ed d} {V : Set (Ed 2)}
    (hφ : IsImmersedChartOn Sig φ V)
    (hdich : ∀ w ∈ V, YiChartDichotomy hG1 hG2 hR U φ ξ τ x w) {w : Ed 2} (hw : w ∈ V) :
    YiChartFocus hG1 hG2 hR U φ ξ τ x y0 w ↔
      IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h (φ w) := by
  obtain ⟨hrange, h0, hmatch', hnorm⟩ := yi_chart_local hG1 hG2 hR hd hh hh0 hhL hD hφ hw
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
    obtain ⟨hℓpos, hreach, hzero⟩ := yi_reach_of_criticalZero hG1 hG2 hR hU1 hU2 hφc hpU hx
      hy0 hxp hyp hcz (hD.hξ1 _ hpS) hmatch' hnorm (hD.hin _ hpS) (hD.hin2 _ hpS)
    rcases hdich w hw with hpd | ⟨s1, hs1, hfoc, hdi⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : Ed 2)
      have := hpd _ ⟨hℓpos, hD.hτ _ hpS⟩ v hv
      rw [hzero v] at this
      exact absurd this (lt_irrefl _)
    · have hℓs := focus_time_unique hdi ⟨hℓpos, hD.hτ _ hpS⟩ fun v _ => hzero v
      exact ⟨s1, hs1, hfoc, hℓs ▸ hreach⟩

/-- **Prop 3.2 on one connected immersed chart, seeded chart-free.** If one point of the chart
is a Lagrange critical zero of `R(x, y₀, ·)`, every point of the chart has the focus property. -/
theorem yi_prop32_chart_all {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {x y0 : Ed d} (hSU : Sig ⊆ U) (hx : x ∈ U)
    (hy0 : y0 ∈ U) (hxS : x ∉ Sig) (hyS : y0 ∉ Sig) {N ξ : Ed d → Ed d} {τ : Ed d → ℝ}
    (hD : YiSigmaData hG1 hG2 hR U Sig h N ξ τ x y0) {φ : Ed 2 → Ed d} {V : Set (Ed 2)}
    (hφ : IsImmersedChartOn Sig φ V) (hVc : IsPreconnected V)
    (hdich : ∀ w ∈ V, YiChartDichotomy hG1 hG2 hR U φ ξ τ x w)
    (hopen : ∀ w ∈ V, YiChartFocus hG1 hG2 hR U φ ξ τ x y0 w →
      ∃ W ∈ 𝓝 w, ∀ w' ∈ W ∩ V, YiChartFocus hG1 hG2 hR U φ ξ τ x y0 w')
    (hseed : ∃ w ∈ V, IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h (φ w)) :
    ∀ w ∈ V, YiChartFocus hG1 hG2 hR U φ ξ τ x y0 w := by
  have htr := fun {w} (hw : w ∈ V) => yiChartFocus_iff_lagrange hG1 hG2 hR hU1 hU2 hd hh hh0
    hhL hSU hx hy0 hxS hyS hD hφ hdich hw
  have hloc := fun {w} (hw : w ∈ V) => yi_chart_local hG1 hG2 hR hd hh hh0 hhL hD hφ hw
  obtain ⟨hφc, -, hφV, -⟩ := hφ
  have hpS : ∀ w ∈ V, φ w ∈ Sig := fun w hw => hφV ⟨w, hw, rfl⟩
  exact yi_prop32_focus_eq_on_chart hG1 hG2 hR hU1 hU2 hφc hVc
    (fun w hw => hSU (hpS w hw)) hx hy0 (fun w hw e => hxS (e ▸ hpS w hw))
    (fun w hw e => hyS (e ▸ hpS w hw)) (ξ := fun w => ξ (φ w)) (n := fun w => N (φ w))
    (τ := fun w => τ (φ w)) (fun w hw => hD.hξ1 _ (hpS w hw)) (fun w hw => (hloc hw).2.2.1)
    (fun w hw => (hloc hw).2.2.2)
    (fun w hw => hD.hin _ (hpS w hw)) (fun w hw => hD.hin2 _ (hpS w hw))
    (fun w hw => hD.hdom _ (hpS w hw)) (fun w hw => hD.hτ _ (hpS w hw)) hdich
    (by obtain ⟨w, hw, hl⟩ := hseed; exact ⟨w, hw, (htr hw).2 hl⟩) hopen

/-- **Yi's Proposition 3.2 over all of `Σ`.** Let `Σ = {h = 0}` be connected and covered by
immersed charts, and let the Prop 3.1 dichotomy and the relative openness of the focus set hold in
every immersed chart. If one boundary point `p₀` is a Lagrange critical zero of `R(x, y₀, ·)`
(e.g. `y₀` is the focus point from `p₀`), then every `p ∈ Σ` is one, and the matched ray from `p`
reaches `y₀` at a time `s₁ ∈ (0, τ p)`. -/
theorem yi_prop32_on_sigma {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {Sig : Set (Ed d)} (hS : IsPreconnected Sig)
    (hcov : IsImmersedChartCovered Sig) {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {x y0 : Ed d} (hSU : Sig ⊆ U) (hx : x ∈ U)
    (hy0 : y0 ∈ U) (hxS : x ∉ Sig) (hyS : y0 ∉ Sig) {N ξ : Ed d → Ed d} {τ : Ed d → ℝ}
    (hD : YiSigmaData hG1 hG2 hR U Sig h N ξ τ x y0)
    (hdich : ∀ φ V, IsImmersedChartOn Sig φ V → ∀ w ∈ V, YiChartDichotomy hG1 hG2 hR U φ ξ τ x w)
    (hopen : ∀ φ V, IsImmersedChartOn Sig φ V → IsPreconnected V → ∀ w ∈ V,
      YiChartFocus hG1 hG2 hR U φ ξ τ x y0 w →
        ∃ W ∈ 𝓝 w, ∀ w' ∈ W ∩ V, YiChartFocus hG1 hG2 hR U φ ξ τ x y0 w')
    {p0 : Ed d} (hp0 : p0 ∈ Sig)
    (hseed : IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h p0) :
    ∀ p ∈ Sig, IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h p ∧
      ∃ s1 ∈ Ioo 0 (τ p), (metricFlow hG2 hR s1 (p, ξ p)).1 = y0 := by
  set C : Set (Ed d) := {p | p ∈ Sig ∧ IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h p}
  have hall := fun {φ} {V} (hφ : IsImmersedChartOn Sig φ V) (hVc : IsPreconnected V) =>
    yi_prop32_chart_all hG1 hG2 hR hU1 hU2 hd hh hh0 hhL hSU hx hy0 hxS hyS hD hφ hVc
      (hdich φ V hφ) (hopen φ V hφ hVc)
  have htr := fun {φ} {V} (hφ : IsImmersedChartOn Sig φ V) {w} (hw : w ∈ V) =>
    yiChartFocus_iff_lagrange hG1 hG2 hR hU1 hU2 hd hh hh0 hhL hSU hx hy0 hxS hyS hD hφ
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

/-- **Prop 3.2 over `Σ` in the form `YiOnMatchedRays` wants**, for one `x`: `ξ p` is a `G2`-unit
covector matched to `θ₁_p(x)` on the tangent cone of `Σ` at `p` (tangent cone `⊆ ker Dh`), and
`y₀ = exp₂_p(s₁ ξ p)`. -/
theorem yi_matchedRay_of_sigma {U : Set (Ed d)} {Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0) {x y0 : Ed d}
    {N ξ : Ed d → Ed d} {τ : Ed d → ℝ} (hD : YiSigmaData hG1 hG2 hR U Sig h N ξ τ x y0)
    {p : Ed d} (hp : p ∈ Sig) (h1 : ∃ s1 ∈ Ioo 0 (τ p), (metricFlow hG2 hR s1 (p, ξ p)).1 = y0) :
    ∃ ξ2 : Ed d, metricHam G2 (p, ξ2) = 1 / 2 ∧
      (∀ w ∈ tangentConeAt ℝ Sig p, ⟪metricInitCovector hG1 hR U p x - ξ2, w⟫ = 0) ∧
      ∃ s : ℝ, 0 < s ∧ s • ξ2 ∈ metricPolarDomain hG2 hR p U ∧
        y0 = metricExp hG2 hR p (s • ξ2) := by
  obtain ⟨s1, hs1, hy⟩ := h1
  refine ⟨ξ p, hD.hξ1 p hp, fun w hw => ?_, s1, hs1.1, hD.hdom p hp s1 hs1, ?_⟩
  · have hk := tangentConeAt_subset_ker hh0 hp
      ((hh p hp).differentiableAt (by norm_num)).hasFDerivAt hw
    exact hD.hmatch p hp w (by simpa using hk)
  · rw [metricExp_smul_unit hG2 hR (hD.hξ1 p hp) hs1.1, hy]

/-- **`YiOnMatchedRays` for Yi's map `F = yiF`** (W3b step (3)). `F` is built from the immersed
chart `φ₀` at `p₀ = φ₀ 0` with conormal `N p₀`; for every interior `x` a focus from `p₀` exists
(W3b step (2), `hfoc`), and the matched covector family `ξ x` agrees at `p₀` with Yi's launch
covector. Then for every interior `x`, `F x` lies on the matched ray from every `p ∈ ∂M`. -/
theorem yi_onMatchedRays_yiF {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {M : Set (Ed d)}
    (hSU : frontier M ⊆ U) (hIU : interior M ⊆ U) (hS : IsPreconnected (frontier M))
    (hcov : IsImmersedChartCovered (frontier M)) {h : Ed d → ℝ}
    (hh : ∀ p ∈ frontier M, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ frontier M, h p = 0)
    (hhL : ∀ p ∈ frontier M, fderiv ℝ h p ≠ 0) {N : Ed d → Ed d} {ξ : Ed d → Ed d → Ed d}
    {τ : Ed d → Ed d → ℝ} {φ0 : Ed 2 → Ed d} {V0 : Set (Ed 2)}
    (hφ0 : IsImmersedChartOn (frontier M) φ0 V0) (h00 : (0 : Ed 2) ∈ V0)
    (hξ0 : ∀ x ∈ interior M, ξ x (φ0 0) = yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)
    (hfoc : ∀ x ∈ interior M, ∃ s, IsYiFocusTime hG1 hG2 hR U φ0 (N (φ0 0)) x s)
    (hFU : ∀ x ∈ interior M, yiF hG1 hG2 hR U φ0 (N (φ0 0)) x ∈ U)
    (hFS : ∀ x ∈ interior M, yiF hG1 hG2 hR U φ0 (N (φ0 0)) x ∉ frontier M)
    (hD : ∀ x ∈ interior M, YiSigmaData hG1 hG2 hR U (frontier M) h N (ξ x) (τ x) x
      (yiF hG1 hG2 hR U φ0 (N (φ0 0)) x))
    (hdich : ∀ x ∈ interior M, ∀ φ V, IsImmersedChartOn (frontier M) φ V → ∀ w ∈ V,
      YiChartDichotomy hG1 hG2 hR U φ (ξ x) (τ x) x w)
    (hopen : ∀ x ∈ interior M, ∀ φ V, IsImmersedChartOn (frontier M) φ V → IsPreconnected V →
      ∀ w ∈ V, YiChartFocus hG1 hG2 hR U φ (ξ x) (τ x) x (yiF hG1 hG2 hR U φ0 (N (φ0 0)) x) w →
        ∃ W ∈ 𝓝 w, ∀ w' ∈ W ∩ V,
          YiChartFocus hG1 hG2 hR U φ (ξ x) (τ x) x (yiF hG1 hG2 hR U φ0 (N (φ0 0)) x) w') :
    YiOnMatchedRays hG1 hG2 hR U M (yiF hG1 hG2 hR U φ0 (N (φ0 0))) := by
  intro x hx p hp
  set y0 := yiF hG1 hG2 hR U φ0 (N (φ0 0)) x with hy0_def
  have hxS : x ∉ frontier M := fun h' => h'.2 hx
  have hxU := hIU hx
  -- the seed at `p₀ = φ₀ 0`: the focus from `p₀` is a Lagrange critical zero
  have hseed : IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h (φ0 0) := by
    obtain ⟨hrange, h0, hmatch', -⟩ :=
      yi_chart_local hG1 hG2 hR hd hh hh0 hhL (hD x hx) hφ0 h00
    obtain ⟨hφc, -, hφV, -⟩ := hφ0
    have hpS : φ0 0 ∈ frontier M := hφV ⟨0, h00, rfl⟩
    have hpU := hSU hpS
    have hxp : x ≠ φ0 0 := fun e => hxS (e ▸ hpS)
    have hyS : y0 ∉ frontier M := hFS x hx
    have hyp : y0 ≠ φ0 0 := fun e => hyS (by rw [e]; exact hpS)
    obtain ⟨hs, hsd, hsQ⟩ := yiFocusTime_spec hG1 hG2 hR (hfoc x hx)
    rw [← hξ0 x hx] at hsd hsQ
    have hsh : shiftChart φ0 0 = φ0 := funext fun v => by simp [shiftChart]
    have hcz := yi_prop32_criticalZero_of_focus hG1 hG2 hR hU1 hU2 hφc hpU hxU hxp
      ((hD x hx).hξ1 _ hpS) hmatch' hs hsd (by rw [hsh]; exact hsQ)
    have hyF : (metricFlow hG2 hR (yiFocusTime hG1 hG2 hR U φ0 (N (φ0 0)) x)
        (φ0 0, ξ x (φ0 0))).1 = y0 := by rw [hξ0 x hx, hy0_def, yiF_eq]
    rw [hyF] at hcz
    have hfc : ContDiffAt ℝ 2 (yiR hG1 hG2 hR U x y0) (φ0 0) :=
      ((contDiffAt_polarCalib_base hG2 hR hU2 hpU (hFU x hx) hyp).sub
        (contDiffAt_polarCalib_base hG1 hR hU1 hpU hxU hxp)).of_le (by norm_num)
    exact (isCriticalZero_comp_iff hfc (hh _ hpS) (hφc.contDiffAt.of_le (by norm_num)) h0
      (hhL _ hpS) hrange).1 hcz
  have hall := yi_prop32_on_sigma hG1 hG2 hR hU1 hU2 hd hS hcov hh hh0 hhL hSU hxU (hFU x hx)
    hxS (hFS x hx) (hD x hx) (hdich x hx) (hopen x hx) (hφ0.2.2.1 ⟨0, h00, rfl⟩) hseed
  obtain ⟨ξ2, h1, h2, s, hs, hsd, hy⟩ :=
    yi_matchedRay_of_sigma hG1 hG2 hR hh hh0 (hD x hx) hp (hall p hp).2
  exact ⟨ξ2, h1, h2, s, hs, hsd, hy⟩

end Sigma

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
