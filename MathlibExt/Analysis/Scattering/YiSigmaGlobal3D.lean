/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFinalStep3D

/-!
# From one chart to all of `Σ` (BR3, wiring rung W2)

The boundary `Σ ⊆ Ed d` is given as a set covered by `C³` charts: around every `p ∈ Σ` some chart
`φ` maps an open preconnected `V ∋ w₀`, `φ w₀ = p`, into `Σ`, onto a relative neighbourhood of
`p` in `Σ` (`IsChartCovered`). No transition maps are needed: Yi's conclusions are statements about
functions on `Σ` (the focus point `Y(p)`, the distance difference `R(x, y, p)`), and a function
that is constant near every point of a preconnected `Σ` is constant.

* `eq_of_locallyConst_on_preconnected`: the abstract globalization.
* `yi_prop32_focus_global`: Prop 3.2 over all of `Σ` from the chart statement (focus points
  locally constant on `Σ`).
* `yi_eq9_global`: Yi's (9) over all of `Σ`: if `p` is a critical point of `R(x, y, ·)` along
  every chart, `d₂(y, p) = d₁(x, p) + c` for all `p ∈ Σ`.

This is a machine check of a step of Yi's proof under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

/-- **Globalization.** A function that is constant near every point of a preconnected set (in the
relative topology) is constant on it. -/
theorem eq_of_locallyConst_on_preconnected {X Y : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → Y}
    (hloc : ∀ p ∈ S, ∃ W ∈ 𝓝 p, ∀ q ∈ W ∩ S, f q = f p) {p0 : X} (hp0 : p0 ∈ S) :
    ∀ q ∈ S, f q = f p0 := by
  have hsub := isPreconnected_subset_of_relClopen (C := {q | q ∈ S ∧ f q = f p0}) hS
    (fun q hq => hq.1) ⟨p0, hp0, rfl⟩
    (fun q hq => by
      obtain ⟨W, hW, hWf⟩ := hloc q hq.1
      exact ⟨W, hW, fun r hr => ⟨hr.2, (hWf r hr).trans hq.2⟩⟩)
    (fun q hq hcl => by
      obtain ⟨W, hW, hWf⟩ := hloc q hq
      obtain ⟨r, hrW, hrS, hrf⟩ := mem_closure_iff_nhds.1 hcl W hW
      exact ⟨hq, (hWf r ⟨hrW, hrS⟩).symm.trans hrf⟩)
  exact fun q hq => (hsub hq).2

/-- **Yi's Prop 3.2 over all of `Σ`.** If the focus point `Y p` is constant on a relative
neighbourhood in `Σ` of every `p ∈ Σ` (the chart statement `yi_prop32_focus_eq_on_chart` in a
chart around `p`), and `Σ` is connected, every `p ∈ Σ` has the focus point `Y p₀`. -/
theorem yi_prop32_focus_global {Sig : Set (Ed d)} (hS : IsPreconnected Sig) {Y : Ed d → Ed d}
    (hloc : ∀ p ∈ Sig, ∃ W ∈ 𝓝 p, ∀ q ∈ W ∩ Sig, Y q = Y p) {p0 : Ed d} (hp0 : p0 ∈ Sig) :
    ∀ p ∈ Sig, Y p = Y p0 :=
  eq_of_locallyConst_on_preconnected hS hloc hp0

/-- `Σ` is covered by `C³` charts: around every `p ∈ Σ`, a chart `φ` on an open preconnected `V`
with `φ w₀ = p`, `φ '' V ⊆ Σ`, and `φ '' V` a relative neighbourhood of `p` in `Σ`. -/
def IsChartCovered (Sig : Set (Ed d)) : Prop :=
  ∀ p ∈ Sig, ∃ φ : Ed 2 → Ed d, ContDiff ℝ 3 φ ∧ ∃ V : Set (Ed 2), IsOpen V ∧ IsPreconnected V ∧
    ∃ w0 ∈ V, φ w0 = p ∧ φ '' V ⊆ Sig ∧ ∃ W ∈ 𝓝 p, W ∩ Sig ⊆ φ '' V

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)

/-- **Yi's (9) over all of `Σ`.** Let `Σ` be connected and chart-covered. If in every chart `φ`
(open preconnected `V`, `φ '' V ⊆ Σ`) the function `R(x, y, φ ·)` is differentiable with zero
derivative on `V` (Yi: `p` is a critical point of `R(x, F x, ·)` for every `p ∈ Σ`, Prop 3.4), then
there is one `c` with `d₂(y, p) = d₁(x, p) + c` for every `p ∈ Σ`. -/
theorem yi_eq9_global {R : ℝ} (hR : 0 < R) {U : Set (Ed d)} {x y : Ed d} {Sig : Set (Ed d)}
    (hS : IsPreconnected Sig) (hcov : IsChartCovered Sig) {p0 : Ed d} (hp0 : p0 ∈ Sig)
    (hcrit : ∀ φ : Ed 2 → Ed d, ContDiff ℝ 3 φ → ∀ V : Set (Ed 2), IsOpen V → φ '' V ⊆ Sig →
      DifferentiableOn ℝ (fun w => yiR hG1 hG2 hR U x y (φ w)) V ∧
      ∀ w ∈ V, fderiv ℝ (fun w' => yiR hG1 hG2 hR U x y (φ w')) w = 0) :
    ∃ c : ℝ, ∀ p ∈ Sig,
      metricPolarCalib hG2 hR U p y = metricPolarCalib hG1 hR U p x + c := by
  set f := fun p => yiR hG1 hG2 hR U x y p
  have hloc : ∀ p ∈ Sig, ∃ W ∈ 𝓝 p, ∀ q ∈ W ∩ Sig, f q = f p := by
    intro p hp
    obtain ⟨φ, hφ, V, hVo, hVc, w0, hw0, hφw0, hφV, W, hW, hWV⟩ := hcov p hp
    obtain ⟨hd, hz⟩ := hcrit φ hφ V hVo hφV
    obtain ⟨c, hc⟩ := hVo.exists_is_const_of_fderiv_eq_zero hVc hd hz
    refine ⟨W, hW, fun q hq => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hWV hq
    have h1 : f (φ w) = c := hc w hw
    have h2 : f (φ w0) = c := hc w0 hw0
    rw [hφw0] at h2
    exact h1.trans h2.symm
  have hconst := eq_of_locallyConst_on_preconnected hS hloc hp0
  refine ⟨f p0, fun p hp => ?_⟩
  have h : yiR hG1 hG2 hR U x y p = f p0 := hconst p hp
  rw [yiR] at h
  linarith

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
