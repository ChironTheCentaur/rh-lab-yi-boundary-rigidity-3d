/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusZ3D

/-!
# Yi's Proposition 3.2, step (e): the focus set is open and closed (BR3, rung T2e-e)

PARTIAL. Setting (Yi, arXiv 2612.02842, end of the proof of Prop 3.2). Fix `x` and a focus `y₀`.
In a `C³` chart `φ` of the boundary, let `g w = R(x, y₀, φ w) = d₂(φ w, y₀) − d₁(φ w, x)`. Call `w`
a *critical zero* when `dg_w = 0` and the Hessian `d²g_w` vanishes.

* `isPreconnected_subset_of_relClopen`: a nonempty, relatively open and relatively closed part of a
  preconnected set is all of it.
* `closure_criticalZero`: the critical zeros are closed (in the chart domain off `x`, `y₀`).
* `yi_prop32_focus_of_criticalZero`: at a critical zero the matched ray from `φ w` reaches `y₀` at
  its focus time (`Y w = y₀`). Uses uniqueness of the matched covector and of the focus time.
* `yi_prop32_criticalZero_of_focus`: conversely `Y w = y₀` makes `w` a critical zero.
* `yi_prop32_focus_eq_on_chart`: on a preconnected chart domain `V`, if the set of `w` with focus
  point `y₀` is relatively open and meets `V`, every `w ∈ V` has focus point `y₀`.

Named inputs: the matched covector `ξ w` (unit, inward, same tangential part as `θ1_{φ w}(x)`),
inwardness of `θ2_{φ w}(y₀)`, the dichotomy of Prop 3.1 at each `w` with `d₂(φ w, y₀) < τ w`, an
inward normal `n w` spanning the annihilator of the chart, and relative openness of the focus set
(the output of steps (b)-(d); wiring their inputs is not done here). Still open: passing from one
connected chart domain to all of `Σ` (needs chart changes of critical zeros; `Σ` has no manifold
structure in this stack yet).

This is a machine check of a step of Yi's proof under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Calculus.FocusTime

variable {d : ℕ}

/-- A nonempty part of a preconnected set that is relatively open and relatively closed is all
of it. -/
theorem isPreconnected_subset_of_relClopen {X : Type*} [TopologicalSpace X] {S C : Set X}
    (hS : IsPreconnected S) (hCS : C ⊆ S) (hne : C.Nonempty)
    (hopen : ∀ p ∈ C, ∃ W ∈ 𝓝 p, W ∩ S ⊆ C) (hclosed : ∀ p ∈ S, p ∈ closure C → p ∈ C) :
    S ⊆ C := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  set C' : Set S := (↑) ⁻¹' C with hC'_def
  have hop : IsOpen C' := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    obtain ⟨W, hW, hWC⟩ := hopen a ha
    rw [nhds_subtype, Filter.mem_comap]
    exact ⟨W, hW, fun b hb => hWC ⟨hb, b.2⟩⟩
  have hcl : IsClosed C' := by
    rw [← closure_subset_iff_isClosed]
    intro a ha
    rw [closure_subtype] at ha
    exact hclosed a a.2 (closure_mono (by rintro _ ⟨b, hb, rfl⟩; exact hb) ha)
  obtain ⟨p, hp⟩ := hne
  have huniv := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨p, hCS hp⟩, hp⟩
  intro q hq
  have : (⟨q, hq⟩ : S) ∈ C' := huniv ▸ mem_univ _
  exact this

lemma eq_of_mem_closure_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {w : X} {c : Y} (hf : ContinuousAt f w) (hw : w ∈ closure {w' | f w' = c}) :
    f w = c := by
  by_contra h
  obtain ⟨w', hw', hne⟩ :=
    ((mem_closure_iff_frequently.1 hw).and_eventually (hf.eventually_ne h)).exists
  exact hne hw'

/-- `w` is a *critical zero* of `g`: `dg_w = 0` and `d²g_w v v = 0` for all `v`. -/
def IsCriticalZero (g : Ed 2 → ℝ) (w : Ed 2) : Prop :=
  fderiv ℝ g w = 0 ∧ ∀ v, fderiv ℝ (fderiv ℝ g) w v v = 0

/-- **Closedness.** The critical zeros of a `C²` function are closed at `w`. -/
theorem isCriticalZero_of_mem_closure {g : Ed 2 → ℝ} {w : Ed 2} (hg : ContDiffAt ℝ 2 g w)
    (hw : w ∈ closure {w' | IsCriticalZero g w'}) : IsCriticalZero g w := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) w := hg.fderiv_right (m := 1) (by norm_num)
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ g)) w :=
    (h1.fderiv_right (m := 0) (by norm_num)).continuousAt
  refine ⟨eq_of_mem_closure_eq (f := fderiv ℝ g) h1.continuousAt
    (closure_mono (s := {w' | IsCriticalZero g w'}) (fun w' hw' => hw'.1) hw), ?_⟩
  intro v
  have hc : ContinuousAt (fun w' => fderiv ℝ (fderiv ℝ g) w' v v) w :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ _ v).continuous.continuousAt.comp h2))
  exact eq_of_mem_closure_eq (f := fun w' => fderiv ℝ (fderiv ℝ g) w' v v) hc
    (closure_mono (s := {w' | IsCriticalZero g w'}) (fun w' hw' => hw'.2 v) hw)

section Focus

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- The chart derivative of `R(x, y, ·)`. -/
lemma fderiv_yiR_comp_apply {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w : Ed 2}
    (hpU : φ w ∈ U) {x y : Ed d} (hx : x ∈ U) (hy : y ∈ U) (hxp : x ≠ φ w) (hyp : y ≠ φ w)
    (u : Ed 2) :
    fderiv ℝ (fun w' => yiR hG1 hG2 hR U x y (φ w')) w u =
      ⟪metricInitCovector hG1 hR U (φ w) x - metricInitCovector hG2 hR U (φ w) y,
        fderiv ℝ φ w u⟫ := by
  have hR' := hasFDerivAt_yiR hG1 hG2 hR hU1 hU2 hpU hx hy hxp hyp
  have hcomp := hR'.comp w (hφ.differentiable (by norm_num) w).hasFDerivAt
  rw [show (fun w' => yiR hG1 hG2 hR U x y (φ w')) = yiR hG1 hG2 hR U x y ∘ φ from rfl,
    hcomp.fderiv]
  simp [inner_sub_left]

/-- The chart Hessian of `R(x, y, ·)` is Yi's `Q` on the ray that reaches `y`. -/
lemma fderiv_fderiv_yiR_comp {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w : Ed 2}
    (hpU : φ w ∈ U) {x y : Ed d} (hx : x ∈ U) (hy : y ∈ U) (hxp : x ≠ φ w) (hyp : y ≠ φ w)
    {θ : Ed d} {s : ℝ} (hθy : (metricFlow hG2 hR s (φ w, θ)).1 = y) (v : Ed 2) :
    fderiv ℝ (fderiv ℝ (fun w' => yiR hG1 hG2 hR U x y (φ w'))) w v v =
      yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) θ x s v := by
  have hA := contDiffAt_polarCalib_comp hG2 hR hU2 hφ hpU hy hyp
  have hB := contDiffAt_polarCalib_comp hG1 hR hU1 hφ hpU hx hxp
  rw [show (fun w' => yiR hG1 hG2 hR U x y (φ w')) = fun w' =>
      metricPolarCalib hG2 hR U (φ w') y - metricPolarCalib hG1 hR U (φ w') x from rfl,
    fderiv_fderiv_sub_shift (hA.of_le (by norm_num)) (hB.of_le (by norm_num)) v]
  simp only [yiQ, chartHess, shiftChart, hθy]

/-- At a critical zero `w` of `R(x, y₀, φ ·)`, the matched covector `ξ` is the `G2`-initial
covector toward `y₀`, the matched ray reaches `y₀` at time `ℓ = d₂(φ w, y₀) > 0`, and Yi's `Q`
vanishes at `ℓ`. -/
theorem yi_reach_of_criticalZero {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w : Ed 2}
    (hpU : φ w ∈ U) {x y0 : Ed d} (hx : x ∈ U) (hy0 : y0 ∈ U) (hxp : x ≠ φ w) (hyp : y0 ≠ φ w)
    (hcz : IsCriticalZero (fun w' => yiR hG1 hG2 hR U x y0 (φ w')) w)
    {ξ : Ed d} (hξ1 : metricHam G2 (φ w, ξ) = 1 / 2)
    (hmatch : ∀ u, ⟪metricInitCovector hG1 hR U (φ w) x - ξ, fderiv ℝ φ w u⟫ = 0) {n : Ed d}
    (hnorm : ∀ v, (∀ u, ⟪v, fderiv ℝ φ w u⟫ = 0) → ∃ c : ℝ, v = c • n)
    (hin : 0 < ⟪n, G2 (φ w) ξ⟫)
    (hin2 : 0 < ⟪n, G2 (φ w) (metricInitCovector hG2 hR U (φ w) y0)⟫) :
    0 < metricPolarCalib hG2 hR U (φ w) y0 ∧
      (metricFlow hG2 hR (metricPolarCalib hG2 hR U (φ w) y0) (φ w, ξ)).1 = y0 ∧
      ∀ v, yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) ξ x (metricPolarCalib hG2 hR U (φ w) y0) v
        = 0 := by
  set θ2 := metricInitCovector hG2 hR U (φ w) y0 with hθ2_def
  set ℓ := metricPolarCalib hG2 hR U (φ w) y0 with hℓ_def
  obtain ⟨ζ, hζ, hζe⟩ := (hU2.bijOn (φ w) hpU).surjOn ⟨hy0, hyp⟩
  have hθ2 : θ2 = metricDir G2 (φ w) ζ := by
    rw [hθ2_def, metricInitCovector, ← hζe, (hU2.bijOn (φ w) hpU).injOn.leftInvOn_invFunOn hζ]
  have hθ21 : metricHam G2 (φ w, θ2) = 1 / 2 := by rw [hθ2]; exact metricHam_metricDir hG2 hζ.1
  have hℓpos : 0 < ℓ := by
    rw [hℓ_def, ← hζe, metricPolarCalib_metricExp hG2 hR hU2 hpU hζ]
    exact metricNorm_pos hG2 hζ.1
  -- the tangential parts of `θ2` and `ξ` agree, so `θ2 = ξ`
  have htan : ∀ u, ⟪θ2 - ξ, fderiv ℝ φ w u⟫ = 0 := by
    intro u
    have h1 := fderiv_yiR_comp_apply hG1 hG2 hR hU1 hU2 hφ hpU hx hy0 hxp hyp u
    rw [hcz.1] at h1
    have e : θ2 - ξ = (metricInitCovector hG1 hR U (φ w) x - ξ) -
        (metricInitCovector hG1 hR U (φ w) x - θ2) := by abel
    rw [e, inner_sub_left, hmatch u, ← h1]
    simp
  obtain ⟨c, hc⟩ := hnorm _ htan
  have hθξ : θ2 = ξ + c • n := by rw [← hc]; abel
  have hc0 : c = 0 := matched_covector_unique hG2 (hθξ ▸ hθ21) (hθξ ▸ hin2)
    (by simpa using hξ1) (by simpa using hin)
  have hθeq : θ2 = ξ := by rw [hθξ, hc0, zero_smul, add_zero]
  have hreach : (metricFlow hG2 hR ℓ (φ w, ξ)).1 = y0 := by
    rw [← hθeq]; exact metricFlow_initCovector hG2 hR hU2 hpU hy0 hyp
  refine ⟨hℓpos, hreach, fun v => ?_⟩
  rw [← fderiv_fderiv_yiR_comp hG1 hG2 hR hU1 hU2 hφ hpU hx hy0 hxp hyp hreach v]
  exact hcz.2 v

/-- **Step (e), closedness half.** At a critical zero `w` of `R(x, y₀, φ ·)`, the matched ray from
`φ w` reaches `y₀` at time `d₂(φ w, y₀)`, and that time is the focus time `s₁` of Prop 3.1. So
`Y w = y₀`. -/
theorem yi_prop32_focus_of_criticalZero {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w : Ed 2}
    (hpU : φ w ∈ U) {x y0 : Ed d} (hx : x ∈ U) (hy0 : y0 ∈ U) (hxp : x ≠ φ w) (hyp : y0 ≠ φ w)
    (hcz : IsCriticalZero (fun w' => yiR hG1 hG2 hR U x y0 (φ w')) w)
    {ξ : Ed d} (hξ1 : metricHam G2 (φ w, ξ) = 1 / 2)
    (hmatch : ∀ u, ⟪metricInitCovector hG1 hR U (φ w) x - ξ, fderiv ℝ φ w u⟫ = 0) {n : Ed d}
    (hnorm : ∀ v, (∀ u, ⟪v, fderiv ℝ φ w u⟫ = 0) → ∃ c : ℝ, v = c • n)
    (hin : 0 < ⟪n, G2 (φ w) ξ⟫)
    (hin2 : 0 < ⟪n, G2 (φ w) (metricInitCovector hG2 hR U (φ w) y0)⟫) {τ s1 : ℝ}
    (hdich : (∀ s ∈ Ioo 0 s1, PosDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) ξ x s)) ∧
      ∀ s ∈ Ioo s1 τ, NegDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) ξ x s))
    (hτ : metricPolarCalib hG2 hR U (φ w) y0 < τ) :
    metricPolarCalib hG2 hR U (φ w) y0 = s1 ∧ (metricFlow hG2 hR s1 (φ w, ξ)).1 = y0 := by
  obtain ⟨hℓpos, hreach, hzero⟩ := yi_reach_of_criticalZero hG1 hG2 hR hU1 hU2 hφ hpU hx hy0
    hxp hyp hcz hξ1 hmatch hnorm hin hin2
  have hℓs := focus_time_unique hdich ⟨hℓpos, hτ⟩ fun v _ => hzero v
  exact ⟨hℓs, hℓs ▸ hreach⟩

/-- **Step (e), converse.** If the matched ray from `φ w` has focus time `s₁` (Yi's `Q` vanishes),
then `w` is a critical zero of `R(x, Y w, φ ·)`. -/
theorem yi_prop32_criticalZero_of_focus {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w : Ed 2}
    (hpU : φ w ∈ U) {x : Ed d} (hx : x ∈ U) (hxp : x ≠ φ w)
    {ξ : Ed d} (hξ1 : metricHam G2 (φ w, ξ) = 1 / 2)
    (hmatch : ∀ u, ⟪metricInitCovector hG1 hR U (φ w) x - ξ, fderiv ℝ φ w u⟫ = 0) {s1 : ℝ}
    (hs1 : 0 < s1) (hsξ : s1 • ξ ∈ metricPolarDomain hG2 hR (φ w) U)
    (hfocus : ∀ v, v ≠ 0 → yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) ξ x s1 v = 0) :
    IsCriticalZero
      (fun w' => yiR hG1 hG2 hR U x (metricFlow hG2 hR s1 (φ w, ξ)).1 (φ w')) w := by
  set y0 := (metricFlow hG2 hR s1 (φ w, ξ)).1 with hy0_def
  obtain ⟨-, hy0U, hy0p⟩ := ray_mem hG2 hR hU2 hpU hξ1 hs1 hsξ ⟨hs1, le_rfl⟩
  have hexp : metricExp hG2 hR (φ w) (s1 • ξ) = y0 := metricExp_smul_unit hG2 hR hξ1 hs1
  have hθ : metricInitCovector hG2 hR U (φ w) y0 = ξ := by
    rw [← hexp, metricInitCovector_ray hG2 hR hU2 hpU hξ1 hs1 hsξ]
  refine ⟨?_, fun v => ?_⟩
  · ext u
    rw [fderiv_yiR_comp_apply hG1 hG2 hR hU1 hU2 hφ hpU hx hy0U hxp hy0p u, hθ]
    simpa using hmatch u
  · rw [fderiv_fderiv_yiR_comp hG1 hG2 hR hU1 hU2 hφ hpU hx hy0U hxp hy0p hy0_def.symm v]
    by_cases hv : v = 0
    · subst hv; simp [yiQ, chartHess]
    · exact hfocus v hv

/-- **Yi, Prop 3.2, step (e), on a connected chart domain.** Let `V` be preconnected, and let `Q w`
be Yi's `Q` along the matched ray from `φ w`. Suppose Prop 3.1 holds at every `w ∈ V` (`hdich`)
and the set `C` of `w` whose focus point is `y₀` is relatively open (`hopen`, local constancy from
steps (b)-(d)) and meets `V`. Then every `w ∈ V` has a focus time `s₁` with focus point `y₀`.
Closedness of `C` is proved here: a limit of points of `C` is a critical zero of `R(x, y₀, φ ·)`
(`isCriticalZero_of_mem_closure`), so its matched ray reaches `y₀` at the focus time. -/
theorem yi_prop32_focus_eq_on_chart {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {V : Set (Ed 2)}
    (hV : IsPreconnected V) (hVU : ∀ w ∈ V, φ w ∈ U) {x y0 : Ed d} (hx : x ∈ U) (hy0 : y0 ∈ U)
    (hxV : ∀ w ∈ V, x ≠ φ w) (hyV : ∀ w ∈ V, y0 ≠ φ w) {ξ n : Ed 2 → Ed d} {τ : Ed 2 → ℝ}
    (hξ1 : ∀ w ∈ V, metricHam G2 (φ w, ξ w) = 1 / 2)
    (hmatch : ∀ w ∈ V, ∀ u, ⟪metricInitCovector hG1 hR U (φ w) x - ξ w, fderiv ℝ φ w u⟫ = 0)
    (hnorm : ∀ w ∈ V, ∀ v, (∀ u, ⟪v, fderiv ℝ φ w u⟫ = 0) → ∃ c : ℝ, v = c • n w)
    (hin : ∀ w ∈ V, 0 < ⟪n w, G2 (φ w) (ξ w)⟫)
    (hin2 : ∀ w ∈ V, 0 < ⟪n w, G2 (φ w) (metricInitCovector hG2 hR U (φ w) y0)⟫)
    (hdom : ∀ w ∈ V, ∀ s ∈ Ioo 0 (τ w), s • ξ w ∈ metricPolarDomain hG2 hR (φ w) U)
    (hτ : ∀ w ∈ V, metricPolarCalib hG2 hR U (φ w) y0 < τ w)
    (hdich : ∀ w ∈ V,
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
      rcases hdich w hwV with hpd | ⟨s1, hs1, hfoc, hdi⟩
      · obtain ⟨v, hv⟩ := exists_ne (0 : Ed 2)
        have := hpd _ ⟨hℓpos, hτ w hwV⟩ v hv
        rw [hzero v] at this
        exact absurd this (lt_irrefl _)
      · have hℓs := focus_time_unique hdi ⟨hℓpos, hτ w hwV⟩ fun v _ => hzero v
        exact ⟨s1, hs1, hfoc, hℓs ▸ hreach⟩)
  intro w hw
  exact (hsub hw).2

end Focus

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
