/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusConstancy3D
public import MathlibExt.Analysis.Calculus.FocusTimeSmooth

/-!
# Yi's Proposition 3.2, step (b): the focus time is `C¹` (BR3, rung T2e-b)

PARTIAL. Setting (Yi, arXiv 2612.02842, proof of Prop 3.2, `n = 3`): a `C³` chart
`φ : Ed 2 → Ed d` of the boundary, launch covectors `θ w` of the second metric at `φ w` (a `C³`
family), the ray `y(s, w) = π (metricFlow s (φ w, θ w))`, a fixed `x`, and the chart Hessian
`yiQ` of `R(x, y(s, w), ·)` at `φ w` in the chart re-centred at `w`.

* `yiTrace`: the trace of `yiQ` over the standard basis of `Ed 2`.
* `contDiffAt_yiTrace`: the trace is jointly `C¹` in `(s, w)`.
* `hasDerivAt_yiTrace_neg`: its `s`-derivative is negative along the ray (Lemma 3.2 on a basis).
* `yi_prop32_focusTime_contDiffAt`: if `s*(w)` is a focus time (the Hessian vanishes) for every
  `w` near `w₀`, then `s*` is `C¹` at `w₀` (implicit function theorem,
  `contDiffAt_of_strictAnti_zero`).

Named inputs: `C³` dependence of the launch covector `θ` on `w` (for Yi's data `θ` is the matched
covector of `ξ₁(x, φ w)`), the unit band, transversality of the chart to the ray, and some time
`τ w > b` up to which the ray stays in the simple domain (Yi: smooth dependence + transversality
at the first exit).

This is a machine check of a step of Yi's proof under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open EikonalHessian MathlibExt.Analysis.Calculus.FocusTimeSmooth

variable {d : ℕ}

section Trace

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- The standard basis vector `e_i` of `Ed 2`. -/
noncomputable abbrev yiBasis (i : Fin 2) : Ed 2 := EuclideanSpace.single i 1

lemma yiBasis_ne_zero (i : Fin 2) : yiBasis i ≠ 0 := by
  intro h
  have := congrArg (fun v : Ed 2 => v i) h
  simp [yiBasis] at this

/-- **The trace of Yi's boundary Hessian** in the chart re-centred at `w`, along the ray from
`(φ w, θ w)` at time `s`, over the standard basis. -/
noncomputable def yiTrace (U : Set (Ed d)) (φ θ : Ed 2 → Ed d) (x : Ed d) (q : ℝ × Ed 2) : ℝ :=
  ∑ i : Fin 2, yiQ hG1 hG2 hR U (shiftChart φ q.2) (φ q.2) (θ q.2) x q.1 (yiBasis i)

/-- The chart Hessian of the polar radius toward a moving target, as a parameter Hessian. -/
lemma chartHess_shift_eq (G : Ed d → Ed d →L[ℝ] Ed d) (hG : IsCometric G) (U : Set (Ed d))
    (φ : Ed 2 → Ed d) (z : Ed d) (w v : Ed 2) :
    chartHess hG hR U (shiftChart φ w) z v =
      fderiv ℝ (fderiv ℝ (fun u => metricPolarCalib hG hR U (φ (w + u)) z)) 0 v v := rfl

/-- **Joint smoothness of the trace.** -/
theorem contDiffAt_yiTrace {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ θ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w0 : Ed 2}
    (hθ : ContDiffAt ℝ 3 θ w0) (hθ1 : metricHam G2 (φ w0, θ w0) = 1 / 2) (hpU : φ w0 ∈ U)
    {s0 τ : ℝ} (hs0 : 0 < s0) (hs0τ : s0 < τ) (hτθ : τ • θ w0 ∈ metricPolarDomain hG2 hR (φ w0) U)
    {x : Ed d} (hx : x ∈ U) (hxp : x ≠ φ w0) :
    ContDiffAt ℝ 1 (yiTrace hG1 hG2 hR U φ θ x) (s0, w0) := by
  -- the ray family is `C³`
  have hy : ContDiffAt ℝ 3 (fun q : ℝ × Ed 2 => (metricFlow hG2 hR q.1 (φ q.2, θ q.2)).1)
      (s0, w0) := by
    have hflow := (metricFlow_contDiff hG2 hR 3).contDiffAt (x := ((φ w0, θ w0), s0))
    have hin : ContDiffAt ℝ 3 (fun q : ℝ × Ed 2 => ((φ q.2, θ q.2), q.1)) (s0, w0) :=
      ((hφ.contDiffAt.comp _ contDiffAt_snd).prodMk (hθ.comp _ contDiffAt_snd)).prodMk
        contDiffAt_fst
    have h2 := ContDiffAt.comp (g := fun p : Phase d × ℝ => metricFlow hG2 hR p.2 p.1)
      (f := fun q : ℝ × Ed 2 => ((φ q.2, θ q.2), q.1)) (s0, w0) hflow hin
    exact ContDiffAt.comp (g := Prod.fst)
      (f := fun q : ℝ × Ed 2 => metricFlow hG2 hR q.1 (φ q.2, θ q.2)) (s0, w0) contDiffAt_fst h2
  -- the endpoint is `exp_{φ w0} (s0 θ w0)`
  obtain ⟨hsθ, -, -⟩ := ray_mem hG2 hR hU2 hpU hθ1 (hs0.trans hs0τ) hτθ ⟨hs0, hs0τ.le⟩
  have hexp : metricExp hG2 hR (φ w0) (s0 • θ w0) = (metricFlow hG2 hR s0 (φ w0, θ w0)).1 :=
    metricExp_smul_unit hG2 hR hθ1 hs0
  have hr2 := contDiffAt_metricPolarCalib_joint hG2 hR hU2 hpU hsθ 3 (by norm_num)
  rw [hexp] at hr2
  obtain ⟨ξ, hξ, hξe⟩ := (hU1.bijOn (φ w0) hpU).surjOn ⟨hx, hxp⟩
  have hr1 := contDiffAt_metricPolarCalib_joint hG1 hR hU1 hpU hξ 3 (by norm_num)
  rw [hξe] at hr1
  -- the two terms as parameter Hessians of `C³` functions
  have hbase : ContDiffAt ℝ 3 (fun z : (ℝ × Ed 2) × Ed 2 => φ (z.1.2 + z.2)) ((s0, w0), 0) := by
    have : ContDiffAt ℝ 3 (fun z : (ℝ × Ed 2) × Ed 2 => z.1.2 + z.2) ((s0, w0), 0) :=
      (contDiffAt_snd.comp _ contDiffAt_fst).add contDiffAt_snd
    exact ContDiffAt.comp (g := φ) (f := fun z : (ℝ × Ed 2) × Ed 2 => z.1.2 + z.2)
      ((s0, w0), (0 : Ed 2)) hφ.contDiffAt this
  have hyz : ContDiffAt ℝ 3
      (fun z : (ℝ × Ed 2) × Ed 2 => (metricFlow hG2 hR z.1.1 (φ z.1.2, θ z.1.2)).1)
      ((s0, w0), 0) :=
    ContDiffAt.comp (g := fun q : ℝ × Ed 2 => (metricFlow hG2 hR q.1 (φ q.2, θ q.2)).1)
      (f := fun z : (ℝ × Ed 2) × Ed 2 => z.1) ((s0, w0), (0 : Ed 2)) hy contDiffAt_fst
  have hF2 : ContDiffAt ℝ 3
      (fun z : (ℝ × Ed 2) × Ed 2 => metricPolarCalib hG2 hR U (φ (z.1.2 + z.2))
        (metricFlow hG2 hR z.1.1 (φ z.1.2, θ z.1.2)).1) ((s0, w0), 0) :=
    ContDiffAt.comp (g := fun p : Ed d × Ed d => metricPolarCalib hG2 hR U p.1 p.2)
      (f := fun z : (ℝ × Ed 2) × Ed 2 =>
        (φ (z.1.2 + z.2), (metricFlow hG2 hR z.1.1 (φ z.1.2, θ z.1.2)).1))
      ((s0, w0), (0 : Ed 2)) (by simpa using hr2) (hbase.prodMk hyz)
  have hF1 : ContDiffAt ℝ 3
      (fun z : (ℝ × Ed 2) × Ed 2 => metricPolarCalib hG1 hR U (φ (z.1.2 + z.2)) x)
      ((s0, w0), 0) :=
    ContDiffAt.comp (g := fun p : Ed d × Ed d => metricPolarCalib hG1 hR U p.1 p.2)
      (f := fun z : (ℝ × Ed 2) × Ed 2 => (φ (z.1.2 + z.2), x))
      ((s0, w0), (0 : Ed 2)) (by simpa using hr1) (hbase.prodMk contDiffAt_const)
  have h2 := fun i : Fin 2 => contDiffAt_paramHessian hF2 (yiBasis i)
  have h1 := fun i : Fin 2 => contDiffAt_paramHessian hF1 (yiBasis i)
  exact ContDiffAt.sum fun i _ => (h2 i).sub (h1 i)

/-- **Lemma 3.2 for the trace.** Along the ray at a fixed `w`, the trace has negative
`s`-derivative. -/
theorem hasDerivAt_yiTrace_neg {U : Set (Ed d)} (hU2 : IsMetricSimpleOn hG2 hR U)
    {φ θ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w : Ed 2}
    (hθ1 : metricHam G2 (φ w, θ w) = 1 / 2) (hpU : φ w ∈ U) {τ : ℝ} (hτ : 0 < τ)
    (hτθ : τ • θ w ∈ metricPolarDomain hG2 hR (φ w) U)
    (htr : ∀ v, v ≠ 0 → fderiv ℝ φ w v ∉ Submodule.span ℝ {G2 (φ w) (θ w)}) (x : Ed d) :
    ∀ s ∈ Ioo 0 τ, ∃ D < 0, HasDerivAt (fun s' => yiTrace hG1 hG2 hR U φ θ x (s', w)) D s := by
  intro s hs
  set ψ := shiftChart φ w with hψ_def
  have hψC : ContDiff ℝ 3 ψ := contDiff_shiftChart hφ w
  have hψ0U : ψ 0 ∈ U := by simp [ψ, hpU]
  have hray := ray_mem hG2 hR hU2 hpU hθ1 hτ hτθ ⟨hs.1, hs.2.le⟩
  have hterm : ∀ i : Fin 2, ∃ D < 0, HasDerivAt (fun s' =>
      yiQ hG1 hG2 hR U ψ (φ w) (θ w) x s' (yiBasis i)) D s := by
    intro i
    set v := yiBasis i
    have hqC : ContDiff ℝ 3 (fun a : ℝ => ψ (a • v)) := hψC.comp (contDiff_id.smul contDiff_const)
    have hq0 : (fun a : ℝ => ψ (a • v)) 0 = φ w := by simp [ψ]
    have hu : deriv (fun a : ℝ => ψ (a • v)) 0 ∉ Submodule.span ℝ {G2 (φ w) (θ w)} := by
      rw [deriv_comp_smul_zero hψC, hψ_def, fderiv_shiftChart_zero]
      exact htr v (yiBasis_ne_zero i)
    obtain ⟨D, hD, hdD⟩ := hasDerivAt_hessian_metricPolarCalib_neg hG2 hR hU2 hqC hpU hq0 hθ1
      hs.1 hray.1 hu
    have hev : (fun s' => da (da (polarFamily hG2 hR U (fun a => ψ (a • v))))
        ((metricFlow hG2 hR s' (φ w, θ w)).1, 0)) =ᶠ[𝓝 s]
        fun s' => chartHess hG2 hR U ψ (metricFlow hG2 hR s' (φ w, θ w)).1 v := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs'
      have hr := ray_mem hG2 hR hU2 hpU hθ1 hτ hτθ ⟨hs'.1, hs'.2.le⟩
      exact da_da_polarFamily_eq_chartHess hG2 hR hU2 hψC hψ0U hr.2.1
        (by simpa [ψ] using hr.2.2) v
    refine ⟨D, hD, ?_⟩
    have := (hdD.congr_of_eventuallyEq hev.symm).sub_const (chartHess hG1 hR U ψ x v)
    simpa [yiQ, sub_eq_add_neg] using this
  choose D hD hdD using hterm
  refine ⟨∑ i, D i, ?_, ?_⟩
  · have : ∑ i : Fin 2, D i < ∑ _i : Fin 2, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hD i
    simpa using this
  · have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hdD i
    simpa [yiTrace, ψ] using this

/-- **Yi's Prop 3.2, step (b): the focus time is `C¹`.** If, for every `w` near `w₀`, the ray
from `(φ w, θ w)` stays in the simple domain up to some `τ w > b`, the chart is transverse to it,
and `s* w ∈ (0, τ w)` is a focus time (Yi's boundary Hessian vanishes), then `s*` is `C¹` at
`w₀`. -/
theorem yi_prop32_focusTime_contDiffAt {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ θ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w0 : Ed 2}
    (hθ : ContDiffAt ℝ 3 θ w0) {x : Ed d} (hx : x ∈ U) (hxp : x ≠ φ w0)
    {sstar τ : Ed 2 → ℝ} {b : ℝ} (hb : sstar w0 < b)
    (hev : ∀ᶠ w in 𝓝 w0, metricHam G2 (φ w, θ w) = 1 / 2 ∧ φ w ∈ U ∧ b < τ w ∧
      τ w • θ w ∈ metricPolarDomain hG2 hR (φ w) U ∧
      (∀ v, v ≠ 0 → fderiv ℝ φ w v ∉ Submodule.span ℝ {G2 (φ w) (θ w)}) ∧
      sstar w ∈ Ioo 0 (τ w) ∧
      ∀ v, v ≠ 0 → yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (θ w) x (sstar w) v = 0) :
    ContDiffAt ℝ 1 sstar w0 := by
  set T := yiTrace hG1 hG2 hR U φ θ x with hT_def
  obtain ⟨hθ1, hpU, hbτ, hτθ, htr, hsw, -⟩ := hev.self_of_nhds
  have hs0 : 0 < sstar w0 := hsw.1
  have hτpos : ∀ {w}, sstar w ∈ Ioo 0 (τ w) → 0 < τ w := fun h => h.1.trans h.2
  -- strict decrease along each ray
  have hanti : ∀ w, metricHam G2 (φ w, θ w) = 1 / 2 → φ w ∈ U → 0 < τ w →
      τ w • θ w ∈ metricPolarDomain hG2 hR (φ w) U →
      (∀ v, v ≠ 0 → fderiv ℝ φ w v ∉ Submodule.span ℝ {G2 (φ w) (θ w)}) →
      StrictAntiOn (fun s => T (s, w)) (Ioo 0 (τ w)) := by
    intro w h1 h2 h3 h4 h5
    have hd := hasDerivAt_yiTrace_neg hG1 hG2 hR hU2 hφ h1 h2 h3 h4 h5 x
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (τ w)) (fun s hs => ?_) fun s hs => ?_
    · obtain ⟨D, -, hD⟩ := hd s hs
      exact hD.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hs
      obtain ⟨D, hD, hdD⟩ := hd s hs
      rw [hdD.deriv]; exact hD
  have hJ : ∀ᶠ w in 𝓝 w0, b < τ w ∧ sstar w ∈ Ioo 0 (τ w) ∧ T (sstar w, w) = 0 ∧
      StrictAntiOn (fun s => T (s, w)) (Ioo 0 (τ w)) := by
    filter_upwards [hev] with w hw
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
    refine ⟨h3, h6, ?_, hanti w h1 h2 (hτpos h6) h4 h5⟩
    simp only [T, yiTrace]
    exact Finset.sum_eq_zero fun i _ => h7 _ (yiBasis_ne_zero i)
  have hT0 : T (sstar w0, w0) = 0 := hJ.self_of_nhds.2.2.1
  have hTc : ContDiffAt ℝ 1 T (sstar w0, w0) :=
    contDiffAt_yiTrace hG1 hG2 hR hU1 hU2 hφ hθ hθ1 hpU hs0 hsw.2 hτθ hx hxp
  have hTs : fderiv ℝ T (sstar w0, w0) (1, 0) ≠ 0 := by
    obtain ⟨D, hD, hdD⟩ := hasDerivAt_yiTrace_neg hG1 hG2 hR hU2 hφ hθ1 hpU (hτpos hsw) hτθ htr x
      (sstar w0) hsw
    have hfd : HasFDerivAt T (fderiv ℝ T (sstar w0, w0)) (sstar w0, w0) :=
      (hTc.differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => ((s, w0) : ℝ × Ed 2)) ((1 : ℝ), (0 : Ed 2)) (sstar w0) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ w0)
    have h2 := hfd.comp_hasDerivAt (sstar w0) hline
    have := h2.unique hdD
    rw [this]; exact hD.ne
  exact contDiffAt_of_strictAnti_zero le_rfl hTc hTs hs0 hb hT0 rfl hJ

end Trace

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
