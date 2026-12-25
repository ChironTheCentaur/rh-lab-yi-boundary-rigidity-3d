/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiRayBound3D

/-!
# Yi's Proposition 3.2, steps (b)-(d) in every immersed chart: the focus set is open (BR3, hopen)

Setting (Yi, arXiv 2612.02842, proof of Prop 3.2, `n = 3`): `Σ = ∂M = {h = 0}`, an immersed chart
`φ` of `Σ`, the matched covectors `ξ = yiXi .. x` and the ray bound `τ = yiTau .. y₀ x`. If the
matched ray from `φ w` focuses at `y₀` (`YiChartFocus` at `w`), so does the matched ray from
`φ w'` for every `w'` near `w` (`yi_chartFocus_open`). This is the input `hopen` of
`yi_theorem1_main`.

Route (Yi's steps (b)-(d), plus the facts they rest on):
* `contDiffAt_matchedCovector_comp`, `contDiffAt_initCovector_comp`: `w ↦ ξ (φ w)` is `C¹` when
  `h` is `C²` (so no `C⁴` hypothesis on `h` is needed).
* `contDiffAt_yiTrace_of_C1`, `yi_prop32_focusTime_contDiffAt_of_C1`: the trace of Yi's `Q` is
  `C¹` and the focus time is `C¹` (step (b)) for `C¹` launch covectors.
* `exists_injOn_of_injective_fderiv`: an immersion is injective near each point.
* `yiChartDichotomy_upTo`: Prop 3.1 along the matched ray up to a fixed time `T`.
* `yi_ray_not_mem_frontier`: a geodesic segment of `M` from `p ∈ M` to `y ∈ M` does not meet
  `∂M` in between. This is Yi's strict convexity in the form the standing hypothesis `hin2` states
  it (`θ₂_q(y)` strictly inward at every `q ∈ ∂M`): at a touching point `q` the two directions
  toward the ends are opposite, so both cannot be inward.
* `yi_chartFocus_open`: nearby rays have a focus before a fixed time `b` (dichotomy + continuity
  of the trace), the focus time is `C¹`, `dZ = 0` (step (c), `yi_prop32_dZ_zero`), so the focus map
  is locally constant (step (d), `yi_prop32_focus_locallyConstant`), hence equal to `y₀`; then the
  focus time is `d₂(φ w', y₀) < τ(φ w')`.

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
open EikonalHessian MathlibExt.Analysis.Calculus.FocusTimeSmooth

variable {d : ℕ}

section Smooth

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

include hG2 in
/-- **The matched covector along `C¹` data is `C¹`.** -/
theorem contDiffAt_matchedCovector_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P n ξ : E → Ed d} {w0 : E} (hP : ContDiffAt ℝ 1 P w0) (hn : ContDiffAt ℝ 1 n w0)
    (hξ : ContDiffAt ℝ 1 ξ w0) (hn0 : n w0 ≠ 0) (hQ : matchedQ G2 (P w0) (n w0) (ξ w0) < 1) :
    ContDiffAt ℝ 1 (fun w => matchedCovector G2 (P w) (n w) (ξ w)) w0 := by
  have hG : ContDiffAt ℝ 1 (fun w => G2 (P w)) w0 :=
    ((hG2.smooth.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt).comp w0 hP
  have hGn := hG.clm_apply hn
  have hGξ := hG.clm_apply hξ
  have ha := hn.inner ℝ hGn
  have hb := hn.inner ℝ hGξ
  have he := hξ.inner ℝ hGξ
  have hapos : 0 < ⟪n w0, G2 (P w0) (n w0)⟫ := hG2.pos _ _ hn0
  have hQc : ContDiffAt ℝ 1 (fun w => matchedQ G2 (P w) (n w) (ξ w)) w0 :=
    he.sub ((hb.pow 2).div ha hapos.ne')
  have hsq : ContDiffAt ℝ 1 (fun w => Real.sqrt ((1 - matchedQ G2 (P w) (n w) (ξ w)) /
      ⟪n w, G2 (P w) (n w)⟫)) w0 := by
    refine ((contDiffAt_const.sub hQc).div ha hapos.ne').sqrt ?_
    exact (div_pos (by linarith) hapos).ne'
  have hc : ContDiffAt ℝ 1 (fun w => matchedCoeff G2 (P w) (n w) (ξ w)) w0 :=
    (hb.div ha hapos.ne').neg.add hsq
  exact hξ.add (hc.smul hn)

include hG1 in
/-- **The initial covector toward a fixed point is `C¹` along a `C³` chart.** -/
lemma contDiffAt_initCovector_comp {U : Set (Ed d)} (hU : IsMetricSimpleOn hG1 hR U)
    {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w0 : Ed 2} {z : Ed d} (hp : φ w0 ∈ U) (hz : z ∈ U)
    (hne : z ≠ φ w0) :
    ContDiffAt ℝ 1 (fun w => metricInitCovector hG1 hR U (φ w) z) w0 := by
  set r : Ed d → ℝ := fun p' => metricPolarCalib hG1 hR U p' z with hr_def
  have hev : (fun w => metricInitCovector hG1 hR U (φ w) z) =ᶠ[𝓝 w0]
      fun w => -dualCoord d (fderiv ℝ r (φ w)) := by
    have hnhds : U ∩ {z}ᶜ ∈ 𝓝 (φ w0) :=
      inter_mem (hU.isOpen.mem_nhds hp) (isOpen_compl_singleton.mem_nhds hne.symm)
    filter_upwards [(hφ.continuous.continuousAt (x := w0)).preimage_mem_nhds hnhds] with w hw
    rw [(hasFDerivAt_metricPolarCalib_base hG1 hR hU hw.1 hz (Ne.symm hw.2)).fderiv,
      dualCoord_innerSL, neg_neg]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hr2 : ContDiffAt ℝ 1 (fderiv ℝ r) (φ w0) :=
    (contDiffAt_polarCalib_base hG1 hR hU hp hz hne).fderiv_right (m := 1) (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fun w => fderiv ℝ r (φ w)) w0 :=
    ContDiffAt.comp (g := fderiv ℝ r) (f := φ) w0 hr2 (hφ.contDiffAt.of_le (by norm_num))
  exact ((dualCoord d).contDiff.contDiffAt.comp w0 h1).neg

/-- The gradient of a `C²` function is `C¹`. -/
lemma contDiffAt_yiN {h : Ed d → ℝ} {p : Ed d} (hh : ContDiffAt ℝ 2 h p) :
    ContDiffAt ℝ 1 (yiN h) p := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) p := hh.fderiv_right (m := 1) (by norm_num)
  exact ((InnerProductSpace.toDual ℝ (Ed d)).symm.toContinuousLinearEquiv.contDiff.contDiffAt).comp
    p h1

include hG1 hG2 in
/-- **The shared matched covector is `C¹` along a chart**, for `h` of class `C²`. -/
theorem contDiffAt_yiXi_comp {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U) {h : Ed d → ℝ}
    {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w0 : Ed 2} {x : Ed d} (hpU : φ w0 ∈ U) (hx : x ∈ U)
    (hxp : x ≠ φ w0) (hh : ContDiffAt ℝ 2 h (φ w0)) (hn : yiN h (φ w0) ≠ 0)
    (hQ : matchedQ G2 (φ w0) (yiN h (φ w0)) (metricInitCovector hG1 hR U (φ w0) x) < 1) :
    ContDiffAt ℝ 1 (fun w => yiXi G2 hG1 hR U h x (φ w)) w0 := by
  have hN : ContDiffAt ℝ 1 (fun w => yiN h (φ w)) w0 :=
    ContDiffAt.comp (g := yiN h) (f := φ) w0 (contDiffAt_yiN hh) (hφ.contDiffAt.of_le (by norm_num))
  exact contDiffAt_matchedCovector_comp hG2 (hφ.contDiffAt.of_le (by norm_num)) hN
    (contDiffAt_initCovector_comp hG1 hR hU1 hφ hpU hx hxp) hn hQ

end Smooth

section Trace

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- **Joint smoothness of the trace for `C¹` launch covectors.** `contDiffAt_yiTrace` asks `θ` of
class `C³`; the trace only needs the ray endpoints `C¹`, since `θ` does not enter the chart
Hessian (it only moves the target point). -/
theorem contDiffAt_yiTrace_of_C1 {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ θ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w0 : Ed 2}
    (hθ : ContDiffAt ℝ 1 θ w0) (hθ1 : metricHam G2 (φ w0, θ w0) = 1 / 2) (hpU : φ w0 ∈ U)
    {s0 τ : ℝ} (hs0 : 0 < s0) (hs0τ : s0 < τ) (hτθ : τ • θ w0 ∈ metricPolarDomain hG2 hR (φ w0) U)
    {x : Ed d} (hx : x ∈ U) (hxp : x ≠ φ w0) :
    ContDiffAt ℝ 1 (yiTrace hG1 hG2 hR U φ θ x) (s0, w0) := by
  -- the ray family is `C¹`
  have hy : ContDiffAt ℝ 1 (fun q : ℝ × Ed 2 => (metricFlow hG2 hR q.1 (φ q.2, θ q.2)).1)
      (s0, w0) := by
    have hflow := (metricFlow_contDiff hG2 hR 1).contDiffAt (x := ((φ w0, θ w0), s0))
    have hin : ContDiffAt ℝ 1 (fun q : ℝ × Ed 2 => ((φ q.2, θ q.2), q.1)) (s0, w0) :=
      (((hφ.contDiffAt.of_le (by norm_num)).comp _ contDiffAt_snd).prodMk
        (hθ.comp _ contDiffAt_snd)).prodMk contDiffAt_fst
    have h2 := ContDiffAt.comp (g := fun p : Phase d × ℝ => metricFlow hG2 hR p.2 p.1)
      (f := fun q : ℝ × Ed 2 => ((φ q.2, θ q.2), q.1)) (s0, w0) hflow hin
    exact ContDiffAt.comp (g := Prod.fst)
      (f := fun q : ℝ × Ed 2 => metricFlow hG2 hR q.1 (φ q.2, θ q.2)) (s0, w0) contDiffAt_fst h2
  obtain ⟨hsθ, -, -⟩ := ray_mem hG2 hR hU2 hpU hθ1 (hs0.trans hs0τ) hτθ ⟨hs0, hs0τ.le⟩
  have hexp : metricExp hG2 hR (φ w0) (s0 • θ w0) = (metricFlow hG2 hR s0 (φ w0, θ w0)).1 :=
    metricExp_smul_unit hG2 hR hθ1 hs0
  set z0 := (metricFlow hG2 hR s0 (φ w0, θ w0)).1 with hz0
  have hr2 := contDiffAt_metricPolarCalib_joint hG2 hR hU2 hpU hsθ 3 (by norm_num)
  rw [hexp] at hr2
  obtain ⟨ξ, hξ, hξe⟩ := (hU1.bijOn (φ w0) hpU).surjOn ⟨hx, hxp⟩
  have hr1 := contDiffAt_metricPolarCalib_joint hG1 hR hU1 hpU hξ 3 (by norm_num)
  rw [hξe] at hr1
  -- the two terms as parameter Hessians of `C³` functions
  have hbase2 : ContDiffAt ℝ 3 (fun z : (Ed 2 × Ed d) × Ed 2 => φ (z.1.1 + z.2)) ((w0, z0), 0) := by
    have : ContDiffAt ℝ 3 (fun z : (Ed 2 × Ed d) × Ed 2 => z.1.1 + z.2) ((w0, z0), 0) :=
      (contDiffAt_fst.comp _ contDiffAt_fst).add contDiffAt_snd
    exact ContDiffAt.comp (g := φ) (f := fun z : (Ed 2 × Ed d) × Ed 2 => z.1.1 + z.2)
      ((w0, z0), (0 : Ed 2)) hφ.contDiffAt this
  have hK2 : ContDiffAt ℝ 3
      (fun z : (Ed 2 × Ed d) × Ed 2 => metricPolarCalib hG2 hR U (φ (z.1.1 + z.2)) z.1.2)
      ((w0, z0), 0) :=
    ContDiffAt.comp (g := fun p : Ed d × Ed d => metricPolarCalib hG2 hR U p.1 p.2)
      (f := fun z : (Ed 2 × Ed d) × Ed 2 => (φ (z.1.1 + z.2), z.1.2))
      ((w0, z0), (0 : Ed 2)) (by simpa using hr2)
      (hbase2.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
  have hbase1 : ContDiffAt ℝ 3 (fun z : Ed 2 × Ed 2 => φ (z.1 + z.2)) (w0, 0) := by
    have : ContDiffAt ℝ 3 (fun z : Ed 2 × Ed 2 => z.1 + z.2) (w0, 0) :=
      contDiffAt_fst.add contDiffAt_snd
    exact ContDiffAt.comp (g := φ) (f := fun z : Ed 2 × Ed 2 => z.1 + z.2) (w0, (0 : Ed 2))
      hφ.contDiffAt this
  have hK1 : ContDiffAt ℝ 3
      (fun z : Ed 2 × Ed 2 => metricPolarCalib hG1 hR U (φ (z.1 + z.2)) x) (w0, 0) :=
    ContDiffAt.comp (g := fun p : Ed d × Ed d => metricPolarCalib hG1 hR U p.1 p.2)
      (f := fun z : Ed 2 × Ed 2 => (φ (z.1 + z.2), x)) (w0, (0 : Ed 2)) (by simpa using hr1)
      (hbase1.prodMk contDiffAt_const)
  have hg : ContDiffAt ℝ 1 (fun q : ℝ × Ed 2 => (q.2, (metricFlow hG2 hR q.1 (φ q.2, θ q.2)).1))
      (s0, w0) := contDiffAt_snd.prodMk hy
  have h2 := fun i : Fin 2 => ContDiffAt.comp (s0, w0) (contDiffAt_paramHessian hK2 (yiBasis i)) hg
  have h1 := fun i : Fin 2 => ContDiffAt.comp (s0, w0) (contDiffAt_paramHessian hK1 (yiBasis i))
    (contDiffAt_snd (p := ((s0, w0) : ℝ × Ed 2)))
  exact ContDiffAt.sum fun i _ => (h2 i).sub (h1 i)

/-- **Yi's Prop 3.2, step (b), for `C¹` launch covectors** (`yi_prop32_focusTime_contDiffAt` with
`θ` of class `C¹`). -/
theorem yi_prop32_focusTime_contDiffAt_of_C1 {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ θ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w0 : Ed 2}
    (hθ : ContDiffAt ℝ 1 θ w0) {x : Ed d} (hx : x ∈ U) (hxp : x ≠ φ w0)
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
    contDiffAt_yiTrace_of_C1 hG1 hG2 hR hU1 hU2 hφ hθ hθ1 hpU hs0 hsw.2 hτθ hx hxp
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

section Inj

/-- **An immersion is locally injective.** -/
theorem exists_injOn_of_injective_fderiv {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w0 : Ed 2}
    (hinj : Injective (fderiv ℝ φ w0)) : ∃ r > 0, InjOn φ (ball w0 r) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (fderiv ℝ φ w0 : Ed 2 →ₗ[ℝ] Ed d) (LinearMap.ker_eq_bot.2 hinj)
  set L : Ed d →L[ℝ] Ed 2 := LinearMap.toContinuousLinearMap g with hL
  have hφs : HasStrictFDerivAt φ (fderiv ℝ φ w0) w0 :=
    hφ.contDiffAt.hasStrictFDerivAt_fderiv (by norm_num)
  have hcomp : L.comp (fderiv ℝ φ w0) = ((ContinuousLinearEquiv.refl ℝ (Ed 2) : Ed 2 ≃L[ℝ] Ed 2) :
      Ed 2 →L[ℝ] Ed 2) := by
    ext1 v
    have := congrArg (fun f : Ed 2 →ₗ[ℝ] Ed 2 => f v) hg
    simpa [L] using this
  have hψ : HasStrictFDerivAt (L ∘ φ)
      ((ContinuousLinearEquiv.refl ℝ (Ed 2) : Ed 2 ≃L[ℝ] Ed 2) : Ed 2 →L[ℝ] Ed 2) w0 := by
    rw [← hcomp]; exact L.hasStrictFDerivAt.comp w0 hφs
  set e := hψ.toOpenPartialHomeomorph (L ∘ φ)
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 e.open_source w0 hψ.mem_toOpenPartialHomeomorph_source
  refine ⟨r, hr, fun a ha b hb hab => ?_⟩
  have := e.injOn (hrs ha) (hrs hb)
  exact this (by simp [e, hab])

end Inj

section Convex

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **A geodesic segment of `M` does not touch `∂M` in between** (Yi's strict convexity, in the
form of the standing hypothesis that `θ_q(y)` points strictly inward at every `q ∈ ∂M` for every
`y ∈ M \ {q}`). At a touching point `q` the directions toward the two ends are `η` and `-η`, and
both cannot be inward. -/
theorem yi_ray_not_mem_frontier {U M : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {N : Ed d → Ed d}
    (hin2 : ∀ q ∈ frontier M, ∀ y ∈ M, y ≠ q → 0 < ⟪N q, G q (metricInitCovector hG hR U q y)⟫)
    {p θ : Ed d} (hpM : p ∈ M) (hpU : p ∈ U) (hθ : metricHam G (p, θ) = 1 / 2) {T : ℝ}
    (hT : 0 < T) (hTθ : T • θ ∈ metricPolarDomain hG hR p U)
    (hTM : (metricFlow hG hR T (p, θ)).1 ∈ M) :
    ∀ t ∈ Ioo 0 T, (metricFlow hG hR t (p, θ)).1 ∉ frontier M := by
  intro t ht hq
  set q := (metricFlow hG hR t (p, θ)).1 with hq_def
  set η := (metricFlow hG hR t (p, θ)).2 with hη_def
  have hqη : ((q, η) : Phase d) = metricFlow hG hR t (p, θ) := rfl
  have hη : metricHam G (q, η) = 1 / 2 := by rw [hqη, metricFlow_ham]; exact hθ
  have hray := fun s (hs : s ∈ Ioc 0 T) => ray_mem hG hR hU hpU hθ hT hTθ hs
  have hqU : q ∈ U := (hray t ⟨ht.1, ht.2.le⟩).2.1
  have hqp : q ≠ p := (hray t ⟨ht.1, ht.2.le⟩).2.2
  -- forward: the ray from `(q, η)` reaches the far end
  have hfwd : ∀ s, metricFlow hG hR s (q, η) = metricFlow hG hR (s + t) (p, θ) := fun s => by
    rw [hqη, metricFlow_add]
  have hTt : 0 < T - t := by linarith [ht.2]
  have hdomF : (T - t) • η ∈ metricPolarDomain hG hR q U :=
    smul_mem_metricPolarDomain_of_flow hG hR hη hTt fun s hs => by
      rw [hfwd]; exact (hray (s + t) ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩).2.1
  have hyF : metricExp hG hR q ((T - t) • η) = (metricFlow hG hR T (p, θ)).1 := by
    rw [metricExp_smul_unit hG hR hη hTt, hfwd, sub_add_cancel]
  have hθF : metricInitCovector hG hR U q (metricFlow hG hR T (p, θ)).1 = η := by
    rw [← hyF]; exact metricInitCovector_ray hG hR hU hqU hη hTt hdomF
  -- backward: the ray from `(q, -η)` reaches `p`
  have hη' : metricHam G (q, -η) = 1 / 2 := by
    simpa [metricHam, map_neg, inner_neg_left, inner_neg_right] using hη
  have hbwd : ∀ s, metricFlow hG hR s (q, -η) = velFlip (metricFlow hG hR (t - s) (p, θ)) :=
    fun s => metricFlow_reverse hG hR t s (p, θ)
  have hdomB : t • (-η) ∈ metricPolarDomain hG hR q U :=
    smul_mem_metricPolarDomain_of_flow hG hR hη' ht.1 fun s hs => by
      rw [hbwd]
      simp only [velFlip]
      rcases hs.2.lt_or_eq with h1 | h1
      · exact (hray (t - s) ⟨by linarith, by linarith [ht.2, hs.1]⟩).2.1
      · rw [h1, sub_self, metricFlow_zero]; exact hpU
  have hyB : metricExp hG hR q (t • -η) = p := by
    rw [metricExp_smul_unit hG hR hη' ht.1, hbwd, sub_self, metricFlow_zero]; rfl
  have hθB : metricInitCovector hG hR U q p = -η := by
    rw [← hyB]; exact metricInitCovector_ray hG hR hU hqU hη' ht.1 hdomB
  -- the far end is not `q`
  have hyq : (metricFlow hG hR T (p, θ)).1 ≠ q := by
    intro e
    have h1 := metricPolarCalib_metricExp hG hR hU hpU hTθ
    have h2 := metricPolarCalib_metricExp hG hR hU hpU (hray t ⟨ht.1, ht.2.le⟩).1
    rw [metricExp_smul_unit hG hR hθ hT, metricNorm_smul _ _ hT.le, metricNorm_eq_one hθ,
      mul_one, e] at h1
    rw [metricExp_smul_unit hG hR hθ ht.1, metricNorm_smul _ _ ht.1.le, metricNorm_eq_one hθ,
      mul_one] at h2
    rw [h1] at h2
    linarith [ht.2]
  have ha := hin2 q hq _ hTM hyq
  rw [hθF] at ha
  have hb := hin2 q hq p hpM fun e => hqp e.symm
  rw [hθB, map_neg, inner_neg_right] at hb
  linarith

end Convex

section Dichotomy

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- **The chart is transverse to the matched ray**: `Dφ(w) v ∉ span {G2 ξ}` for `v ≠ 0`. -/
theorem yi_chart_transverse (hd : d = 3) {Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {N ξ : Ed d → Ed d}
    (hN : ∀ p ∈ Sig, ∀ u, ⟪N p, u⟫ = fderiv ℝ h p u) (hin : ∀ p ∈ Sig, 0 < ⟪N p, G2 p (ξ p)⟫)
    {φ : Ed 2 → Ed d} {V : Set (Ed 2)} (hφ : IsImmersedChartOn Sig φ V) {w : Ed 2} (hw : w ∈ V) :
    ∀ v, v ≠ 0 → fderiv ℝ φ w v ∉ Submodule.span ℝ {G2 (φ w) (ξ (φ w))} := by
  obtain ⟨hrange, -⟩ := yi_chart_range hd hh hh0 hhL hφ hw
  have hpS : φ w ∈ Sig := hφ.2.2.1 ⟨w, hw, rfl⟩
  intro v hv hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have hk : fderiv ℝ h (φ w) (fderiv ℝ φ w v) = 0 := by
    have : fderiv ℝ φ w v ∈ LinearMap.ker (fderiv ℝ h (φ w) : Ed d →ₗ[ℝ] ℝ) :=
      hrange ▸ ⟨v, rfl⟩
    simpa using this
  have h0 : ⟪N (φ w), fderiv ℝ φ w v⟫ = 0 := by rw [hN _ hpS]; exact hk
  rw [← hc, real_inner_smul_right] at h0
  have hc0 : c = 0 := by
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact h1
    · exact absurd h1 (hin _ hpS).ne'
  apply hv
  apply hφ.2.2.2 w hw
  rw [map_zero, ← hc, hc0, zero_smul]

/-- **Prop 3.1 along the matched ray from `φ w`, up to a fixed time `T`** (`yiChartDichotomy_at`
with the time given directly). -/
theorem yiChartDichotomy_upTo {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {M Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {x : Ed d} (hSU : Sig ⊆ U) (hx : x ∈ U)
    (hxM : x ∈ M) (hxS : x ∉ Sig) {N ξ : Ed d → Ed d}
    (hN : ∀ p ∈ Sig, ∀ u, ⟪N p, u⟫ = fderiv ℝ h p u)
    (hξ1 : ∀ p ∈ Sig, metricHam G2 (p, ξ p) = 1 / 2)
    (hmatch : ∀ p ∈ Sig, ∀ u, fderiv ℝ h p u = 0 →
      ⟪metricInitCovector hG1 hR U p x - ξ p, u⟫ = 0)
    (hin : ∀ p ∈ Sig, 0 < ⟪N p, G2 p (ξ p)⟫)
    {φ : Ed 2 → Ed d} {V : Set (Ed 2)} (hφ : IsImmersedChartOn Sig φ V)
    (hII : YiCondII hG1 hG2 hR U M φ V) {w : Ed 2} (hw : w ∈ V) {T : ℝ} (hT : 0 < T)
    (hTθ : T • ξ (φ w) ∈ metricPolarDomain hG2 hR (φ w) U)
    (hrayM : ∀ s ∈ Ioo 0 T, (metricFlow hG2 hR s (φ w, ξ (φ w))).1 ∈ M) :
    (∀ s ∈ Ioo 0 T, PosDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ (φ w)) x s)) ∨
      ∃ s1 ∈ Ioo 0 T,
        (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ (φ w)) x s1 v = 0) ∧
        (∀ s ∈ Ioo 0 s1, PosDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ (φ w)) x s)) ∧
        ∀ s ∈ Ioo s1 T, NegDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ξ (φ w)) x s) := by
  obtain ⟨-, -, hmatch', -⟩ := yi_chart_local_crit hG1 hR hd hh hh0 hhL hN hmatch hφ hw
  have htr0 := yi_chart_transverse hd hh hh0 hhL hN hin hφ hw
  have hφ' := hφ
  obtain ⟨hφc, -, hφV, -⟩ := hφ'
  set p := φ w
  have hpS : p ∈ Sig := hφV ⟨w, hw, rfl⟩
  have hpU := hSU hpS
  have hxp : x ≠ p := fun e => hxS (e ▸ hpS)
  have hunit := hξ1 p hpS
  have hyr : ∀ s ∈ Ioc 0 T, s • ξ p ∈ metricPolarDomain hG2 hR p U ∧
      (metricFlow hG2 hR s (p, ξ p)).1 ∈ U ∧ (metricFlow hG2 hR s (p, ξ p)).1 ≠ p :=
    fun s hs => ray_mem hG2 hR hU2 hpU hunit hT hTθ hs
  have hmatchR : ∀ u ∈ range (fderiv ℝ φ w),
      ⟪metricInitCovector hG1 hR U p x - ξ p, u⟫ = 0 := by
    rintro _ ⟨v, rfl⟩; exact hmatch' v
  have hcrit : ∀ s ∈ Ioc 0 T, ∀ v, fderiv ℝ (yiR hG1 hG2 hR U x
      (metricFlow hG2 hR s (p, ξ p)).1) p (fderiv ℝ φ w v) = 0 := by
    intro s hs v
    have h' := (yiR_critical_along_matchedRay hG1 hG2 hR hU1 hU2 hpU hx hxp
      hunit hmatchR hs.1 (hyr s hs).1).2 _ ⟨v, rfl⟩
    rwa [metricExp_smul_unit hG2 hR hunit hs.1] at h'
  have hφw := contDiff_shiftChart hφc w
  have hsemi : ∀ s ∈ Ioo 0 T,
      (∀ v, 0 ≤ yiQ hG1 hG2 hR U (shiftChart φ w) p (ξ p) x s v) ∨
        (∀ v, yiQ hG1 hG2 hR U (shiftChart φ w) p (ξ p) x s v ≤ 0) := by
    intro s hs
    have hy := hyr s ⟨hs.1, hs.2.le⟩
    have hH := fun v => chartHess_yiR_eq_yiQ hG1 hG2 hR hU1 hU2 hφw (shiftChart_zero φ w) hpU
      hx hxp hy.2.1 hy.2.2 v
    rcases hII w hw x hxM _ (hrayM s hs) hxp hy.2.2 (hcrit s ⟨hs.1, hs.2.le⟩) with h' | h'
    · exact Or.inl fun v => (hH v) ▸ h' v
    · exact Or.inr fun v => (hH v) ▸ h' v
  have htr : ∀ v, v ≠ 0 → fderiv ℝ (shiftChart φ w) 0 v ∉ Submodule.span ℝ {G2 p (ξ p)} := by
    intro v hv
    rw [fderiv_shiftChart_zero]
    exact htr0 v hv
  exact yi_prop31_focus_dichotomy hG1 hG2 hR hU2 hφw (shiftChart_zero φ w) hpU hunit hT hTθ
    htr hsemi

end Dichotomy

section Open

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- **Yi's Prop 3.2, steps (b)-(d), in an immersed chart: the focus set is open.** Let `x, y₀ ∈ M°`,
`ξ = yiXi .. x` and `τ = yiTau .. y₀ x`. If the matched ray from `φ w` focuses at `y₀` before
`τ(φ w)`, so does the matched ray from `φ w'` for every `w' ∈ V` near `w`. Hypotheses: Yi's standing
ones (equal boundary metrics `hbd`, strict convexity `hin1`, `hin2`, condition (ii) `hII`,
convexity of `M`), `h` of class `C²`. -/
theorem yi_chartFocus_open {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) (hMc : IsCompact M) (hMU : M ⊆ U)
    (hM2 : IsMetricConvexIn hG2 hR U M) (hcovI : IsImmersedChartCovered (frontier M))
    {h : Ed d → ℝ} (hh : ∀ p ∈ frontier M, ContDiffAt ℝ 2 h p)
    (hh0 : ∀ p ∈ frontier M, h p = 0) (hhL : ∀ p ∈ frontier M, fderiv ℝ h p ≠ 0)
    (hbd : ∀ p ∈ frontier M, ∀ u, fderiv ℝ h p u = 0 →
      ⟪(cometricEquiv hG1 p).symm u, u⟫ = ⟪(cometricEquiv hG2 p).symm u, u⟫)
    (hin1 : ∀ p ∈ frontier M, ∀ x ∈ M, x ≠ p →
      0 < ⟪yiN h p, G1 p (metricInitCovector hG1 hR U p x)⟫)
    (hin2 : ∀ p ∈ frontier M, ∀ y ∈ M, y ≠ p →
      0 < ⟪yiN h p, G2 p (metricInitCovector hG2 hR U p y)⟫)
    {x y0 : Ed d} (hx : x ∈ interior M) (hy0 : y0 ∈ interior M)
    {φ : Ed 2 → Ed d} {V : Set (Ed 2)} (hφ : IsImmersedChartOn (frontier M) φ V)
    (hII : YiCondII hG1 hG2 hR U M φ V) {w : Ed 2} (hw : w ∈ V)
    (hf : YiChartFocus hG1 hG2 hR U φ (yiXi G2 hG1 hR U h x) (yiTau hG1 hG2 hR U M h y0 x) x y0
      w) :
    ∃ W ∈ 𝓝 w, ∀ w' ∈ W ∩ V, YiChartFocus hG1 hG2 hR U φ (yiXi G2 hG1 hR U h x)
      (yiTau hG1 hG2 hR U M h y0 x) x y0 w' := by
  classical
  have hSM : frontier M ⊆ M := hMc.isClosed.frontier_subset
  have hSU : frontier M ⊆ U := hSM.trans hMU
  have hxU : x ∈ U := hMU (interior_subset hx)
  have hy0U : y0 ∈ U := hMU (interior_subset hy0)
  have hxS : x ∉ frontier M := fun h' => h'.2 hx
  have hyS : y0 ∉ frontier M := fun h' => h'.2 hy0
  have hin1x : ∀ p ∈ frontier M, 0 < ⟪yiN h p, G1 p (metricInitCovector hG1 hR U p x)⟫ :=
    fun p hp => hin1 p hp x (interior_subset hx) fun e => hxS (e ▸ hp)
  have hin2y : ∀ p ∈ frontier M, 0 < ⟪yiN h p, G2 p (metricInitCovector hG2 hR U p y0)⟫ :=
    fun p hp => hin2 p hp y0 (interior_subset hy0) fun e => hyS (e ▸ hp)
  have hD := yiSigmaDataCrit_of hG1 hG2 hR hU1 hU2 hd hM2 hcovI hh hh0 hhL hSU hSM hMU hxU hxS
    hy0 hyS hbd hin1x hin2y
  set ξ := yiXi G2 hG1 hR U h x with hξ_def
  set τ := yiTau hG1 hG2 hR U M h y0 x with hτ_def
  have hφ' := hφ
  obtain ⟨hφc, hVo, hφV, hinjD⟩ := hφ'
  have hpS : ∀ w' ∈ V, φ w' ∈ frontier M := fun w' hw' => hφV ⟨w', hw', rfl⟩
  have hpU : ∀ w' ∈ V, φ w' ∈ U := fun w' hw' => hSU (hpS w' hw')
  have hxp : ∀ w' ∈ V, x ≠ φ w' := fun w' hw' e => hxS (e ▸ hpS w' hw')
  have hyp : ∀ w' ∈ V, y0 ≠ φ w' := fun w' hw' e => hyS (e ▸ hpS w' hw')
  set θ : Ed 2 → Ed d := fun w' => ξ (φ w') with hθ_def
  have hunit : ∀ w' ∈ V, metricHam G2 (φ w', θ w') = 1 / 2 := fun w' hw' => hD.hξ1 _ (hpS w' hw')
  have hloc := fun {w'} (hw' : w' ∈ V) =>
    yi_chart_local_crit hG1 hR hd hh hh0 hhL hD.hN hD.hmatch hφ hw'
  have htr := fun {w'} (hw' : w' ∈ V) => yi_chart_transverse hd hh hh0 hhL hD.hN hD.hin hφ hw'
  have hθC : ∀ w' ∈ V, ContDiffAt ℝ 1 θ w' := by
    intro w' hw'
    have hp := hpS w' hw'
    have hQ := (matchedCovector_spec hG1 hG2 (yiN_ne_zero (hhL _ hp))
      (fun u hu => hbd _ hp u (by rw [← inner_yiN]; exact hu))
      (metricHam_metricInitCovector hG1 hR hU1 (hpU w' hw') hxU (hxp w' hw')) (hin1x _ hp)).1
    exact contDiffAt_yiXi_comp hG1 hG2 hR hU1 hφc (hpU w' hw') hxU (hxp w' hw') (hh _ hp)
      (yiN_ne_zero (hhL _ hp)) hQ
  -- the focus at `w`
  obtain ⟨s1, hs1, hfoc, hreach⟩ := hf
  have hcz0 := yi_prop32_criticalZero_of_focus hG1 hG2 hR hU1 hU2 hφc (hpU w hw) hxU (hxp w hw)
    (hunit w hw) (hloc hw).2.2.1 hs1.1 (hD.hdom _ (hpS w hw) s1 hs1) hfoc
  rw [hreach] at hcz0
  have hlag := (yi_chart_criticalZero_iff hG1 hG2 hR hU1 hU2 hd hh hh0 hhL hSU hxU hy0U hxS hyS hφ
    hw).1 hcz0
  obtain ⟨hT0pos, -, hT0dom, hT0M⟩ := yiTau_spec hG1 hG2 hR (yiTau_exists_of_crit hG1 hG2 hR hU1
    hU2 hd hM2 hcovI hh hh0 hhL hSU hxU hxS hy0 hMU hyS (hpS w hw) (hSM (hpS w hw))
    (hbd _ (hpS w hw)) (hin1x _ (hpS w hw)) (hin2y _ (hpS w hw)) hlag)
  -- a time `b ∈ (s₁, τ)` with the ray at `b` in `M°`
  have hcont : Continuous (fun s : ℝ => (metricFlow hG2 hR s (φ w, θ w)).1) :=
    (contDiff_metricFlow_fst hG2 hR 0).continuous.comp (continuous_const.prodMk continuous_id)
  have hev1 : ∀ᶠ s in 𝓝 s1, (metricFlow hG2 hR s (φ w, θ w)).1 ∈ interior M :=
    hcont.continuousAt.eventually_mem (isOpen_interior.mem_nhds (by
      change (metricFlow hG2 hR s1 (φ w, ξ (φ w))).1 ∈ interior M
      rw [hreach]; exact hy0))
  obtain ⟨ε, hε, hεM⟩ := Metric.eventually_nhds_iff.1 hev1
  set b := min (s1 + ε / 2) ((s1 + τ (φ w)) / 2) with hb_def
  have hs1b : s1 < b := lt_min (by linarith) (by linarith [hs1.2])
  have hbT : b < τ (φ w) := min_lt_of_right_lt (by linarith [hs1.2])
  have hb0 : 0 < b := hs1.1.trans hs1b
  have hbM : (metricFlow hG2 hR b (φ w, θ w)).1 ∈ interior M := hεM (by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_left (s1 + ε / 2) ((s1 + τ (φ w)) / 2)])
  have hbdom : b • θ w ∈ metricPolarDomain hG2 hR (φ w) U :=
    (ray_mem hG2 hR hU2 (hpU w hw) (hunit w hw) hT0pos hT0dom ⟨hb0, hbT.le⟩).1
  set c := (s1 + b) / 2 with hc_def
  have hc0 : 0 < c := by linarith [hs1.1]
  have hcb : c < b := by linarith
  -- the dichotomy at `w` up to `b`: negative definite at `c`
  have hDw := yiChartDichotomy_upTo hG1 hG2 hR hU1 hU2 hd hh hh0 hhL hSU hxU (interior_subset hx)
    hxS hD.hN hD.hξ1 hD.hmatch hD.hin hφ hII hw hb0 hbdom
    (fun s hs => hT0M s ⟨hs.1, hs.2.trans hbT⟩)
  have hs1u : ∀ s0, (∀ s ∈ Ioo 0 s0, PosDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (θ w) x s)) →
      (∀ s ∈ Ioo s0 b, NegDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (θ w) x s)) → s1 = s0 :=
    fun s0 hpos hneg => focus_time_unique ⟨hpos, hneg⟩ ⟨hs1.1, hs1b⟩ hfoc
  have hNeg : NegDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (θ w) x c) := by
    rcases hDw with hpd | ⟨s1', -, -, hpos', hneg'⟩
    · exfalso
      obtain ⟨v, hv⟩ := exists_ne (0 : Ed 2)
      have := hpd s1 ⟨hs1.1, hs1b⟩ v hv
      rw [hfoc v hv] at this
      exact lt_irrefl _ this
    · have := hs1u s1' hpos' hneg'
      exact hneg' c ⟨by rw [← this]; linarith, hcb⟩
  have htrw : yiTrace hG1 hG2 hR U φ θ x (c, w) < 0 := by
    have : ∑ i : Fin 2, yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (θ w) x c (yiBasis i) <
        ∑ _i : Fin 2, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hNeg _ (yiBasis_ne_zero i)
    simpa [yiTrace] using this
  -- continuity in the base point
  have hFc : ∀ s : ℝ, ContinuousAt
      (fun z : Ed 2 × ℝ => (metricFlow hG2 hR z.2 (φ z.1, θ z.1)).1) (w, s) := by
    intro s
    have hθc : ContinuousAt (fun z : Ed 2 × ℝ => θ z.1) (w, s) :=
      ContinuousAt.comp (g := θ) (f := Prod.fst) (x := (w, s)) (hθC w hw).continuousAt
        continuousAt_fst
    have hφz : ContinuousAt (fun z : Ed 2 × ℝ => φ z.1) (w, s) :=
      ContinuousAt.comp (g := φ) (f := Prod.fst) (x := (w, s)) hφc.continuous.continuousAt
        continuousAt_fst
    have hin : ContinuousAt (fun z : Ed 2 × ℝ => ((φ z.1, θ z.1), z.2)) (w, s) :=
      (hφz.prodMk hθc).prodMk continuousAt_snd
    exact ContinuousAt.comp (g := fun q : Phase d × ℝ => (metricFlow hG2 hR q.2 q.1).1)
      (f := fun z : Ed 2 × ℝ => ((φ z.1, θ z.1), z.2)) (x := (w, s))
      (contDiff_metricFlow_fst hG2 hR 0).continuous.continuousAt hin
  have he2 : ∀ᶠ w' in 𝓝 w, ∀ s ∈ Icc 0 b, (metricFlow hG2 hR s (φ w', θ w')).1 ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hmem : (metricFlow hG2 hR s (φ w, θ w)).1 ∈ U := by
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0, metricFlow_zero]; exact hpU w hw
      · exact (ray_mem hG2 hR hU2 (hpU w hw) (hunit w hw) hT0pos hT0dom
          ⟨h0, hs.2.trans hbT.le⟩).2.1
    exact (hFc s).eventually_mem (hU2.isOpen.mem_nhds hmem)
  have he3 : ∀ᶠ w' in 𝓝 w, (metricFlow hG2 hR b (φ w', θ w')).1 ∈ interior M := by
    have hcb' : ContinuousAt (fun w' : Ed 2 => (metricFlow hG2 hR b (φ w', θ w')).1) w :=
      ContinuousAt.comp (g := fun z : Ed 2 × ℝ => (metricFlow hG2 hR z.2 (φ z.1, θ z.1)).1)
        (f := fun w' : Ed 2 => (w', b)) (x := w) (hFc b)
        (continuousAt_id.prodMk continuousAt_const)
    exact hcb'.eventually_mem (isOpen_interior.mem_nhds hbM)
  have he4 : ∀ᶠ w' in 𝓝 w, yiTrace hG1 hG2 hR U φ θ x (c, w') < 0 := by
    have hT := contDiffAt_yiTrace_of_C1 hG1 hG2 hR hU1 hU2 hφc (hθC w hw) (hunit w hw) (hpU w hw)
      hc0 hcb hbdom hxU (hxp w hw)
    have hcc : ContinuousAt (fun w' : Ed 2 => yiTrace hG1 hG2 hR U φ θ x (c, w')) w :=
      ContinuousAt.comp (g := yiTrace hG1 hG2 hR U φ θ x) (f := fun w' : Ed 2 => (c, w')) (x := w)
        hT.continuousAt (continuousAt_const.prodMk continuousAt_id)
    exact hcc.eventually (gt_mem_nhds htrw)
  obtain ⟨r0, hr0, hinj0⟩ := exists_injOn_of_injective_fderiv hφc (hinjD w hw)
  have he1 : ∀ᶠ w' in 𝓝 w, w' ∈ V := hVo.mem_nhds hw
  obtain ⟨ε1, hε1, hball1⟩ := Metric.eventually_nhds_iff_ball.1
    ((he1.and he2).and (he3.and he4))
  set r := min ε1 r0 with hr_def
  have hr : 0 < r := lt_min hε1 hr0
  set B := ball w r with hB_def
  have hBf : ∀ w' ∈ B, (w' ∈ V ∧ ∀ s ∈ Icc 0 b, (metricFlow hG2 hR s (φ w', θ w')).1 ∈ U) ∧
      (metricFlow hG2 hR b (φ w', θ w')).1 ∈ interior M ∧
      yiTrace hG1 hG2 hR U φ θ x (c, w') < 0 :=
    fun w' hw' => hball1 w' (ball_subset_ball (min_le_left _ _) hw')
  have hBV : ∀ w' ∈ B, w' ∈ V := fun w' hw' => (hBf w' hw').1.1
  have hBdom : ∀ w' ∈ B, b • θ w' ∈ metricPolarDomain hG2 hR (φ w') U := fun w' hw' =>
    smul_mem_metricPolarDomain_of_flow hG2 hR (hunit w' (hBV w' hw')) hb0 (hBf w' hw').1.2
  have hBM : ∀ w' ∈ B, ∀ s ∈ Ioc 0 b, (metricFlow hG2 hR s (φ w', θ w')).1 ∈ M := by
    intro w' hw' s hs
    have hu := hunit w' (hBV w' hw')
    have h' := hM2 (φ w') (hSM (hpS w' (hBV w' hw'))) (b • θ w') (hBdom w' hw')
      (by rw [metricExp_smul_unit hG2 hR hu hb0]; exact interior_subset (hBf w' hw').2.1)
      (s / b) ⟨div_pos hs.1 hb0, (div_le_one hb0).2 hs.2⟩
    rwa [smul_smul, div_mul_cancel₀ _ hb0.ne', metricExp_smul_unit hG2 hR hu hs.1] at h'
  -- every `w' ∈ B` has a focus time in `(0, b)`
  have hfocB : ∀ w' ∈ B, ∃ s ∈ Ioo 0 b, ∀ v, v ≠ 0 →
      yiQ hG1 hG2 hR U (shiftChart φ w') (φ w') (θ w') x s v = 0 := by
    intro w' hw'
    rcases yiChartDichotomy_upTo hG1 hG2 hR hU1 hU2 hd hh hh0 hhL hSU hxU (interior_subset hx)
      hxS hD.hN hD.hξ1 hD.hmatch hD.hin hφ hII (hBV w' hw') hb0 (hBdom w' hw')
      (fun s hs => hBM w' hw' s ⟨hs.1, hs.2.le⟩) with hpd | ⟨s', hs', hfoc', -⟩
    · exfalso
      have hpos : 0 < yiTrace hG1 hG2 hR U φ θ x (c, w') := by
        have : ∑ _i : Fin 2, (0 : ℝ) <
            ∑ i : Fin 2, yiQ hG1 hG2 hR U (shiftChart φ w') (φ w') (θ w') x c (yiBasis i) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
            hpd c ⟨hc0, hcb⟩ _ (yiBasis_ne_zero i)
        simpa [yiTrace] using this
      linarith [(hBf w' hw').2.2]
    · exact ⟨s', hs', hfoc'⟩
  set sstar : Ed 2 → ℝ := fun w' => if hs : ∃ s ∈ Ioo 0 b, ∀ v, v ≠ 0 →
      yiQ hG1 hG2 hR U (shiftChart φ w') (φ w') (θ w') x s v = 0 then hs.choose else 0
    with hsstar_def
  have hsstar : ∀ w' ∈ B, sstar w' ∈ Ioo 0 b ∧ ∀ v, v ≠ 0 →
      yiQ hG1 hG2 hR U (shiftChart φ w') (φ w') (θ w') x (sstar w') v = 0 := by
    intro w' hw'
    have hex := hfocB w' hw'
    simp only [sstar, hex, ↓reduceDIte]
    exact hex.choose_spec
  have hwB : w ∈ B := mem_ball_self hr
  have hsw : sstar w = s1 := by
    rcases hDw with hpd | ⟨s1', -, -, hpos', hneg'⟩
    · exfalso
      obtain ⟨v, hv⟩ := exists_ne (0 : Ed 2)
      have := hpd s1 ⟨hs1.1, hs1b⟩ v hv
      rw [hfoc v hv] at this
      exact lt_irrefl _ this
    · rw [focus_time_unique ⟨hpos', hneg'⟩ (hsstar w hwB).1 (hsstar w hwB).2,
        ← hs1u s1' hpos' hneg']
  have hsdom : ∀ w' ∈ B, sstar w' • θ w' ∈ metricPolarDomain hG2 hR (φ w') U := fun w' hw' =>
    (ray_mem hG2 hR hU2 (hpU w' (hBV w' hw')) (hunit w' (hBV w' hw')) hb0 (hBdom w' hw')
      ⟨(hsstar w' hw').1.1, (hsstar w' hw').1.2.le⟩).1
  have hfocB0 : ∀ w' ∈ B, ∀ v,
      yiQ hG1 hG2 hR U (shiftChart φ w') (φ w') (θ w') x (sstar w') v = 0 := by
    intro w' hw' v
    by_cases hv : v = 0
    · subst hv; simp [yiQ, chartHess]
    · exact (hsstar w' hw').2 v hv
  -- steps (b)-(d): the focus map is locally constant on `B`
  have hconst := yi_prop32_focus_locallyConstant hG2 hR (S := frontier M) (V := B) isOpen_ball
    (φ := φ) (ξ := θ) (sstar := sstar)
    (ψ := fun w' => metricPolarCalib hG1 hR U (φ w') x)
    (hinj0.mono (ball_subset_ball (min_le_right _ _))) (fun w' hw' => hpS w' (hBV w' hw'))
    (fun w' _ => hφc.differentiable (by norm_num) w')
    (fun w' hw' => (hθC w' (hBV w' hw')).differentiableAt (by norm_num))
    (fun w' hw' => hunit w' (hBV w' hw'))
    (fun w' hw' => by
      have hm := (ray_mem hG2 hR hU2 (hpU w' (hBV w' hw')) (hunit w' (hBV w' hw')) hb0
        (hBdom w' hw') ⟨(hsstar w' hw').1.1, (hsstar w' hw').1.2.le⟩).2.1
      exact mem_closedBall_zero_iff.1 (hU2.subset_ball hm))
    (fun w' hw' => (hsstar w' hw').1.1)
    (fun w' hw' => yi_ray_not_mem_frontier hG2 hR hU2 (N := yiN h) hin2
      (hSM (hpS w' (hBV w' hw'))) (hpU w' (hBV w' hw')) (hunit w' (hBV w' hw'))
      (hsstar w' hw').1.1 (hsdom w' hw')
      (hBM w' hw' _ ⟨(hsstar w' hw').1.1, (hsstar w' hw').1.2.le⟩))
    (fun w' hw' => by
      have hb' : sstar w' < (sstar w' + b) / 2 := by linarith [(hsstar w' hw').1.2]
      refine yi_prop32_focusTime_contDiffAt_of_C1 hG1 hG2 hR hU1 hU2 hφc (hθC w' (hBV w' hw')) hxU
        (hxp w' (hBV w' hw')) (τ := fun _ => b) hb' ?_
      filter_upwards [isOpen_ball.mem_nhds hw'] with w'' hw''
      exact ⟨hunit w'' (hBV w'' hw''), hpU w'' (hBV w'' hw''),
        by linarith [(hsstar w' hw').1.2], hBdom w'' hw'', htr (hBV w'' hw''),
        (hsstar w'' hw'').1, (hsstar w'' hw'').2⟩)
    (fun w' hw' => (contDiffAt_polarCalib_comp hG1 hR hU1 hφc (hpU w' (hBV w' hw')) hxU
      (hxp w' (hBV w' hw'))).of_le (by norm_num))
    (fun w0 hw0 => yi_prop32_dZ_zero hG1 hG2 hR hU1 hU2 hφc
      ((hθC w0 (hBV w0 hw0)).differentiableAt (by norm_num)) (hpU w0 (hBV w0 hw0)) hxU
      (hxp w0 (hBV w0 hw0))
      (by filter_upwards [isOpen_ball.mem_nhds hw0] with w'' hw'' using hunit w'' (hBV w'' hw''))
      (by filter_upwards [isOpen_ball.mem_nhds hw0] with w'' hw'' using (hloc (hBV w'' hw'')).2.2.1)
      (hsstar w0 hw0).1.1 (hsdom w0 hw0) (hfocB0 w0 hw0) (hloc (hBV w0 hw0)).2.2.2
      (hD.hin _ (hpS w0 (hBV w0 hw0))))
  have hYw : yiRayFam hG2 hR φ θ (sstar w, w) = y0 := by
    change (metricFlow hG2 hR (sstar w) (φ w, ξ (φ w))).1 = y0
    rw [hsw]; exact hreach
  refine ⟨{w' | w' ∈ B ∧ yiRayFam hG2 hR φ θ (sstar w', w') = y0}, ?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hwB, hconst.2 w hwB] with w' h1 h2
    exact ⟨h1, h2.trans hYw⟩
  rintro w' ⟨⟨hw'B, hY⟩, hw'V⟩
  have hY' : (metricFlow hG2 hR (sstar w') (φ w', ξ (φ w'))).1 = y0 := hY
  have hcz := yi_prop32_criticalZero_of_focus hG1 hG2 hR hU1 hU2 hφc (hpU w' hw'V) hxU
    (hxp w' hw'V) (hunit w' hw'V) (hloc hw'V).2.2.1 (hsstar w' hw'B).1.1 (hsdom w' hw'B)
    (hsstar w' hw'B).2
  rw [hY'] at hcz
  have hlag' := (yi_chart_criticalZero_iff hG1 hG2 hR hU1 hU2 hd hh hh0 hhL hSU hxU hy0U hxS hyS
    hφ hw'V).1 hcz
  obtain ⟨-, hlt, -, -⟩ := yiTau_spec hG1 hG2 hR (yiTau_exists_of_crit hG1 hG2 hR hU1
    hU2 hd hM2 hcovI hh hh0 hhL hSU hxU hxS hy0 hMU hyS (hpS w' hw'V) (hSM (hpS w' hw'V))
    (hbd _ (hpS w' hw'V)) (hin1x _ (hpS w' hw'V)) (hin2y _ (hpS w' hw'V)) hlag')
  have hd2 : metricPolarCalib hG2 hR U (φ w') y0 = sstar w' := by
    have hu := hunit w' hw'V
    have hpos := (hsstar w' hw'B).1.1
    rw [← hY', ← metricExp_smul_unit hG2 hR hu hpos,
      metricPolarCalib_metricExp hG2 hR hU2 (hpU w' hw'V) (hsdom w' hw'B),
      metricNorm_smul _ _ hpos.le, metricNorm_eq_one hu, mul_one]
  refine ⟨sstar w', ⟨(hsstar w' hw'B).1.1, ?_⟩, (hsstar w' hw'B).2, hY'⟩
  rw [← hd2]; exact hlt

end Open

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
