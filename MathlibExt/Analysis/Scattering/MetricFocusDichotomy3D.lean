/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricHessianStrict3D
public import MathlibExt.Analysis.Scattering.MetricHessianUniform3D
public import MathlibExt.Analysis.Calculus.FocusTimeDichotomy

/-!
# Yi's Proposition 3.1 for the distance functions (BR3, rung T2c)

Two simple cometrics `G1`, `G2` on one open `U`. A `C³` chart `φ : ℝ^m → ℝ^d` with `φ 0 = p`
(in Yi: a parametrization of the boundary `Σ` near `p`, `m = 2`), a fixed point `x ∈ U \ {p}`,
and the unit `G2`-geodesic `y(s)` from `(p, θ)`, defined in `U` up to time `τ`. Put

`yiQ s v = D²[w ↦ r2_{φ w}(y s)](0)(v, v) − D²[w ↦ r1_{φ w}(x)](0)(v, v)`,

the chart Hessian at `p` of Yi's `R(x, y(s), ·) = d2(y(s), ·) − d1(x, ·)` (with `d_i(z, p') = r_i`
the polar radius of `G_i` from `p'`). If the chart is transverse to the ray
(`Dφ(0) v ∉ span {G2 p θ}` for `v ≠ 0`) and `yiQ s` is semidefinite for each `s` (Yi's condition
(ii) along the ray), then `yi_prop31_focus_dichotomy`: either `yiQ s` is positive definite on all of
`(0, τ)`, or there is one focus time `s*` where it vanishes, positive definite before and negative
definite after.

Inputs: Lemma 3.2 with strictness (`hasDerivAt_hessian_metricPolarCalib_neg`), Lemma 3.1 uniform
over the unit sphere of directions (`exists_uniform_bound_hessian_sub_metricPolarCalib`), and the
abstract dichotomy (`FocusTime.focus_dichotomy`). This is a machine check of Yi's Prop 3.1 under
Yi's condition; it does not show that any metric satisfies the condition. The chart Hessian equals
Yi's `Hess_Σ` at a critical point of `R|_Σ`; that identification is not part of this file.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open EikonalHessian MathlibExt.Analysis.Calculus.FocusTime

variable {d m : ℕ}

/-! ## Second derivatives along lines -/

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first derivative of `b ↦ h (b • v)`. -/
lemma hasDerivAt_comp_smul {h : E → ℝ} {v : E} {b : ℝ} (hh : DifferentiableAt ℝ h (b • v)) :
    HasDerivAt (fun b' => h (b' • v)) (fderiv ℝ h (b • v) v) b := by
  have hl : HasDerivAt (fun b' : ℝ => b' • v) v b := by
    simpa using (hasDerivAt_id b).smul_const v
  exact hh.hasFDerivAt.comp_hasDerivAt b hl

/-- The second derivative of `b ↦ h (b • v)` at `0` is `D²h(0)(v, v)`. -/
lemma deriv2_comp_smul {h : E → ℝ} (hh : ContDiffAt ℝ 2 h 0) (v : E) :
    deriv (deriv fun b : ℝ => h (b • v)) 0 = fderiv ℝ (fderiv ℝ h) 0 v v := by
  have hev : ∀ᶠ b in 𝓝 (0 : ℝ), DifferentiableAt ℝ h (b • v) := by
    have h1 : ∀ᶠ w in 𝓝 (0 : E), DifferentiableAt ℝ h w :=
      (hh.eventually (by simp)).mono fun w (hw : ContDiffAt ℝ 2 h w) =>
        hw.differentiableAt (by norm_num)
    exact eventually_comp_of_continuous (g := fun b : ℝ => b • v) (by fun_prop) (by simp) h1
  have hd : deriv (fun b : ℝ => h (b • v)) =ᶠ[𝓝 0] fun b : ℝ => fderiv ℝ h (b • v) v := by
    filter_upwards [hev] with b hb using (hasDerivAt_comp_smul hb).deriv
  rw [hd.deriv_eq]
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) 0 := hh.fderiv_right (m := 1) (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) 0) ((0 : ℝ) • v) := by
    rw [zero_smul]; exact (h1.differentiableAt one_ne_zero).hasFDerivAt
  have hl : HasDerivAt (fun b' : ℝ => b' • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h3 : HasDerivAt (fun b : ℝ => fderiv ℝ h (b • v)) (fderiv ℝ (fderiv ℝ h) 0 v) 0 :=
    hD.comp_hasDerivAt (0 : ℝ) hl
  have h4 : HasDerivAt (fun b : ℝ => fderiv ℝ h (b • v) v) (fderiv ℝ (fderiv ℝ h) 0 v v) 0 := by
    have h5 := HasDerivAt.clm_apply (c := fun b : ℝ => fderiv ℝ h (b • v)) (u := fun _ : ℝ => v)
      h3 (hasDerivAt_const (0 : ℝ) v)
    simpa using h5
  exact h4.deriv

end Line

/-! ## The chart Hessian of the polar radius -/

section ChartHess

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The chart Hessian at `0` of `w ↦ r_{φ w}(z)`, the polar radius from the moving base point
`φ w`, evaluated on `(v, v)`. -/
noncomputable def chartHess (U : Set (Ed d)) (φ : Ed m → Ed d) (z : Ed d) (v : Ed m) : ℝ :=
  fderiv ℝ (fderiv ℝ (fun w => metricPolarCalib hG hR U (φ w) z)) 0 v v

lemma chartHess_smul (U : Set (Ed d)) (φ : Ed m → Ed d) (z : Ed d) (c : ℝ) (v : Ed m) :
    chartHess hG hR U φ z (c • v) = c ^ 2 * chartHess hG hR U φ z v := by
  simp only [chartHess, map_smul, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply]
  ring

/-- `w ↦ r_{φ w}(z)` is `C³` at `0` when `φ 0 ∈ U`, `z ∈ U`, `z ≠ φ 0`. -/
lemma contDiffAt_chartRadius {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {φ : Ed m → Ed d}
    (hφ : ContDiff ℝ 3 φ) {z : Ed d} (hφ0 : φ 0 ∈ U) (hz : z ∈ U) (hne : z ≠ φ 0) :
    ContDiffAt ℝ 3 (fun w => metricPolarCalib hG hR U (φ w) z) 0 := by
  obtain ⟨ξ, hξ, hξe⟩ := (hU.bijOn (φ 0) hφ0).surjOn ⟨hz, hne⟩
  have h := contDiffAt_metricPolarCalib_joint hG hR hU hφ0 hξ 3 (by norm_num)
  rw [hξe] at h
  have hin : ContDiffAt ℝ 3 (fun w : Ed m => (φ w, z)) 0 := hφ.contDiffAt.prodMk contDiffAt_const
  exact ContDiffAt.comp (g := fun y : Ed d × Ed d => metricPolarCalib hG hR U y.1 y.2)
    (f := fun w : Ed m => (φ w, z)) 0 h hin

/-- The parameter Hessian of `polarFamily` along the line `a ↦ φ (a • v)` is the chart Hessian. -/
lemma da_da_polarFamily_eq_chartHess {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ) {z : Ed d} (hφ0 : φ 0 ∈ U) (hz : z ∈ U)
    (hne : z ≠ φ 0) (v : Ed m) :
    da (da (polarFamily hG hR U (fun a => φ (a • v)))) (z, 0) = chartHess hG hR U φ z v := by
  have hq : ContDiff ℝ 3 (fun a : ℝ => φ (a • v)) := hφ.comp (contDiff_id.smul contDiff_const)
  have hq0 : (fun a : ℝ => φ (a • v)) 0 ∈ U := by simpa using hφ0
  have hF := contDiffAt_polarFamily hG hR hU hq hq0 hz (by simpa using hne)
  rw [da_da_eq_deriv (hF.of_le (by norm_num))]
  exact deriv2_comp_smul ((contDiffAt_chartRadius hG hR hU hφ hφ0 hz hne).of_le (by norm_num)) v

/-- The velocity of the line `a ↦ φ (a • v)` at `0`. -/
lemma deriv_comp_smul_zero {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ) (v : Ed m) :
    deriv (fun a : ℝ => φ (a • v)) 0 = fderiv ℝ φ 0 v := by
  have hl : HasDerivAt (fun b' : ℝ => b' • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hD : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • v) := by
    rw [zero_smul]; exact (hφ.differentiable (by norm_num) 0).hasFDerivAt
  exact (hD.comp_hasDerivAt (0 : ℝ) hl).deriv

/-- **Cauchy–Schwarz for the leading coefficient.** For a unit covector `θ` and a vector `u` off
the line of `G p θ`, `|u|²_g − ⟨θ, u⟩² > 0`. -/
lemma lead_pos {p θ u : Ed d} (hθ : metricHam G (p, θ) = 1 / 2)
    (hu : u ∉ Submodule.span ℝ {G p θ}) :
    0 < ⟪(cometricEquiv hG p).symm u, u⟫ - ⟪θ, u⟫ ^ 2 := by
  set gu := (cometricEquiv hG p).symm u
  have hGgu : G p gu = u := by
    rw [← coe_cometricEquiv hG p]; exact (cometricEquiv hG p).apply_symm_apply u
  have hθ1 : ⟪θ, G p θ⟫ = 1 := by simp only [metricHam] at hθ; linarith
  set c := ⟪θ, u⟫
  set w := gu - c • θ
  have hw : w ≠ 0 := by
    intro h0
    apply hu
    have : u = c • G p θ := by
      have h1 : G p w = 0 := by rw [h0, map_zero]
      simp only [w, map_sub, map_smul, hGgu] at h1
      exact sub_eq_zero.1 h1
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hpos := hG.pos p w hw
  have hGw : G p w = u - c • G p θ := by simp only [w, map_sub, map_smul, hGgu]
  rw [hGw] at hpos
  have h1 : ⟪gu, G p θ⟫ = c := by rw [← hG.symm, hGgu, real_inner_comm]
  simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    h1, hθ1] at hpos
  have h2 : ⟪θ, u⟫ = c := rfl
  rw [h2] at hpos
  nlinarith

end ChartHess

/-! ## Yi's Proposition 3.1 for the distance functions -/

section Prop31

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- Points of the ray `s ↦ x(s)` from a unit datum, for `s ∈ (0, τ]`, when `τ θ` is in the
punctured domain: `s θ` is in the domain, and `x(s) ∈ U \ {p}`. -/
lemma ray_mem {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {p θ : Ed d} (hp : p ∈ U)
    (hθ : metricHam G (p, θ) = 1 / 2) {τ : ℝ} (hτ : 0 < τ)
    (hτθ : τ • θ ∈ metricPolarDomain hG hR p U) {s : ℝ} (hs : s ∈ Ioc 0 τ) :
    s • θ ∈ metricPolarDomain hG hR p U ∧ (metricFlow hG hR s (p, θ)).1 ∈ U ∧
      (metricFlow hG hR s (p, θ)).1 ≠ p := by
  have hsθ : s • θ ∈ metricPolarDomain hG hR p U := by
    have h := smul_mem_metricPolarDomain hG hR hτθ (r := s / τ)
      ⟨div_pos hs.1 hτ, (div_le_one hτ).2 hs.2⟩
    rwa [smul_smul, div_mul_cancel₀ _ hτ.ne'] at h
  have hexp : metricExp hG hR p (s • θ) = (metricFlow hG hR s (p, θ)).1 := by
    rw [metricExp_smul hG hR p θ hs.1, metricNorm_eq_one hθ, metricDir_eq_self hθ, mul_one]
  have h := (hU.bijOn p hp).mapsTo hsθ
  rw [hexp] at h
  exact ⟨hsθ, h.1, h.2⟩

end Prop31

section Prop31Two

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- **Yi's boundary Hessian along the matched ray, in the chart `φ`**:
`D²[w ↦ r2_{φ w}(y s) − r1_{φ w}(x)](0)(v, v)`, with `y s` the `G2`-geodesic from `(p, θ)`. -/
noncomputable def yiQ (U : Set (Ed d)) (φ : Ed m → Ed d) (p θ x : Ed d) (s : ℝ) (v : Ed m) : ℝ :=
  chartHess hG2 hR U φ (metricFlow hG2 hR s (p, θ)).1 v - chartHess hG1 hR U φ x v

/-- **Yi, Proposition 3.1, for the distance functions.** Under Yi's condition (ii) along the ray
(`hsemi`), the chart Hessian `yiQ s` of `R(x, y(s), ·)` at `p` is either positive definite on all
of `(0, τ)`, or vanishes at one focus time `s*`, positive definite before and negative definite
after. Needs: `G2` simple on `U`, the `G2`-ray from `(p, θ)` defined in `U` up to `τ`, and the
chart transverse to the ray. The `G1` term is constant in `s`, so no hypothesis on `G1` or `x` is
used (in Yi, `x ∈ M \ {p}` makes it the Hessian of `d1(x, ·)`). -/
theorem yi_prop31_focus_dichotomy {U : Set (Ed d)}
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ) {p θ x : Ed d}
    (hp : φ 0 = p) (hpU : p ∈ U) (hθ : metricHam G2 (p, θ) = 1 / 2) {τ : ℝ} (hτ : 0 < τ)
    (hτθ : τ • θ ∈ metricPolarDomain hG2 hR p U)
    (htr : ∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p θ})
    (hsemi : ∀ s ∈ Ioo 0 τ, (∀ v, 0 ≤ yiQ hG1 hG2 hR U φ p θ x s v) ∨
      (∀ v, yiQ hG1 hG2 hR U φ p θ x s v ≤ 0)) :
    (∀ s ∈ Ioo 0 τ, PosDef (yiQ hG1 hG2 hR U φ p θ x s)) ∨
      ∃ s₀ ∈ Ioo 0 τ, (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U φ p θ x s₀ v = 0) ∧
        (∀ s ∈ Ioo 0 s₀, PosDef (yiQ hG1 hG2 hR U φ p θ x s)) ∧
        ∀ s ∈ Ioo s₀ τ, NegDef (yiQ hG1 hG2 hR U φ p θ x s) := by
  set y : ℝ → Ed d := fun s => (metricFlow hG2 hR s (p, θ)).1 with hydef
  have hφ0U : φ 0 ∈ U := by rw [hp]; exact hpU
  have hray : ∀ s ∈ Ioo 0 τ, s • θ ∈ metricPolarDomain hG2 hR p U ∧ y s ∈ U ∧ y s ≠ p :=
    fun s hs => ray_mem hG2 hR hU2 hpU hθ hτ hτθ ⟨hs.1, hs.2.le⟩
  have hqC : ∀ v : Ed m, ContDiff ℝ 3 (fun a : ℝ => φ (a • v)) :=
    fun v => hφ.comp (contDiff_id.smul contDiff_const)
  have hq0 : ∀ v : Ed m, (fun a : ℝ => φ (a • v)) 0 = p := fun v => by simp [hp]
  -- on `(0, τ)` the chart Hessian of `r2` is the parameter Hessian of `polarFamily`
  have heq : ∀ v : Ed m, ∀ s ∈ Ioo 0 τ, chartHess hG2 hR U φ (y s) v =
      da (da (polarFamily hG2 hR U (fun a => φ (a • v)))) (y s, 0) := fun v s hs =>
    (da_da_polarFamily_eq_chartHess hG2 hR hU2 hφ hφ0U (hray s hs).2.1
      (by rw [hp]; exact (hray s hs).2.2) v).symm
  have hevq : ∀ v : Ed m, ∀ s ∈ Ioo 0 τ,
      (fun s' => da (da (polarFamily hG2 hR U (fun a => φ (a • v)))) (y s', 0)) =ᶠ[𝓝 s]
        fun s' => chartHess hG2 hR U φ (y s') v := fun v s hs =>
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun s' hs' => (heq v s' hs').symm
  -- Lemma 3.2 along the ray (any `v`), strict for `v ≠ 0`
  have hder : ∀ v : Ed m, ∀ s ∈ Ioo 0 τ, ∃ D, (v ≠ 0 → D < 0) ∧
      HasDerivAt (fun s' => chartHess hG2 hR U φ (y s') v) D s := by
    intro v s hs
    by_cases hv : v = 0
    · refine ⟨0, fun h => absurd hv h, ?_⟩
      have : (fun s' => chartHess hG2 hR U φ (y s') v) = fun _ => 0 := by
        funext s'; rw [hv, chartHess]; simp
      rw [this]; exact hasDerivAt_const s 0
    · have hu : deriv (fun a : ℝ => φ (a • v)) 0 ∉ Submodule.span ℝ {G2 p θ} := by
        rw [deriv_comp_smul_zero hφ]; exact htr v hv
      obtain ⟨D, hD, hdD⟩ := hasDerivAt_hessian_metricPolarCalib_neg hG2 hR hU2 (hqC v) hpU
        (hq0 v) hθ hs.1 (hray s hs).1 hu
      exact ⟨D, fun _ => hD, hdD.congr_of_eventuallyEq (hevq v s hs).symm⟩
  have hcontH : ∀ v : Ed m, ContinuousOn (fun s => chartHess hG2 hR U φ (y s) v) (Ioo 0 τ) :=
    fun v s hs => by
      obtain ⟨D, -, hdD⟩ := hder v s hs
      exact hdD.continuousAt.continuousWithinAt
  -- hmono
  have hmono : ∀ s t, 0 < s → s < t → t < τ → ∀ v, v ≠ 0 →
      yiQ hG1 hG2 hR U φ p θ x t v < yiQ hG1 hG2 hR U φ p θ x s v := by
    intro s t hs hst htτ v hv
    have hanti : StrictAntiOn (fun s => chartHess hG2 hR U φ (y s) v) (Ioo 0 τ) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo 0 τ) (hcontH v) fun s' hs' => ?_
      rw [interior_Ioo] at hs'
      obtain ⟨D, hD, hdD⟩ := hder v s' hs'
      rw [hdD.deriv]; exact hD hv
    have := hanti ⟨hs, hst.trans htτ⟩ ⟨hs.trans hst, htτ⟩ hst
    simp only [yiQ]
    linarith
  have hcont : ∀ v, ContinuousOn (fun s => yiQ hG1 hG2 hR U φ p θ x s v) (Ioo 0 τ) :=
    fun v => (hcontH v).sub continuousOn_const
  -- hpos: Lemma 3.1 uniform over the unit sphere of directions
  have hpos : ∃ δ > 0, ∀ s ∈ Ioo 0 δ, PosDef (yiQ hG1 hG2 hR U φ p θ x s) := by
    by_cases hne : (sphere (0 : Ed m) 1).Nonempty
    swap
    · refine ⟨1, one_pos, fun s _ v hv => absurd ⟨‖v‖⁻¹ • v, ?_⟩ hne⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    set L := fderiv ℝ φ 0
    set lead : Ed m → ℝ := fun v => ⟪(cometricEquiv hG2 p).symm (L v), L v⟫ - ⟪θ, L v⟫ ^ 2
      with hleaddef
    have hleadc : Continuous lead :=
      ((((cometricEquiv hG2 p).symm.continuous.comp L.continuous).inner L.continuous).sub
        ((continuous_const.inner L.continuous).pow 2))
    obtain ⟨v0, hv0, hmin⟩ := (isCompact_sphere (0 : Ed m) 1).exists_isMinOn hne
      hleadc.continuousOn
    have hv00 : v0 ≠ 0 := by
      rintro rfl; simp at hv0
    set m0 := lead v0
    have hm0 : 0 < m0 := lead_pos hG2 hθ (htr v0 hv00)
    -- the uniform Lemma 3.1
    obtain ⟨ε, hε, C, hC⟩ := exists_uniform_bound_hessian_sub_metricPolarCalib hG2 hR hU2
      (P := Ed m) (Q := fun w : Ed m × ℝ => φ (w.2 • w.1)) (Θ := fun _ => θ)
      (hφ.comp (contDiff_snd.smul contDiff_fst)) contDiff_const (isCompact_sphere (0 : Ed m) 1)
      (fun l _ => by simp only [zero_smul, hp]; exact ⟨hpU, hθ⟩)
    have hC' : ∀ l ∈ sphere (0 : Ed m) 1, ∀ s ∈ Ioo (0 : ℝ) ε,
        |da (da (polarFamily hG2 hR U (fun b => φ (b • l)))) (y s, 0) - lead l / s| ≤ C := by
      intro l hl s hs
      have h := hC l hl s hs
      simp only [zero_smul, hp, deriv_comp_smul_zero hφ] at h
      exact h
    -- the metric-1 term is bounded on the sphere
    set T := fderiv ℝ (fderiv ℝ (fun w => metricPolarCalib hG1 hR U (φ w) x)) 0
    have hB : ∀ v ∈ sphere (0 : Ed m) 1, |chartHess hG1 hR U φ x v| ≤ ‖T‖ := by
      intro v hv
      rw [mem_sphere_zero_iff_norm] at hv
      have h1 := (T v).le_opNorm v
      have h2 := T.le_opNorm v
      rw [hv] at h1 h2
      rw [← Real.norm_eq_abs]
      change ‖T v v‖ ≤ ‖T‖
      calc ‖T v v‖ ≤ ‖T v‖ * 1 := h1
        _ ≤ ‖T‖ * 1 * 1 := by gcongr
        _ = ‖T‖ := by ring
    set δ := min (min ε τ) (m0 / (|C| + ‖T‖ + 1))
    have hδ : 0 < δ := lt_min (lt_min hε hτ) (div_pos hm0 (by positivity))
    refine ⟨δ, hδ, fun s hs v hv => ?_⟩
    have hsε : s < ε := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))
    have hsτ : s < τ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))
    have hsm : s < m0 / (|C| + ‖T‖ + 1) := lt_of_lt_of_le hs.2 (min_le_right _ _)
    set v1 := ‖v‖⁻¹ • v
    have hv1 : v1 ∈ sphere (0 : Ed m) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    have hvv : v = ‖v‖ • v1 := by
      simp only [v1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
    have hQv : yiQ hG1 hG2 hR U φ p θ x s v = ‖v‖ ^ 2 * yiQ hG1 hG2 hR U φ p θ x s v1 := by
      have hsc : ∀ (c : ℝ) (w : Ed m), yiQ hG1 hG2 hR U φ p θ x s (c • w) =
          c ^ 2 * yiQ hG1 hG2 hR U φ p θ x s w := fun c w => by
        simp only [yiQ, chartHess_smul]; ring
      have h := hsc ‖v‖ v1
      rwa [← hvv] at h
    rw [hQv]
    refine mul_pos (by positivity) ?_
    have h2 := hC' v1 hv1 s ⟨hs.1, hsε⟩
    rw [← heq v1 s ⟨hs.1, hsτ⟩] at h2
    have h1 := hB v1 hv1
    have hlead : m0 ≤ lead v1 := hmin hv1
    have hs0 := hs.1
    have hdiv : m0 / s ≤ lead v1 / s := div_le_div_of_nonneg_right hlead hs0.le
    have hsm' : s * (|C| + ‖T‖ + 1) < m0 := by
      rwa [lt_div_iff₀ (by positivity)] at hsm
    have hbig : |C| + ‖T‖ < m0 / s := by
      rw [lt_div_iff₀ hs0]; nlinarith
    have hC0 : C ≤ |C| := le_abs_self C
    have hab := (abs_le.1 h2).1
    have hab1 := (abs_le.1 h1).2
    simp only [yiQ]
    linarith
  exact focus_dichotomy hmono hsemi hpos hcont

end Prop31Two

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
