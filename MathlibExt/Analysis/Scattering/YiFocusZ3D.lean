/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusTimeSmooth3D

/-!
# Yi's Proposition 3.2, step (c): `dZ = 0` (BR3, rung T2e-c)

Setting (Yi, arXiv 2612.02842, proof of Prop 3.2): a `C³` chart `φ : Ed 2 → Ed d` of the
boundary, the matched launch covectors `ξ w` of the second metric at `φ w` (same tangential part
as `θ1_{φ w}(x)`), the focus `y₀` reached from `(φ w₀, ξ w₀)` at time `s₀`, where Yi's boundary
Hessian vanishes. Let `ℓ w = d₂(φ w, y₀)` and `Z w = y(ℓ w, w)`.

* `first_order_eq_of_tangential`: two unit covector families whose difference pairs with the chart
  derivative as the derivative of a function `g` with `g''(w₀) = 0`, agreeing at `w₀`, have the
  same derivative at `w₀` (needs one inward normal `n` spanning the annihilator of the chart).
* `hasFDerivAt_sub_yiRayFam_zero`: rays with first-order equal launch data have first-order equal
  endpoints.
* `yi_prop32_dZ_zero`: `ℓ w₀ = s₀`, `dℓ_{w₀} = dψ_{w₀}` with `ψ w = d₁(φ w, x)`, and `dZ_{w₀} = 0`.
  This is the input `hc` of `yi_prop32_focus_locallyConstant`.

Named inputs: the matching of tangential parts near `w₀` (`hmatch`; for Yi's data this is the
definition of the matched covector), the unit band near `w₀`, differentiability of `ξ` at `w₀`,
the normal `n` with inwardness of `ξ w₀`.

This is a machine check of a step of Yi's proof under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

section FirstOrder

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)

include hG in
/-- **First-order agreement of the launch covectors.** -/
theorem first_order_eq_of_tangential {φ ξ ξ' : Ed 2 → Ed d} {g : Ed 2 → ℝ} {w0 : Ed 2}
    (hφ : ContDiff ℝ 3 φ) (hξ : DifferentiableAt ℝ ξ w0) (hξ' : DifferentiableAt ℝ ξ' w0)
    (hg : ContDiffAt ℝ 2 g w0)
    (hg2 : ∀ v, fderiv ℝ (fderiv ℝ g) w0 v v = 0)
    (htan : ∀ᶠ w in 𝓝 w0, ∀ u, ⟪ξ w - ξ' w, fderiv ℝ φ w u⟫ = fderiv ℝ g w u)
    (hunit : ∀ᶠ w in 𝓝 w0, metricHam G (φ w, ξ w) = 1 / 2 ∧ metricHam G (φ w, ξ' w) = 1 / 2)
    (h0 : ξ w0 = ξ' w0) {n : Ed d}
    (hnorm : ∀ v, (∀ u, ⟪v, fderiv ℝ φ w0 u⟫ = 0) → ∃ c : ℝ, v = c • n)
    (hin : 0 < ⟪n, G (φ w0) (ξ w0)⟫) :
    fderiv ℝ ξ w0 = fderiv ℝ ξ' w0 := by
  set L := fderiv ℝ ξ w0 - fderiv ℝ ξ' w0 with hL_def
  have hδ : HasFDerivAt (fun w => ξ w - ξ' w) L w0 := hξ.hasFDerivAt.sub hξ'.hasFDerivAt
  have hδ0 : ξ w0 - ξ' w0 = 0 := sub_eq_zero.2 h0
  -- symmetric second derivative of `g`
  have hsymm : IsSymmSndFDerivAt ℝ g w0 := hg.isSymmSndFDerivAt (by simp)
  have hB : ∀ u v, fderiv ℝ (fderiv ℝ g) w0 u v = 0 := by
    intro u v
    have h := hg2 (u + v)
    simp only [map_add, add_apply, hg2 u, hg2 v, zero_add, add_zero] at h
    have := hsymm u v
    linarith
  -- `L u'` annihilates the chart
  have hφ2 : DifferentiableAt ℝ (fderiv ℝ φ) w0 :=
    ((hφ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)) w0
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) w0 :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hann : ∀ u' u, ⟪L u', fderiv ℝ φ w0 u⟫ = 0 := by
    intro u' u
    have hA : HasFDerivAt (fun w => fderiv ℝ φ w u)
        ((fderiv ℝ (fderiv ℝ φ) w0).flip u) w0 := by
      have := hφ2.hasFDerivAt.clm_apply (hasFDerivAt_const u w0)
      convert this using 1
      ext v; simp
    have hlhs := hδ.inner ℝ hA
    have hrhs : HasFDerivAt (fun w => fderiv ℝ g w u) ((fderiv ℝ (fderiv ℝ g) w0).flip u) w0 := by
      have := hdg.hasFDerivAt.clm_apply (hasFDerivAt_const u w0)
      convert this using 1
      ext v; simp
    have hev : (fun w => ⟪ξ w - ξ' w, fderiv ℝ φ w u⟫) =ᶠ[𝓝 w0] fun w => fderiv ℝ g w u :=
      htan.mono fun w hw => hw u
    have huniq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
    have := congrArg (fun T : Ed 2 →L[ℝ] ℝ => T u') huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, hδ0, inner_zero_left, zero_add, ContinuousLinearMap.flip_apply,
      hB] at this
    exact this
  -- the unit conditions kill the normal component
  ext1 u'
  obtain ⟨c, hc⟩ := hnorm (L u') (hann u')
  have hG2 : DifferentiableAt ℝ (fun w => G (φ w) (ξ w + ξ' w)) w0 := by
    have hGφ : DifferentiableAt ℝ (fun w => G (φ w)) w0 :=
      ((hG.smooth.differentiable (by simp)) _).comp w0 (hφ.differentiable (by norm_num) w0)
    exact hGφ.clm_apply (hξ.add hξ')
  have hham : HasFDerivAt (fun w => ⟪ξ w - ξ' w, G (φ w) (ξ w + ξ' w)⟫)
      ((fderivInnerCLM ℝ (ξ w0 - ξ' w0, G (φ w0) (ξ w0 + ξ' w0))).comp
        (L.prod (fderiv ℝ (fun w => G (φ w) (ξ w + ξ' w)) w0))) w0 :=
    hδ.inner ℝ hG2.hasFDerivAt
  have hzero : (fun w => ⟪ξ w - ξ' w, G (φ w) (ξ w + ξ' w)⟫) =ᶠ[𝓝 w0] fun _ => (0 : ℝ) := by
    filter_upwards [hunit] with w hw
    obtain ⟨h1, h2⟩ := hw
    simp only [metricHam] at h1 h2
    have hs : ⟪ξ w, G (φ w) (ξ' w)⟫ = ⟪ξ' w, G (φ w) (ξ w)⟫ := by
      rw [← hG.symm, real_inner_comm]
    simp only [map_add, inner_add_right, inner_sub_left]
    linarith
  have h3 := (hham.congr_of_eventuallyEq hzero.symm).unique (hasFDerivAt_const (0 : ℝ) w0)
  have h4 := congrArg (fun T : Ed 2 →L[ℝ] ℝ => T u') h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, hδ0, inner_zero_left, zero_add, zero_apply] at h4
  rw [← h0, ← two_smul ℝ (ξ w0), map_smul, inner_smul_right, hc, inner_smul_left] at h4
  have hc0 : c = 0 := by
    simp only [conj_trivial] at h4
    rcases mul_eq_zero.1 h4 with h | h
    · norm_num at h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact h'
      · exact absurd h' hin.ne'
  rw [hL_def] at hc
  have : (fderiv ℝ ξ w0 - fderiv ℝ ξ' w0) u' = 0 := by rw [hc, hc0, zero_smul]
  simpa [sub_eq_zero] using this

end FirstOrder

section Endpoint

variable {G2 : Ed d → Ed d →L[ℝ] Ed d} (hG2 : IsCometric G2) {R : ℝ} (hR : 0 < R)

/-- **Rays with first-order equal launch data have first-order equal endpoints.** -/
theorem hasFDerivAt_sub_yiRayFam_zero {φ ξ ξ' : Ed 2 → Ed d} {ℓ : Ed 2 → ℝ} {w0 : Ed 2}
    (hφ : DifferentiableAt ℝ φ w0) (hξ : DifferentiableAt ℝ ξ w0)
    (hξ' : DifferentiableAt ℝ ξ' w0) (hℓ : DifferentiableAt ℝ ℓ w0) (h0 : ξ w0 = ξ' w0)
    (h1 : fderiv ℝ ξ w0 = fderiv ℝ ξ' w0) :
    HasFDerivAt (fun w => yiRayFam hG2 hR φ ξ (ℓ w, w) - yiRayFam hG2 hR φ ξ' (ℓ w, w))
      (0 : Ed 2 →L[ℝ] Ed d) w0 := by
  set E : Phase d × ℝ → Ed d := fun z => (metricFlow hG2 hR z.2 z.1).1 with hE_def
  have hE : Differentiable ℝ E := by
    have := (metricFlow_contDiff hG2 hR 1).differentiable one_ne_zero
    exact fun z => differentiableAt_fst.comp z (this z)
  have ha : HasFDerivAt (fun w => ((φ w, ξ w), ℓ w))
      (((fderiv ℝ φ w0).prod (fderiv ℝ ξ w0)).prod (fderiv ℝ ℓ w0)) w0 :=
    (hφ.hasFDerivAt.prodMk hξ.hasFDerivAt).prodMk hℓ.hasFDerivAt
  have ha' : HasFDerivAt (fun w => ((φ w, ξ' w), ℓ w))
      (((fderiv ℝ φ w0).prod (fderiv ℝ ξ w0)).prod (fderiv ℝ ℓ w0)) w0 := by
    rw [h1]; exact (hφ.hasFDerivAt.prodMk hξ'.hasFDerivAt).prodMk hℓ.hasFDerivAt
  have hEd : HasFDerivAt E (fderiv ℝ E ((φ w0, ξ w0), ℓ w0)) ((φ w0, ξ' w0), ℓ w0) := by
    rw [← h0]; exact (hE _).hasFDerivAt
  have hc1 := HasFDerivAt.comp (g := E) (f := fun w => ((φ w, ξ w), ℓ w)) w0
    (hE ((φ w0, ξ w0), ℓ w0)).hasFDerivAt ha
  have hc2 := HasFDerivAt.comp (g := E) (f := fun w => ((φ w, ξ' w), ℓ w)) w0 hEd ha'
  have := hc1.sub hc2
  simp only [sub_self] at this
  exact this

end Endpoint

section Helpers

/-- The coordinate inverse of `v ↦ ⟪v, ·⟫` on `Ed d`. -/
noncomputable def dualCoord (d : ℕ) : StrongDual ℝ (Ed d) →L[ℝ] Ed d :=
  ∑ i : Fin d, (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight
    (EuclideanSpace.single i (1 : ℝ))

lemma dualCoord_innerSL (v : Ed d) : dualCoord d (innerSL ℝ v) = v := by
  ext j
  simp [dualCoord, EuclideanSpace.inner_single_right, Pi.single_apply]

/-- Translating the second derivative of a difference. -/
lemma fderiv_fderiv_sub_shift {A B : Ed 2 → ℝ} {w0 : Ed 2} (hA : ContDiffAt ℝ 2 A w0)
    (hB : ContDiffAt ℝ 2 B w0) (v : Ed 2) :
    fderiv ℝ (fderiv ℝ (fun w => A w - B w)) w0 v v =
      fderiv ℝ (fderiv ℝ (fun u => A (w0 + u))) 0 v v -
        fderiv ℝ (fderiv ℝ (fun u => B (w0 + u))) 0 v v := by
  have hshift : ∀ F : Ed 2 → ℝ,
      fderiv ℝ (fderiv ℝ (fun u => F (w0 + u))) 0 = fderiv ℝ (fderiv ℝ F) w0 := by
    intro F
    have h1 : fderiv ℝ (fun u => F (w0 + u)) = fun u => fderiv ℝ F (w0 + u) := by
      funext u; exact fderiv_comp_add_left (𝕜 := ℝ) w0
    rw [h1]
    have := fderiv_comp_add_left (𝕜 := ℝ) (f := fderiv ℝ F) (x := (0 : Ed 2)) w0
    rw [this, add_zero]
  rw [hshift A, hshift B]
  have hAd : ∀ᶠ w in 𝓝 w0, DifferentiableAt ℝ A w :=
    (hA.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num)
  have hBd : ∀ᶠ w in 𝓝 w0, DifferentiableAt ℝ B w :=
    (hB.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num)
  have hev : fderiv ℝ (fun w => A w - B w) =ᶠ[𝓝 w0] fun w => fderiv ℝ A w - fderiv ℝ B w := by
    filter_upwards [hAd, hBd] with w ha hb using fderiv_sub ha hb
  rw [hev.fderiv_eq]
  have hA2 : DifferentiableAt ℝ (fderiv ℝ A) w0 :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hB2 : DifferentiableAt ℝ (fderiv ℝ B) w0 :=
    (hB.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [show (fun w => fderiv ℝ A w - fderiv ℝ B w) = fderiv ℝ A - fderiv ℝ B from rfl,
    (hA2.hasFDerivAt.sub hB2.hasFDerivAt).fderiv]
  rfl

end Helpers

section PolarFacts

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- `w ↦ r_{φ w}(z)` is `C³` at `w₀`. -/
lemma contDiffAt_polarCalib_comp {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w0 : Ed 2} {z : Ed d} (hp : φ w0 ∈ U) (hz : z ∈ U)
    (hne : z ≠ φ w0) :
    ContDiffAt ℝ 3 (fun w => metricPolarCalib hG hR U (φ w) z) w0 := by
  obtain ⟨ζ, hζ, hζe⟩ := (hU.bijOn (φ w0) hp).surjOn ⟨hz, hne⟩
  have h := contDiffAt_metricPolarCalib_joint hG hR hU hp hζ 3 (by norm_num)
  rw [hζe] at h
  exact ContDiffAt.comp (g := fun y : Ed d × Ed d => metricPolarCalib hG hR U y.1 y.2)
    (f := fun w : Ed 2 => (φ w, z)) w0 h (hφ.contDiffAt.prodMk contDiffAt_const)

/-- The polar radius from a fixed target is `C³` in the base point. -/
lemma contDiffAt_polarCalib_base {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {p z : Ed d} (hp : p ∈ U) (hz : z ∈ U) (hne : z ≠ p) :
    ContDiffAt ℝ 3 (fun p' => metricPolarCalib hG hR U p' z) p := by
  obtain ⟨ζ, hζ, hζe⟩ := (hU.bijOn p hp).surjOn ⟨hz, hne⟩
  have h := contDiffAt_metricPolarCalib_joint hG hR hU hp hζ 3 (by norm_num)
  rw [hζe] at h
  exact ContDiffAt.comp (g := fun y : Ed d × Ed d => metricPolarCalib hG hR U y.1 y.2)
    (f := fun p' : Ed d => (p', z)) p h (contDiffAt_id.prodMk contDiffAt_const)

/-- The unit geodesic from `(p, θ_p(z))` reaches `z` at time `r_p(z)`. -/
lemma metricFlow_initCovector {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {p z : Ed d}
    (hp : p ∈ U) (hz : z ∈ U) (hne : z ≠ p) :
    (metricFlow hG hR (metricPolarCalib hG hR U p z) (p, metricInitCovector hG hR U p z)).1 =
      z := by
  obtain ⟨ζ, hζ, hζe⟩ := (hU.bijOn p hp).surjOn ⟨hz, hne⟩
  have hinit : metricInitCovector hG hR U p z = metricDir G p ζ := by
    rw [metricInitCovector, ← hζe, (hU.bijOn p hp).injOn.leftInvOn_invFunOn hζ]
  have hr : metricPolarCalib hG hR U p z = metricNorm G p ζ := by
    rw [← hζe]; exact metricPolarCalib_metricExp hG hR hU hp hζ
  rw [hinit, hr, ← metricExp_smul_unit hG hR (metricHam_metricDir hG hζ.1)
    (metricNorm_pos hG hζ.1), smul_metricDir hG, hζe]

/-- The initial covector is differentiable along a `C³` chart. -/
lemma differentiableAt_initCovector_comp {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w0 : Ed 2} {z : Ed d} (hp : φ w0 ∈ U) (hz : z ∈ U)
    (hne : z ≠ φ w0) :
    DifferentiableAt ℝ (fun w => metricInitCovector hG hR U (φ w) z) w0 := by
  set r : Ed d → ℝ := fun p' => metricPolarCalib hG hR U p' z with hr_def
  have hev : (fun w => metricInitCovector hG hR U (φ w) z) =ᶠ[𝓝 w0]
      fun w => -dualCoord d (fderiv ℝ r (φ w)) := by
    have hnhds : U ∩ {z}ᶜ ∈ 𝓝 (φ w0) :=
      inter_mem (hU.isOpen.mem_nhds hp) (isOpen_compl_singleton.mem_nhds hne.symm)
    filter_upwards [(hφ.continuous.continuousAt (x := w0)).preimage_mem_nhds hnhds] with w hw
    rw [(hasFDerivAt_metricPolarCalib_base hG hR hU hw.1 hz (Ne.symm hw.2)).fderiv,
      dualCoord_innerSL, neg_neg]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hr2 : DifferentiableAt ℝ (fderiv ℝ r) (φ w0) :=
    ((contDiffAt_polarCalib_base hG hR hU hp hz hne).fderiv_right (m := 2)
      (by norm_num)).differentiableAt (by norm_num)
  exact ((dualCoord d).differentiableAt.comp w0
    (hr2.comp w0 (hφ.differentiable (by norm_num) w0))).neg

end PolarFacts

section DZ

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- **Yi's Prop 3.2, step (c): `dZ = 0`.** Let `y₀` be reached from `(φ w₀, ξ w₀)` at time `s₀`
and let Yi's boundary Hessian vanish there (`hfocus`). With `ℓ w = d₂(φ w, y₀)`: `ℓ w₀ = s₀`,
`dℓ_{w₀} = dψ_{w₀}` for `ψ w = d₁(φ w, x)`, and `Z w = y(ℓ w, w)` has zero differential at `w₀`. -/
theorem yi_prop32_dZ_zero {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ ξ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w0 : Ed 2}
    (hξd : DifferentiableAt ℝ ξ w0) (hpU : φ w0 ∈ U) {x : Ed d} (hx : x ∈ U)
    (hxp : x ≠ φ w0)
    (hunit : ∀ᶠ w in 𝓝 w0, metricHam G2 (φ w, ξ w) = 1 / 2)
    (hmatch : ∀ᶠ w in 𝓝 w0, ∀ u,
      ⟪metricInitCovector hG1 hR U (φ w) x - ξ w, fderiv ℝ φ w u⟫ = 0)
    {s0 : ℝ} (hs0 : 0 < s0) (hsξ : s0 • ξ w0 ∈ metricPolarDomain hG2 hR (φ w0) U)
    (hfocus : ∀ v, yiQ hG1 hG2 hR U (shiftChart φ w0) (φ w0) (ξ w0) x s0 v = 0) {n : Ed d}
    (hnorm : ∀ v, (∀ u, ⟪v, fderiv ℝ φ w0 u⟫ = 0) → ∃ c : ℝ, v = c • n)
    (hin : 0 < ⟪n, G2 (φ w0) (ξ w0)⟫) :
    ∃ ℓ : Ed 2 → ℝ, ℓ w0 = s0 ∧
      HasFDerivAt ℓ (fderiv ℝ (fun w => metricPolarCalib hG1 hR U (φ w) x) w0) w0 ∧
      HasFDerivAt (fun w => yiRayFam hG2 hR φ ξ (ℓ w, w)) (0 : Ed 2 →L[ℝ] Ed d) w0 := by
  have hξ1 : metricHam G2 (φ w0, ξ w0) = 1 / 2 := hunit.self_of_nhds
  set y0 := (metricFlow hG2 hR s0 (φ w0, ξ w0)).1 with hy0_def
  obtain ⟨-, hy0U, hy0p⟩ := ray_mem hG2 hR hU2 hpU hξ1 hs0 hsξ ⟨hs0, le_rfl⟩
  have hexp : metricExp hG2 hR (φ w0) (s0 • ξ w0) = y0 := metricExp_smul_unit hG2 hR hξ1 hs0
  set ℓ : Ed 2 → ℝ := fun w => metricPolarCalib hG2 hR U (φ w) y0 with hℓ_def
  set ψ : Ed 2 → ℝ := fun w => metricPolarCalib hG1 hR U (φ w) x with hψ_def
  set ξ' : Ed 2 → Ed d := fun w => metricInitCovector hG2 hR U (φ w) y0 with hξ'_def
  set g : Ed 2 → ℝ := fun w => ℓ w - ψ w with hg_def
  -- values at `w₀`
  have hℓ0 : ℓ w0 = s0 := by
    simp only [ℓ]
    rw [← hexp, metricPolarCalib_metricExp hG2 hR hU2 hpU hsξ,
      metricNorm_smul _ _ hs0.le, metricNorm_eq_one hξ1, mul_one]
  have hξ'0 : ξ w0 = ξ' w0 := by
    simp only [ξ']
    rw [← hexp, metricInitCovector_ray hG2 hR hU2 hpU hξ1 hs0 hsξ]
  -- smoothness
  have hℓc : ContDiffAt ℝ 3 ℓ w0 := contDiffAt_polarCalib_comp hG2 hR hU2 hφ hpU hy0U hy0p
  have hψc : ContDiffAt ℝ 3 ψ w0 := contDiffAt_polarCalib_comp hG1 hR hU1 hφ hpU hx hxp
  have hgc : ContDiffAt ℝ 3 g w0 := hℓc.sub hψc
  have hξ'd : DifferentiableAt ℝ ξ' w0 :=
    differentiableAt_initCovector_comp hG2 hR hU2 hφ hpU hy0U hy0p
  -- near `w₀` the base point stays in `U` away from `x`, `y₀`
  have hnear : ∀ᶠ w in 𝓝 w0, φ w ∈ U ∧ x ≠ φ w ∧ y0 ≠ φ w := by
    have h1 : U ∩ {x}ᶜ ∩ {y0}ᶜ ∈ 𝓝 (φ w0) :=
      inter_mem (inter_mem (hU1.isOpen.mem_nhds hpU)
        (isOpen_compl_singleton.mem_nhds (Ne.symm hxp)))
        (isOpen_compl_singleton.mem_nhds (Ne.symm hy0p))
    filter_upwards [(hφ.continuous.continuousAt (x := w0)).preimage_mem_nhds h1] with w hw
    exact ⟨hw.1.1, fun h => hw.1.2 h.symm, fun h => hw.2 h.symm⟩
  -- the derivative of `g` pairs `θ1 − ξ'` with the chart
  have hgd : ∀ᶠ w in 𝓝 w0, ∀ u,
      fderiv ℝ g w u = ⟪metricInitCovector hG1 hR U (φ w) x - ξ' w, fderiv ℝ φ w u⟫ := by
    filter_upwards [hnear] with w hw u
    obtain ⟨hwU, hxw, hyw⟩ := hw
    have hR' := hasFDerivAt_yiR hG1 hG2 hR hU1 hU2 hwU hx hy0U hxw hyw
    have hcomp := hR'.comp w (hφ.differentiable (by norm_num) w).hasFDerivAt
    have : g = yiR hG1 hG2 hR U x y0 ∘ φ := rfl
    rw [this, hcomp.fderiv]
    simp only [ξ', inner_sub_left]
    simp [y0]
  have htan : ∀ᶠ w in 𝓝 w0, ∀ u, ⟪ξ w - ξ' w, fderiv ℝ φ w u⟫ = fderiv ℝ g w u := by
    filter_upwards [hgd, hmatch] with w h1 h2 u
    rw [h1 u]
    have := h2 u
    have e : ξ w - ξ' w = (metricInitCovector hG1 hR U (φ w) x - ξ' w) -
        (metricInitCovector hG1 hR U (φ w) x - ξ w) := by abel
    rw [e, inner_sub_left, this, sub_zero]
  have hg1 : fderiv ℝ g w0 = 0 := by
    ext u
    rw [hgd.self_of_nhds u, ← hξ'0]
    simpa using hmatch.self_of_nhds u
  -- the second derivative of `g` is Yi's Hessian
  have hg2 : ∀ v, fderiv ℝ (fderiv ℝ g) w0 v v = 0 := by
    intro v
    rw [show g = fun w => ℓ w - ψ w from rfl,
      fderiv_fderiv_sub_shift (hℓc.of_le (by norm_num)) (hψc.of_le (by norm_num)) v]
    have := hfocus v
    simp only [yiQ, chartHess, shiftChart] at this
    rw [← hy0_def] at this
    exact this
  have hunit2 : ∀ᶠ w in 𝓝 w0, metricHam G2 (φ w, ξ w) = 1 / 2 ∧
      metricHam G2 (φ w, ξ' w) = 1 / 2 := by
    filter_upwards [hunit, hnear] with w h1 hw
    refine ⟨h1, ?_⟩
    obtain ⟨ζ, hζ, hζe⟩ := (hU2.bijOn (φ w) hw.1).surjOn ⟨hy0U, hw.2.2⟩
    have : ξ' w = metricDir G2 (φ w) ζ := by
      simp only [ξ']
      have hζe' : metricExp hG2 hR (φ w) ζ = y0 := hζe
      rw [metricInitCovector, ← hζe', (hU2.bijOn (φ w) hw.1).injOn.leftInvOn_invFunOn hζ]
    rw [this]; exact metricHam_metricDir hG2 hζ.1
  have hfd := first_order_eq_of_tangential hG2 hφ hξd hξ'd (hgc.of_le (by norm_num)) hg2 htan
    hunit2 hξ'0 hnorm hin
  -- `Z` and the exact ray to `y₀` agree to first order
  have hℓd : DifferentiableAt ℝ ℓ w0 := hℓc.differentiableAt (by norm_num)
  have hdiff := hasFDerivAt_sub_yiRayFam_zero hG2 hR (hφ.differentiable (by norm_num) w0) hξd
    hξ'd hℓd hξ'0 hfd
  have hexact : (fun w => yiRayFam hG2 hR φ ξ' (ℓ w, w)) =ᶠ[𝓝 w0] fun _ => y0 := by
    filter_upwards [hnear] with w hw
    exact metricFlow_initCovector hG2 hR hU2 hw.1 hy0U hw.2.2
  refine ⟨ℓ, hℓ0, ?_, ?_⟩
  · have hgD : HasFDerivAt g (0 : Ed 2 →L[ℝ] ℝ) w0 := by
      rw [← hg1]; exact (hgc.differentiableAt (by norm_num)).hasFDerivAt
    have := hgD.add (hψc.differentiableAt (by norm_num)).hasFDerivAt
    simp only [zero_add] at this
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [g])
  · have h2 := hdiff.add ((hasFDerivAt_const (𝕜 := ℝ) y0 w0).congr_of_eventuallyEq hexact)
    simp only [add_zero] at h2
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp)

end DZ

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
