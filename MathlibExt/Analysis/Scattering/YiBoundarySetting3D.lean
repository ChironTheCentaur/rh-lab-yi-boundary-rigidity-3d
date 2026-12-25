/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFocusDichotomy3D

/-!
# The boundary setting of Yi's Theorem 1 (BR3, rung T2s-b)

Yi (arXiv 2612.02842) works on a compact `M` with strictly convex boundary `Σ`, the metric
extended to a simple open `U ⊃ M`. This file supplies the pieces of that setting that the
proof of Theorem 1 uses before Proposition 3.3.

* `IsMetricConvexIn U M`: `U`-geodesic segments between points of `M` stay in `M` (Yi takes
  this as the standard consequence of strict convexity of `Σ`; it is a named hypothesis here,
  not derived from a defining function).
* `riemDist_eq_metricPolarCalib_of_convexIn`: then the distance of `M` (infimum of lengths of
  `C¹` curves in `M`) is the polar radius `r_y` of `U` on `M × M`, off the diagonal.
* `metricPolarCalib_comm`: `r_y(x) = r_x(y)` on a simple `U`.
* `hasFDerivAt_metricPolarCalib_base`: the derivative of the polar radius in its BASE point,
  `D_p [p' ↦ r_{p'}(z)] = −⟨θ_p(z), ·⟩` with `θ_p(z)` the unit initial covector at `p` of the
  geodesic from `p` to `z` (first variation, Yi eq. (3)).
* `yiR x y p' = r2_{p'}(y) − r1_{p'}(x)` (Yi's `R`), `hasFDerivAt_yiR`, and
  `yiR_critical_along_matchedRay`: on the matched ray `y(s) = exp2_p(s ξ2)` from `p`, where
  the unit `G2`-covector `ξ2` has the same tangential part as `θ1_p(x)` (it differs from it by a
  covector vanishing on the tangent space `T`), `p` is a critical point of `R(x, y(s), ·)` along
  `T` for every `s` (Yi §3.1).

This is part of a machine check of Yi's Theorem 1 under Yi's condition. It proves nothing about
which metrics satisfy the condition. Not here: existence of the matched covector `ξ2` from equal
induced boundary metrics, and convexity from strict convexity of `Σ`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

variable {d : ℕ}

/-! ## A region `M` that is geodesically convex inside `U` -/

section Region

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Geodesic convexity of `M` inside `U`** (named hypothesis): a geodesic segment of `U` (a point
of the punctured exp domain in `U`) that starts and ends in `M` lies in `M`. -/
def IsMetricConvexIn (U M : Set (Ed d)) : Prop :=
  ∀ y ∈ M, ∀ ζ ∈ metricPolarDomain hG hR y U, metricExp hG hR y ζ ∈ M →
    ∀ s ∈ Ioc (0 : ℝ) 1, metricExp hG hR y (s • ζ) ∈ M

/-- `U` is convex inside itself. -/
lemma isMetricConvexIn_self (U : Set (Ed d)) : IsMetricConvexIn hG hR U U :=
  fun _ _ _ hζ _ s hs => hζ.2 s hs

/-- Under `IsMetricConvexIn`, the whole unit geodesic `[0, N]` lies in `M`. -/
lemma flow_mem_of_convexIn {U M : Set (Ed d)} (hM : IsMetricConvexIn hG hR U M) {y ζ : Ed d}
    (hy : y ∈ M) (hζ : ζ ∈ metricPolarDomain hG hR y U) (hx : metricExp hG hR y ζ ∈ M) :
    ∀ t ∈ Icc 0 (metricNorm G y ζ), (metricFlow hG hR t (y, metricDir G y ζ)).1 ∈ M := by
  intro t ht
  have hN := metricNorm_pos hG (p := y) hζ.1
  rcases ht.1.lt_or_eq with h | h
  · have hs : t / metricNorm G y ζ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hN, (div_le_one hN).2 ht.2⟩
    have := hM y hy ζ hζ hx _ hs
    rwa [metricExp_smul hG hR y ζ hs.1, div_mul_cancel₀ _ hN.ne'] at this
  · rw [← h, metricFlow_zero]; exact hy

/-- The reversed geodesic from `x' ∈ M` to `y ∈ M` is an admissible curve in `M` of length
`r_y(x')`. -/
theorem exists_admissible_geodesic {U M : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    (hMU : M ⊆ U) (hM : IsMetricConvexIn hG hR U M) {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {x' y : Ed d}
    (hx' : x' ∈ M) (hy : y ∈ M) (hne : x' ≠ y) :
    ∃ γ, AdmissibleCurve M x' y γ ∧ riemCurveLen g γ 0 1 = metricPolarCalib hG hR U y x' := by
  obtain ⟨ζ, hζ, rfl⟩ := (hU.bijOn y (hMU hy)).surjOn ⟨hMU hx', hne⟩
  rw [metricPolarCalib_metricExp hG hR hU (hMU hy) hζ]
  have hθ : metricHam G (y, metricDir G y ζ) = 1 / 2 := metricHam_metricDir hG hζ.1
  have hN := (metricNorm_pos hG (p := y) hζ.1).le
  have hball := metricPolarDomain_ball hG hR hU (hMU hy) hζ
  have hin := flow_mem_of_convexIn hG hR hM hy hζ hx'
  have hend : (metricFlow hG hR (metricNorm G y ζ) (y, metricDir G y ζ)).1 =
      metricExp hG hR y ζ := rfl
  refine ⟨fun s => (metricFlow hG hR (metricNorm G y ζ * (1 - s)) (y, metricDir G y ζ)).1,
    ⟨by simp [hend], by simp [metricFlow_zero], fun s hs => ?_, ?_⟩,
    riemCurveLen_reverse_geodesic hG hR hg hθ hN hball⟩
  · exact hin _ ⟨mul_nonneg hN (by linarith [hs.2]), by nlinarith [hs.1]⟩
  · have hlin : ContDiff ℝ 1 fun s : ℝ =>
        ((y, metricDir G y ζ), metricNorm G y ζ * (1 - s)) :=
      contDiff_const.prodMk (contDiff_const.mul (contDiff_const.sub contDiff_id))
    exact (contDiff_metricFlow_fst hG hR 1).comp hlin

/-- **`d_M = r_y` on `M × M`** (Yi's "`d_M` is the distance of the extension"). If `U` is simple,
`M ⊆ U` and `M` is geodesically convex inside `U`, the distance in `M` from `x' ≠ y` to `y` is the
polar radius `r_y(x')` of `U`. -/
theorem riemDist_eq_metricPolarCalib_of_convexIn {U M : Set (Ed d)}
    (hU : IsMetricSimpleOn hG hR U) (hMU : M ⊆ U) (hM : IsMetricConvexIn hG hR U M)
    {g : AnisoMatR d} (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {x' y : Ed d}
    (hx' : x' ∈ M) (hy : y ∈ M) (hne : x' ≠ y) :
    riemDist M g x' y = metricPolarCalib hG hR U y x' := by
  obtain ⟨γ₀, hγ₀, hlen⟩ := exists_admissible_geodesic hG hR hU hMU hM hg hx' hy hne
  refine le_antisymm ?_ ?_
  · rw [← hlen]; exact riemDist_le_riemCurveLen hγ₀
  · refine le_csInf ⟨_, ⟨γ₀, hγ₀, rfl⟩⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact metricPolarCalib_le_riemCurveLen hG hR
      (MetricBoundaryDetermination3D.continuous_of_cometric hG hg) hg hU hMU (hMU hy) hne hγ

end Region

/-! ## Symmetry and the base-point derivative of the polar radius -/

section Base

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Reversing a geodesic of `U`.** If `ζ` is in the punctured exp domain of `y` in `U` and
`x = exp_y ζ`, there is `ζ'` in the punctured exp domain of `x` with `exp_x ζ' = y`, the same
length, and end covector `−θ` where `θ` is the unit initial covector of `ζ`. -/
theorem exists_reverse_polarDomain {U : Set (Ed d)} {y : Ed d}
    (hy : y ∈ U) {ζ : Ed d} (hζ : ζ ∈ metricPolarDomain hG hR y U) :
    ∃ ζ' ∈ metricPolarDomain hG hR (metricExp hG hR y ζ) U,
      metricExp hG hR (metricExp hG hR y ζ) ζ' = y ∧
      metricNorm G (metricExp hG hR y ζ) ζ' = metricNorm G y ζ ∧
      metricEndCovector hG hR (metricExp hG hR y ζ) ζ' = -metricDir G y ζ := by
  set T := metricNorm G y ζ with hTdef
  have hT : 0 < T := metricNorm_pos hG (p := y) hζ.1
  set q : Phase d := (y, metricDir G y ζ)
  have hq : metricHam G q = 1 / 2 := metricHam_metricDir hG hζ.1
  obtain ⟨hN, hD, hE, hC⟩ := metricExp_reverse hG hR hq hT
  have hx : (metricFlow hG hR T q).1 = metricExp hG hR y ζ := rfl
  set ζ' : Ed d := T • (-(metricFlow hG hR T q).2)
  have hne : ζ' ≠ 0 := by
    intro h0
    have := hN
    rw [h0, metricNorm_zero] at this
    exact hT.ne this
  refine ⟨ζ', ⟨hne, fun s hs => ?_⟩, ?_, ?_, ?_⟩
  · rw [← hx, metricExp_smul hG hR _ _ hs.1, hN, hD]
    have hrev := metricFlow_reverse hG hR T (s * T) q
    have hpair : ((metricFlow hG hR T q).1, -(metricFlow hG hR T q).2) =
        velFlip (metricFlow hG hR T q) := rfl
    rw [hpair, hrev]
    change (metricFlow hG hR (T - s * T) q).1 ∈ U
    rcases hs.2.lt_or_eq with h1 | h1
    · have h1s : 1 - s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.1]⟩
      have := hζ.2 _ h1s
      rwa [metricExp_smul hG hR y ζ h1s.1, show (1 - s) * T = T - s * T by ring] at this
    · rw [h1, one_mul, sub_self, metricFlow_zero]; exact hy
  · rw [← hx]; exact hE
  · rw [← hx]; exact hN
  · rw [← hx, metricEndCovector]; exact hC

/-- **Symmetry of the polar radius** on a simple `U`: `r_y(x) = r_x(y)`. -/
theorem metricPolarCalib_comm {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {x y : Ed d}
    (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) :
    metricPolarCalib hG hR U y x = metricPolarCalib hG hR U x y := by
  obtain ⟨ζ, hζ, rfl⟩ := (hU.bijOn y hy).surjOn ⟨hx, hne⟩
  obtain ⟨ζ', hζ', hE, hN, -⟩ := exists_reverse_polarDomain hG hR hy hζ
  calc metricPolarCalib hG hR U y (metricExp hG hR y ζ) = metricNorm G y ζ :=
        metricPolarCalib_metricExp hG hR hU hy hζ
    _ = metricNorm G (metricExp hG hR y ζ) ζ' := hN.symm
    _ = metricPolarCalib hG hR U (metricExp hG hR y ζ)
          (metricExp hG hR (metricExp hG hR y ζ) ζ') :=
        (metricPolarCalib_metricExp hG hR hU hx hζ').symm
    _ = metricPolarCalib hG hR U (metricExp hG hR y ζ) y := by rw [hE]

/-- The unit initial covector at `p` of the geodesic of `U` from `p` to `z`. -/
noncomputable def metricInitCovector (U : Set (Ed d)) (p z : Ed d) : Ed d :=
  metricDir G p (invFunOn (metricExp hG hR p) (metricPolarDomain hG hR p U) z)

/-- On the geodesic from `(p, θ)`, the initial covector of each point is `θ`. -/
lemma metricInitCovector_ray {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {p θ : Ed d}
    (hp : p ∈ U) (hθ : metricHam G (p, θ) = 1 / 2) {s : ℝ} (hs : 0 < s)
    (hsθ : s • θ ∈ metricPolarDomain hG hR p U) :
    metricInitCovector hG hR U p (metricExp hG hR p (s • θ)) = θ := by
  rw [metricInitCovector, (hU.bijOn p hp).injOn.leftInvOn_invFunOn hsθ,
    metricDir_smul hG _ _ hs, metricDir_eq_self hθ]

/-- **First variation in the base point** (Yi eq. (3)): for `z ≠ p` in a simple `U`,
`D_p [p' ↦ r_{p'}(z)] = −⟨θ_p(z), ·⟩`. -/
theorem hasFDerivAt_metricPolarCalib_base {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {p z : Ed d} (hp : p ∈ U) (hz : z ∈ U) (hne : z ≠ p) :
    HasFDerivAt (fun p' => metricPolarCalib hG hR U p' z)
      (innerSL ℝ (-metricInitCovector hG hR U p z)) p := by
  obtain ⟨ζ, hζ, hζz⟩ := (hU.bijOn p hp).surjOn ⟨hz, hne⟩
  obtain ⟨ζ', hζ', hE, -, hC⟩ := exists_reverse_polarDomain hG hR hp hζ
  rw [hζz] at hζ' hE hC
  have hinit : metricInitCovector hG hR U p z = metricDir G p ζ := by
    rw [metricInitCovector, ← hζz, (hU.bijOn p hp).injOn.leftInvOn_invFunOn hζ]
  have hD := hasFDerivAt_metricPolarCalib hG hR hU hz hζ'
  rw [hE, hC] at hD
  rw [hinit]
  refine hD.congr_of_eventuallyEq ?_
  have hnhds : U ∩ {z}ᶜ ∈ 𝓝 p :=
    inter_mem (hU.isOpen.mem_nhds hp) (isOpen_compl_singleton.mem_nhds hne.symm)
  filter_upwards [hnhds] with p' hp'
  exact metricPolarCalib_comm hG hR hU hz hp'.1 (Ne.symm hp'.2)

end Base

/-! ## Yi's distance difference `R` and the matched ray -/

section YiR

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)
  {R : ℝ} (hR : 0 < R)

/-- **Yi's distance difference** `R(x, y, p') = d2(y, p') − d1(x, p')`, with `d_i` the polar
radius of `G_i` on `U` (equal to the distance of `M` by
`riemDist_eq_metricPolarCalib_of_convexIn`). -/
noncomputable def yiR (U : Set (Ed d)) (x y p' : Ed d) : ℝ :=
  metricPolarCalib hG2 hR U p' y - metricPolarCalib hG1 hR U p' x

/-- `D_p R(x, y, ·) = ⟨θ1_p(x) − θ2_p(y), ·⟩`. -/
theorem hasFDerivAt_yiR {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {x y p : Ed d} (hp : p ∈ U) (hx : x ∈ U) (hy : y ∈ U)
    (hxp : x ≠ p) (hyp : y ≠ p) :
    HasFDerivAt (yiR hG1 hG2 hR U x y)
      (innerSL ℝ (metricInitCovector hG1 hR U p x - metricInitCovector hG2 hR U p y)) p := by
  have h2 := hasFDerivAt_metricPolarCalib_base hG2 hR hU2 hp hy hyp
  have h1 := hasFDerivAt_metricPolarCalib_base hG1 hR hU1 hp hx hxp
  have key : HasFDerivAt (yiR hG1 hG2 hR U x y)
      (innerSL ℝ (-metricInitCovector hG2 hR U p y) -
        innerSL ℝ (-metricInitCovector hG1 hR U p x)) p := h2.sub h1
  refine key.congr_fderiv ?_
  ext w
  simp
  ring

/-- **Criticality along the matched ray** (Yi §3.1). Let `T` be a set of tangent vectors at `p`
(in Yi, `T_pΣ`), and `ξ2` a unit `G2`-covector at `p` with the same tangential part as `θ1_p(x)`:
`⟪θ1_p(x) − ξ2, w⟫ = 0` for `w ∈ T`. Then for every `s > 0` with `s ξ2` in the exp domain,
`D_p R(x, y(s), ·)` vanishes on `T`, where `y(s) = exp2_p(s ξ2)`. -/
theorem yiR_critical_along_matchedRay {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {x p ξ2 : Ed d} (hp : p ∈ U) (hx : x ∈ U) (hxp : x ≠ p)
    (hξ2 : metricHam G2 (p, ξ2) = 1 / 2) {T : Set (Ed d)}
    (hmatch : ∀ w ∈ T, ⟪metricInitCovector hG1 hR U p x - ξ2, w⟫ = 0)
    {s : ℝ} (hs : 0 < s) (hsξ : s • ξ2 ∈ metricPolarDomain hG2 hR p U) :
    HasFDerivAt (yiR hG1 hG2 hR U x (metricExp hG2 hR p (s • ξ2)))
        (innerSL ℝ (metricInitCovector hG1 hR U p x - ξ2)) p ∧
      ∀ w ∈ T, fderiv ℝ (yiR hG1 hG2 hR U x (metricExp hG2 hR p (s • ξ2))) p w = 0 := by
  have hyU : metricExp hG2 hR p (s • ξ2) ∈ U :=
    ((hU2.bijOn p hp).mapsTo hsξ).1
  have hyp : metricExp hG2 hR p (s • ξ2) ≠ p := ((hU2.bijOn p hp).mapsTo hsξ).2
  have hD := hasFDerivAt_yiR hG1 hG2 hR hU1 hU2 hp hx hyU hxp hyp
  rw [metricInitCovector_ray hG2 hR hU2 hp hξ2 hs hsξ] at hD
  refine ⟨hD, fun w hw => ?_⟩
  rw [hD.fderiv]
  exact hmatch w hw

end YiR

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
