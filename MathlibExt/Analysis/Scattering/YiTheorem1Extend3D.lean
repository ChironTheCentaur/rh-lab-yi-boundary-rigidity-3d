/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiTangentCritical3D

/-!
# Yi's Theorem 1: `F` is onto the interior and extends to `M` by the identity on `Σ`
(BR3, wiring rung W5)

PARTIAL. Yi, arXiv 2612.02842, Theorem 1 (ii) ⇒ (i), the end of §3.4. From what
`yi_theorem1_interior` proves (`F` maps the interior of `M` into itself, is differentiable there,
preserves every boundary distance function and is injective), this file proves that `F` is onto
the interior of `M` and that `F`, extended by the identity on `Σ = ∂M`, is a continuous bijection
`M → M`.

* `hasStrictFDerivAt_metricPolarCalib_arr`: `r_p` is strictly differentiable off `p`.
* `exists_dist_lt_of_metricPolarCalib_lt`: on a compact `M ⊆ U`, `r_p(z)` small forces `z` near `p`.
* `yi_image_mem_nhds`: the image `F '' interior M` is a neighbourhood of each of its points. The
  inverse function theorem is applied to `y ↦ (r₂(p_i, y))_i` and `x ↦ (r₁(p_i, x))_i`, with the
  boundary points `p_i` chosen by Lemma 2.1 so the arrival covectors at `x` are a basis. No `C¹`
  regularity of `F` is needed.
* `yiExtend M F`: `F` on the interior of `M`, the identity elsewhere.
* `yi_theorem1_onto_extend`: `F '' interior M = interior M`, `yiExtend M F` is continuous on `M`,
  is the identity on `Σ`, and is a bijection `M → M`.
* `yi_theorem1_full`: `yi_theorem1_interior` and the above in one statement, with Prop 3.2's
  conclusion over all of `Σ` (`YiOnMatchedRays`) and Prop 3.3's collar (`YiCollar`) as the named
  inputs.

This is a machine check of Yi's proof under Yi's condition. It proves nothing about which metrics
satisfy the condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

variable {d : ℕ}

section Pole

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **`r_p` is strictly differentiable off the pole**, with derivative `⟨η(x, p), ·⟩`. -/
theorem hasStrictFDerivAt_metricPolarCalib_arr {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {p x : Ed d} (hp : p ∈ U) (hx : x ∈ U) (hne : x ≠ p) :
    HasStrictFDerivAt (metricPolarCalib hG hR U p) (innerSL ℝ (metricArrCovector hG hR U p x))
      x := by
  obtain ⟨hmem, heq⟩ := metricArrCovector_spec hG hR hU hp hx hne
  have hj := contDiffAt_metricPolarCalib_joint hG hR hU hp hmem 1 one_ne_zero
  rw [heq] at hj
  have hc : ContDiffAt ℝ (1 : ℕ) (metricPolarCalib hG hR U p) x :=
    hj.comp x (contDiffAt_const.prodMk contDiffAt_id)
  exact hc.hasStrictFDerivAt (hasFDerivAt_metricPolarCalib_arr hG hR hU hp hx hne) (by norm_num)

/-- **Small polar radius means close to the pole**, on a compact `M ⊆ U`. -/
theorem exists_dist_lt_of_metricPolarCalib_lt {U M : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    (hMc : IsCompact M) (hMU : M ⊆ U) {p : Ed d} (hp : p ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ M, z ≠ p → metricPolarCalib hG hR U p z < δ → dist z p < ε := by
  set K := M \ ball p ε with hKdef
  have hK : IsCompact K := hMc.diff isOpen_ball
  have hKp : ∀ z ∈ K, z ≠ p := fun z hz h => hz.2 (h ▸ mem_ball_self hε)
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · refine ⟨1, one_pos, fun z hz _ _ => ?_⟩
    by_contra h
    have hzK : z ∈ K := ⟨hz, by rwa [mem_ball]⟩
    rw [hK0] at hzK
    exact hzK
  · have hcont : ContinuousOn (metricPolarCalib hG hR U p) K := fun z hz =>
      (continuousAt_metricPolarCalib hG hR hU hp (hMU hz.1) (hKp z hz)).continuousWithinAt
    obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hKne hcont
    refine ⟨metricPolarCalib hG hR U p z0,
      metricPolarCalib_pos hG hR hU hp (hMU hz0.1) (hKp z0 hz0), fun z hz _ hlt => ?_⟩
    by_contra h
    have hzK : z ∈ K := ⟨hz, by rwa [mem_ball]⟩
    exact absurd (hmin hzK) (not_le.2 hlt)

end Pole

section Extend

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)
  {R : ℝ} (hR : 0 < R)

include hG1 hG2 in
/-- **Openness of the image** (inverse function theorem, no `C¹` for `F`). If `F` maps the
interior of a compact `M ⊆ U` into itself, is differentiable there and preserves the boundary
distance functions, then `F '' interior M` is a neighbourhood of `F x₀` for each interior `x₀`. -/
theorem yi_image_mem_nhds {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hMc : IsCompact M) (hMU : M ⊆ U) {F : Ed d → Ed d}
    (hF : ∀ x ∈ interior M, F x ∈ interior M) (hFd : ∀ x ∈ interior M, DifferentiableAt ℝ F x)
    (hbd : ∀ x ∈ interior M, ∀ p ∈ frontier M,
      metricPolarCalib hG2 hR U p (F x) = metricPolarCalib hG1 hR U p x)
    {x0 : Ed d} (hx0 : x0 ∈ interior M) : F '' interior M ∈ 𝓝 (F x0) := by
  have hfrM : frontier M ⊆ M := hMc.isClosed.frontier_subset
  have hxp : ∀ x ∈ interior M, ∀ p ∈ frontier M, x ≠ p := fun x hx p hp h => hp.2 (h ▸ hx)
  set y0 := F x0 with hy0
  have hy0i : y0 ∈ interior M := hF x0 hx0
  -- boundary points whose arrival covectors at `x0` are positive multiples of the standard basis
  set e : Fin d → Ed d := fun i => EuclideanSpace.single i 1 with he
  have he0 : ∀ i, e i ≠ 0 := fun i h => by simpa [he] using congrArg norm h
  set n : Fin d → ℝ := fun i => metricNorm G1 x0 (e i) with hn
  have hnpos : ∀ i, 0 < n i := fun i => metricNorm_pos hG1 (he0 i)
  have hcov := yi_lemma21_cosphere hG1 hR hU1 hMc hMU hx0
  have hα : ∀ i, (n i)⁻¹ • e i ∈ (fun p => metricArrCovector hG1 hR U p x0) '' frontier M := by
    intro i
    rw [hcov]
    change metricNorm G1 x0 ((n i)⁻¹ • e i) = 1
    rw [metricNorm_smul x0 (e i) (inv_nonneg.2 (hnpos i).le)]
    exact inv_mul_cancel₀ (hnpos i).ne'
  choose p hp hpη using hα
  have hpU : ∀ i, p i ∈ U := fun i => hMU (hfrM (hp i))
  set f : Ed d → (Fin d → ℝ) := fun x i => metricPolarCalib hG1 hR U (p i) x with hfdef
  set h : Ed d → (Fin d → ℝ) := fun y i => metricPolarCalib hG2 hR U (p i) y with hhdef
  set L1 : Ed d →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i => innerSL ℝ (metricArrCovector hG1 hR U (p i) x0) with hL1def
  set L2 : Ed d →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i => innerSL ℝ (metricArrCovector hG2 hR U (p i) y0) with hL2def
  have hf : HasStrictFDerivAt f L1 x0 := hasStrictFDerivAt_pi.2 fun i =>
    hasStrictFDerivAt_metricPolarCalib_arr hG1 hR hU1 (hpU i) (hMU (interior_subset hx0))
      (hxp x0 hx0 _ (hp i))
  have hh : HasStrictFDerivAt h L2 y0 := hasStrictFDerivAt_pi.2 fun i =>
    hasStrictFDerivAt_metricPolarCalib_arr hG2 hR hU2 (hpU i) (hMU (interior_subset hy0i))
      (hxp y0 hy0i _ (hp i))
  -- `L1` is onto
  have hL1s : Surjective L1 := by
    intro w
    refine ⟨WithLp.toLp 2 (fun j => n j * w j), funext fun i => ?_⟩
    simp only [hL1def, ContinuousLinearMap.pi_apply, innerSL_apply_apply, hpη i, he,
      inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
      RCLike.conj_to_real]
    field_simp [(hnpos i).ne']
  -- `f = h ∘ F` near `x0`, so `L1 = L2 ∘ dF`, so `L2` is onto, hence bijective
  have hfh : ∀ x ∈ interior M, f x = h (F x) := fun x hx =>
    funext fun i => (hbd x hx (p i) (hp i)).symm
  have hcomp : HasFDerivAt (h ∘ F) (L2.comp (fderiv ℝ F x0)) x0 :=
    hh.hasFDerivAt.comp x0 (hFd x0 hx0).hasFDerivAt
  have hcomp' : HasFDerivAt (h ∘ F) L1 x0 := by
    refine hf.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds hx0] with x hx using (hfh x hx).symm
  have hLeq : L1 = L2.comp (fderiv ℝ F x0) := hcomp'.unique hcomp
  have hL2s : Surjective L2 := by
    intro w
    obtain ⟨v, rfl⟩ := hL1s w
    exact ⟨fderiv ℝ F x0 v, by rw [hLeq]; rfl⟩
  have hrank : Module.finrank ℝ (Ed d) = Module.finrank ℝ (Fin d → ℝ) := by
    simp [finrank_euclideanSpace]
  have hL2i : Injective L2 :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (L2 : Ed d →ₗ[ℝ] _))
      hrank).2 hL2s
  set E2 : Ed d ≃L[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.ofBijective (L2 : Ed d →ₗ[ℝ] (Fin d → ℝ)) ⟨hL2i, hL2s⟩).toContinuousLinearEquiv
    with hE2
  have hE2c : ((E2 : Ed d →L[ℝ] (Fin d → ℝ))) = L2 := ContinuousLinearMap.ext fun _ => rfl
  have hh' : HasStrictFDerivAt h (E2 : Ed d →L[ℝ] (Fin d → ℝ)) y0 := by rw [hE2c]; exact hh
  -- local injectivity of `h` near `y0`, openness of `f` at `x0`
  have hleft := hh'.eventually_left_inverse
  set V := {y | hh'.localInverse h _ y0 (h y) = y} with hVdef
  have hV : V ∈ 𝓝 y0 := hleft
  have hN : interior M ∩ F ⁻¹' V ∈ 𝓝 x0 :=
    inter_mem (isOpen_interior.mem_nhds hx0) ((hFd x0 hx0).continuousAt.preimage_mem_nhds hV)
  have hmap := hf.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hL1s)
  have hfN : f '' (interior M ∩ F ⁻¹' V) ∈ 𝓝 (h y0) := by
    rw [← hfh x0 hx0, ← hmap]; exact image_mem_map hN
  have hhN := hh.continuousAt.preimage_mem_nhds hfN
  filter_upwards [hhN, hV] with y hy hyV
  obtain ⟨x, hxN, hfx⟩ := hy
  refine ⟨x, hxN.1, ?_⟩
  have hFxV : F x ∈ V := hxN.2
  have e1 : h (F x) = h y := by rw [← hfh x hxN.1]; exact hfx
  have := congrArg (hh'.localInverse h _ y0) e1
  simp only [hVdef, mem_ofPred_eq] at hFxV hyV
  rw [hFxV, hyV] at this
  exact this

open Classical in
/-- **The extension of `F` to `M`**: `F` on the interior, the identity elsewhere. -/
noncomputable def yiExtend (M : Set (Ed d)) (F : Ed d → Ed d) (x : Ed d) : Ed d :=
  if x ∈ interior M then F x else x

include hG1 hG2 in
/-- **`F` is onto the interior and extends to `M` with `F = id` on `Σ`** (Yi, end of §3.4).
Let `U` be simple for both cometrics, `M ⊆ U` compact with connected interior, and let `F` map the
interior of `M` injectively into itself, be differentiable there and preserve every boundary
distance function, `d₂(p, F x) = d₁(p, x)`. Then `F` is onto the interior of `M`, and `F`
extended by the identity on `Σ = ∂M` is continuous on `M` and a bijection of `M`. -/
theorem yi_theorem1_onto_extend {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hMc : IsCompact M) (hMU : M ⊆ U)
    (hΩc : IsPreconnected (interior M)) {F : Ed d → Ed d}
    (hF : ∀ x ∈ interior M, F x ∈ interior M) (hFd : ∀ x ∈ interior M, DifferentiableAt ℝ F x)
    (hbd : ∀ x ∈ interior M, ∀ p ∈ frontier M,
      metricPolarCalib hG2 hR U p (F x) = metricPolarCalib hG1 hR U p x)
    (hinj : InjOn F (interior M)) :
    F '' interior M = interior M ∧ ContinuousOn (yiExtend M F) M ∧
      (∀ p ∈ frontier M, yiExtend M F p = p) ∧ BijOn (yiExtend M F) M M := by
  have hxp : ∀ x ∈ interior M, ∀ p ∈ frontier M, x ≠ p := fun x hx p hp h => hp.2 (h ▸ hx)
  have hFe_int : ∀ x ∈ interior M, yiExtend M F x = F x := fun x hx => by
    simp [yiExtend, hx]
  have hFe_out : ∀ x ∉ interior M, yiExtend M F x = x := fun x hx => by
    simp [yiExtend, hx]
  -- continuity of the extension
  have hcont : ContinuousOn (yiExtend M F) M := by
    intro z hz
    by_cases hzi : z ∈ interior M
    · have heq : F =ᶠ[𝓝 z] yiExtend M F := by
        filter_upwards [isOpen_interior.mem_nhds hzi] with x hx using (hFe_int x hx).symm
      exact ((hFd z hzi).continuousAt.congr heq).continuousWithinAt
    · have hzf : z ∈ frontier M := ⟨subset_closure hz, hzi⟩
      rw [ContinuousWithinAt, hFe_out z hzi, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδK⟩ := exists_dist_lt_of_metricPolarCalib_lt hG2 hR hU2 hMc hMU (hMU hz) hε
      obtain ⟨η, hη, hηr⟩ := Metric.tendsto_nhdsWithin_nhds.1
        (tendsto_metricPolarCalib_pole hG1 hR hU1 (hMU hz)) δ hδ
      refine ⟨min η ε, lt_min hη hε, fun {w} _ hwd => ?_⟩
      by_cases hwi : w ∈ interior M
      · rw [hFe_int w hwi]
        have h1 := hηr (mem_compl_singleton_iff.2 (hxp w hwi z hzf))
          (lt_of_lt_of_le hwd (min_le_left _ _))
        rw [Real.dist_eq, sub_zero] at h1
        refine hδK (F w) (interior_subset (hF w hwi)) (hxp _ (hF w hwi) z hzf) ?_
        rw [hbd w hwi z hzf]
        exact lt_of_abs_lt h1
      · rw [hFe_out w hwi]
        exact lt_of_lt_of_le hwd (min_le_right _ _)
  -- the image of the interior is open and relatively closed in the interior
  have hSo : IsOpen (F '' interior M) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact yi_image_mem_nhds hG1 hG2 hR hU1 hU2 hMc hMU hF hFd hbd hx)
  have hC : IsClosed (yiExtend M F '' M) := (hMc.image_of_continuousOn hcont).isClosed
  have hsub : F '' interior M ⊆ yiExtend M F '' M := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, interior_subset hx, hFe_int x hx⟩
  have hS : F '' interior M = interior M := by
    refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hF x hx) ?_
    rcases (interior M).eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
    · rw [h0]; exact empty_subset _
    refine hΩc.subset_of_closure_inter_subset hSo ⟨F x0, hF x0 hx0, x0, hx0, rfl⟩ ?_
    rintro y ⟨hyc, hyi⟩
    obtain ⟨z, -, rfl⟩ := hC.closure_subset_iff.2 hsub hyc
    by_cases hzi : z ∈ interior M
    · exact ⟨z, hzi, (hFe_int z hzi).symm⟩
    · rw [hFe_out z hzi] at hyi
      exact absurd hyi hzi
  refine ⟨hS, hcont, fun p hp => hFe_out p hp.2, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxi : x ∈ interior M
    · rw [hFe_int x hxi]; exact interior_subset (hF x hxi)
    · rw [hFe_out x hxi]; exact hx
  · intro x _ x' _ he
    by_cases hxi : x ∈ interior M <;> by_cases hxi' : x' ∈ interior M
    · rw [hFe_int x hxi, hFe_int x' hxi'] at he
      exact hinj hxi hxi' he
    · rw [hFe_int x hxi, hFe_out x' hxi'] at he
      exact absurd (he ▸ hF x hxi) hxi'
    · rw [hFe_out x hxi, hFe_int x' hxi'] at he
      exact absurd (he.symm ▸ hF x' hxi') hxi
    · rwa [hFe_out x hxi, hFe_out x' hxi'] at he
  · intro y hy
    by_cases hyi : y ∈ interior M
    · rw [← hS] at hyi
      obtain ⟨x, hx, rfl⟩ := hyi
      exact ⟨x, interior_subset hx, hFe_int x hx⟩
    · exact ⟨y, hy, hFe_out y hyi⟩

include hG1 hG2 in
/-- **Yi's Theorem 1 (ii) ⇒ (i), from Prop 3.2 over `Σ` and the collar.** With
`yi_theorem1_interior`'s hypotheses, Prop 3.4's conclusion taken in the matched-ray form
(`YiOnMatchedRays`): on the interior `F` preserves the boundary distance functions, `dF` is a
linear isometry, `F` is injective and distance preserving; `F` is onto the interior; and `F`
extended by the identity on `Σ` is a continuous bijection of `M`. -/
theorem yi_theorem1_full {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hMc : IsCompact M) (hMU : M ⊆ U)
    (hM1 : IsMetricConvexIn hG1 hR U M) (hM2 : IsMetricConvexIn hG2 hR U M)
    {g1 g2 : AnisoMatR d} (hg1 : ∀ x v, (g1 x).mulVec (G1 x v).ofLp = v.ofLp)
    (hg2 : ∀ x v, (g2 x).mulVec (G2 x v).ofLp = v.ofLp)
    (hΩc : IsPreconnected (interior M)) (hS : IsPreconnected (frontier M))
    (hcov : IsChartCovered (frontier M)) {p0 : Ed d} (hp0 : p0 ∈ frontier M)
    {F : Ed d → Ed d} (hF : ∀ x ∈ interior M, F x ∈ interior M)
    (hFd : ∀ x ∈ interior M, DifferentiableAt ℝ F x)
    (hcrit : YiOnMatchedRays hG1 hG2 hR U M F) (hcol : YiCollar hG1 hG2 hR U M F p0) :
    (∀ x ∈ interior M, ∀ p ∈ frontier M,
        metricPolarCalib hG2 hR U p (F x) = metricPolarCalib hG1 hR U p x) ∧
      (∀ x ∈ interior M, ∀ α, metricNorm G1 x (ContinuousLinearMap.adjoint (fderiv ℝ F x) α) =
        metricNorm G2 (F x) α) ∧
      (∀ x ∈ interior M, ∀ x' ∈ interior M, x ≠ x' →
        F x ≠ F x' ∧ metricPolarCalib hG2 hR U (F x') (F x) = metricPolarCalib hG1 hR U x' x) ∧
      F '' interior M = interior M ∧ ContinuousOn (yiExtend M F) M ∧
      (∀ p ∈ frontier M, yiExtend M F p = p) ∧ BijOn (yiExtend M F) M M := by
  obtain ⟨h1, h2, h3⟩ := yi_theorem1_interior_tangent hG1 hG2 hR hU1 hU2 hMc hMU hM1 hM2 hg1 hg2
    hΩc hS hcov hp0 hF hFd (yiTangentCritical_of_onMatchedRays hG1 hG2 hR hU1 hU2 hMc hMU hcrit)
    hcol
  have hinj : InjOn F (interior M) := fun x hx x' hx' he => by
    by_contra hne
    exact (h3 x hx x' hx' hne).1 he
  exact ⟨h1, h2, h3, yi_theorem1_onto_extend hG1 hG2 hR hU1 hU2 hMc hMU hΩc hF hFd h1 hinj⟩

end Extend

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
