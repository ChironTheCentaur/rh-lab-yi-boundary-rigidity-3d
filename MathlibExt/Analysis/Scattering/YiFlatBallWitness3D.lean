/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiTheorem1Final3D
public import MathlibExt.Analysis.Scattering.MetricBoundaryDistanceFlat3D
public import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

/-!
# The hypotheses of Yi's Theorem 1 hold together: the flat unit ball

`yi_theorem1_main` (Yi, arXiv 2612.02842, Theorem 1, (ii) ⇒ (i)) has many hypotheses. This file
shows they can all hold at once: for `G₁ = G₂ = I` (the Euclidean metric), `R = 2`,
`U = B(0, 3/2)`, `M = B̄(0, 1)`, the defining function `h = 1 - ‖x‖²` and `p₀ = e₀`, every
hypothesis of `yi_theorem1_main` is proved, and the theorem is applied
(`yi_theorem1_main_flat_ball`).

* `isMetricSimpleOn_flat`: `U` is simple for the flat metric (`exp_p ξ = p + ξ`).
* `isMetricConvexIn_flat`: `M` is convex in `U`.
* `sphChart`: immersed `C³` charts of the unit sphere, `w ↦ (p + A w) / ‖p + A w‖` with
  `A : ℝ² ≅ p^⊥`; they cover the sphere (`isImmersedChartCovered_sphere`).
* `yiCondII_flat`: Yi's condition (ii) in every immersed chart. At a critical point the two
  initial covectors agree, so `x`, `y` and `p` are collinear and, by the triangle inequality,
  `p` is a global maximum or minimum of `R(x, y, ·) = ‖y - ·‖ - ‖x - ·‖`; the second-order
  necessary condition gives the sign of the chart Hessian.

This is a check that the hypotheses are consistent, not a new case of the theorem: here the two
metrics are equal.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Calculus.DefiningFunction
open MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

namespace YiFlatBall

/-! ## The flat metric on `U = B(0, 3/2)`, cut off at `R = 2` -/

theorem flatR_pos : (0 : ℝ) < 2 := two_pos

variable {d : ℕ}

lemma metricNorm_flat (p ξ : Ed d) : metricNorm (flatCometric d) p ξ = ‖ξ‖ := by
  simp [metricNorm, flatCometric, Real.sqrt_sq (norm_nonneg _)]

/-- A segment of `U` from `p` is the flat exponential. -/
lemma flat_exp_seg {p ξ : Ed d} (hp : p ∈ ball (0 : Ed d) (3 / 2))
    (hseg : ∀ s ∈ Ioc (0 : ℝ) 1, p + s • ξ ∈ ball (0 : Ed d) (3 / 2)) :
    metricExp (isCometric_flat d) flatR_pos p ξ = p + ξ := by
  refine metricExp_flat flatR_pos fun s hs => ?_
  rcases hs.1.lt_or_eq with h | h
  · exact (mem_ball_zero_iff.1 (hseg s ⟨h, hs.2⟩)).le.trans (by norm_num)
  · subst h
    simpa using (mem_ball_zero_iff.1 hp).le.trans (by norm_num)

/-- **Bootstrap:** a covector of the polar domain has its whole segment in `U`. -/
lemma seg_of_mem_polarDomain {p ξ : Ed d} (hp : p ∈ ball (0 : Ed d) (3 / 2))
    (hξ : ξ ∈ metricPolarDomain (isCometric_flat d) flatR_pos p (ball 0 (3 / 2))) :
    ∀ s ∈ Icc (0 : ℝ) 1, p + s • ξ ∈ ball (0 : Ed d) (3 / 2) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s1, hs1, hs1n⟩ := hcon
  have hcont : Continuous fun s : ℝ => ‖p + s • ξ‖ := by fun_prop
  set A : Set ℝ := Icc (0 : ℝ) 1 ∩ {s | 3 / 2 ≤ ‖p + s • ξ‖} with hA
  have hAne : A.Nonempty := ⟨s1, hs1, by simpa [mem_ball_zero_iff] using hs1n⟩
  have hAc : IsClosed A := isClosed_Icc.inter (isClosed_le continuous_const hcont)
  have hAb : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
  set s0 := sInf A with hs0
  have hs0A : s0 ∈ A := hAc.csInf_mem hAne hAb
  have hp' : ‖p‖ < 3 / 2 := mem_ball_zero_iff.1 hp
  have hs0pos : 0 < s0 := by
    rcases hs0A.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hs0A.2
      rw [← h] at this
      simp only [mem_ofPred_eq, zero_smul, add_zero] at this
      linarith
  have hbelow : ∀ t ∈ Ico (0 : ℝ) s0, ‖p + t • ξ‖ < 3 / 2 := by
    intro t ht
    by_contra hc
    push Not at hc
    have : s0 ≤ t := csInf_le hAb ⟨⟨ht.1, ht.2.le.trans hs0A.1.2⟩, hc⟩
    linarith [ht.2]
  have hle : ‖p + s0 • ξ‖ ≤ 3 / 2 := by
    have ht : Tendsto (fun t : ℝ => ‖p + t • ξ‖) (𝓝[<] s0) (𝓝 ‖p + s0 • ξ‖) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hs0pos] with t ht' using (hbelow t ⟨ht'.1.le, ht'.2⟩).le
  have hexp : metricExp (isCometric_flat d) flatR_pos p (s0 • ξ) = p + s0 • ξ := by
    refine metricExp_flat flatR_pos fun t ht => ?_
    rw [smul_smul]
    rcases ht.2.lt_or_eq with h | h
    · exact (hbelow _ ⟨mul_nonneg ht.1 hs0pos.le, mul_lt_of_lt_one_left hs0pos h⟩).le.trans
        (by norm_num)
    · rw [h, one_mul]; linarith
  have hmem := hξ.2 s0 ⟨hs0pos, hs0A.1.2⟩
  rw [hexp, mem_ball_zero_iff] at hmem
  have h2 : 3 / 2 ≤ ‖p + s0 • ξ‖ := hs0A.2
  linarith

lemma mem_polarDomain_flat {p ξ : Ed d} (hp : p ∈ ball (0 : Ed d) (3 / 2)) :
    ξ ∈ metricPolarDomain (isCometric_flat d) flatR_pos p (ball 0 (3 / 2)) ↔
      ξ ≠ 0 ∧ ∀ s ∈ Ioc (0 : ℝ) 1, p + s • ξ ∈ ball (0 : Ed d) (3 / 2) := by
  constructor
  · intro h
    exact ⟨h.1, fun s hs => seg_of_mem_polarDomain hp h s ⟨hs.1.le, hs.2⟩⟩
  · rintro ⟨h0, hseg⟩
    refine ⟨h0, fun s hs => ?_⟩
    rw [flat_exp_seg hp (fun t ht => ?_)]
    · exact hseg s hs
    · rw [smul_smul]
      exact hseg _ ⟨mul_pos ht.1 hs.1, (mul_le_of_le_one_left hs.1.le ht.2).trans hs.2⟩

lemma exp_polar_flat {p ξ : Ed d} (hp : p ∈ ball (0 : Ed d) (3 / 2))
    (hξ : ξ ∈ metricPolarDomain (isCometric_flat d) flatR_pos p (ball 0 (3 / 2))) :
    metricExp (isCometric_flat d) flatR_pos p ξ = p + ξ :=
  flat_exp_seg hp fun s hs => ((mem_polarDomain_flat hp).1 hξ).2 s hs

lemma sub_mem_polarDomain_flat {p y : Ed d} (hp : p ∈ ball (0 : Ed d) (3 / 2))
    (hy : y ∈ ball (0 : Ed d) (3 / 2)) (hyp : y ≠ p) :
    y - p ∈ metricPolarDomain (isCometric_flat d) flatR_pos p (ball 0 (3 / 2)) := by
  refine (mem_polarDomain_flat hp).2 ⟨sub_ne_zero.2 hyp, fun s hs => ?_⟩
  have := (convex_ball (0 : Ed d) (3 / 2)) hp hy (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s) hs.1.le
    (by ring)
  convert this using 1
  rw [smul_sub, sub_smul, one_smul]; abel

/-- **`U = B(0, 3/2)` is simple for the flat metric.** -/
theorem isMetricSimpleOn_flat :
    IsMetricSimpleOn (isCometric_flat d) flatR_pos (ball (0 : Ed d) (3 / 2)) where
  isOpen := isOpen_ball
  subset_ball := ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  bijOn := fun p hp => by
    refine ⟨fun ξ hξ => ?_, fun ξ hξ ξ' hξ' he => ?_, fun y hy => ?_⟩
    · rw [exp_polar_flat hp hξ]
      have h := (mem_polarDomain_flat hp).1 hξ
      refine ⟨by simpa using h.2 1 ⟨one_pos, le_rfl⟩, ?_⟩
      simpa using h.1
    · rw [exp_polar_flat hp hξ, exp_polar_flat hp hξ'] at he
      exact add_left_cancel he
    · have hm := sub_mem_polarDomain_flat hp hy.1 hy.2
      refine ⟨y - p, hm, ?_⟩
      rw [exp_polar_flat hp hm]; abel
  surj := fun p hp ξ hξ => by
    have hseg := seg_of_mem_polarDomain hp hξ
    have heq : metricExp (isCometric_flat d) flatR_pos p =ᶠ[𝓝 ξ] fun ξ' => p + ξ' := by
      filter_upwards [ball_mem_nhds ξ (by norm_num : (0 : ℝ) < 1 / 2)] with ξ' hξ'
      refine metricExp_flat flatR_pos fun s hs => ?_
      have h1 : ‖p + s • ξ‖ < 3 / 2 := mem_ball_zero_iff.1 (hseg s hs)
      have h2 : ‖s • (ξ' - ξ)‖ < 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        have : ‖ξ' - ξ‖ < 1 / 2 := by simpa [dist_eq_norm] using hξ'
        nlinarith [norm_nonneg (ξ' - ξ), hs.2]
      calc ‖p + s • ξ'‖ = ‖(p + s • ξ) + s • (ξ' - ξ)‖ := by
            congr 1; rw [smul_sub]; abel
        _ ≤ ‖p + s • ξ‖ + ‖s • (ξ' - ξ)‖ := norm_add_le _ _
        _ ≤ 2 := by linarith
    rw [heq.fderiv_eq, fderiv_const_add, fderiv_fun_id]
    exact surjective_id

lemma invFunOn_flat {p y : Ed d} (hp : p ∈ ball (0 : Ed d) (3 / 2))
    (hy : y ∈ ball (0 : Ed d) (3 / 2)) (hyp : y ≠ p) :
    invFunOn (metricExp (isCometric_flat d) flatR_pos p)
      (metricPolarDomain (isCometric_flat d) flatR_pos p (ball 0 (3 / 2))) y = y - p := by
  have hB := (isMetricSimpleOn_flat (d := d)).bijOn p hp
  have hm := sub_mem_polarDomain_flat hp hy hyp
  have hy' : y ∈ ball (0 : Ed d) (3 / 2) \ {p} := ⟨hy, hyp⟩
  refine hB.injOn (hB.surjOn.mapsTo_invFunOn hy') hm ?_
  rw [hB.surjOn.rightInvOn_invFunOn hy', exp_polar_flat hp hm]; abel

/-- The flat polar distance is the Euclidean distance. -/
lemma metricPolarCalib_flat {p y : Ed d} (hp : p ∈ ball (0 : Ed d) (3 / 2))
    (hy : y ∈ ball (0 : Ed d) (3 / 2)) (hyp : y ≠ p) :
    metricPolarCalib (isCometric_flat d) flatR_pos (ball 0 (3 / 2)) p y = ‖y - p‖ := by
  rw [metricPolarCalib, invFunOn_flat hp hy hyp, metricNorm_flat]

/-- The flat initial covector is the unit vector from `p` to `y`. -/
lemma metricInitCovector_flat {p y : Ed d} (hp : p ∈ ball (0 : Ed d) (3 / 2))
    (hy : y ∈ ball (0 : Ed d) (3 / 2)) (hyp : y ≠ p) :
    metricInitCovector (isCometric_flat d) flatR_pos (ball 0 (3 / 2)) p y =
      ‖y - p‖⁻¹ • (y - p) := by
  rw [metricInitCovector, invFunOn_flat hp hy hyp, metricDir, metricNorm_flat]

lemma flatCometric_apply (p v : Ed d) : flatCometric d p v = v := rfl

/-- **`M = B̄(0, 1)` is convex in `U`.** -/
theorem isMetricConvexIn_flat :
    IsMetricConvexIn (isCometric_flat d) flatR_pos (ball (0 : Ed d) (3 / 2))
      (closedBall 0 1) := by
  intro y hy ζ hζ hx s hs
  have hyU : y ∈ ball (0 : Ed d) (3 / 2) :=
    closedBall_subset_ball (by norm_num) hy
  have hseg := seg_of_mem_polarDomain hyU hζ
  rw [exp_polar_flat hyU hζ] at hx
  rw [flat_exp_seg hyU (fun t ht => by
    rw [smul_smul]
    exact hseg _ ⟨mul_nonneg ht.1.le hs.1.le, (mul_le_of_le_one_left hs.1.le ht.2).trans hs.2⟩)]
  have := (convex_closedBall (0 : Ed d) 1) hy hx (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s)
    hs.1.le (by ring)
  convert this using 1
  rw [smul_add, sub_smul, one_smul]; abel

/-! ## The unit sphere: defining function and charts -/

/-- The defining function `h = 1 - ‖x‖²` of `B̄(0, 1)`. -/
noncomputable def hball : Ed 3 → ℝ := fun x => 1 - ‖x‖ ^ 2

lemma contDiff_hball : ContDiff ℝ (⊤ : ℕ∞) hball :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

lemma hasFDerivAt_hball (x : Ed 3) :
    HasFDerivAt hball (0 - 2 • innerSL ℝ x) x :=
  (hasFDerivAt_const (1 : ℝ) x).sub (hasStrictFDerivAt_norm_sq x).hasFDerivAt

lemma fderiv_hball_apply (x u : Ed 3) : fderiv ℝ hball x u = -(2 * ⟪x, u⟫) := by
  rw [(hasFDerivAt_hball x).fderiv]
  simp [two_smul]
  ring

lemma yiN_hball (x : Ed 3) : yiN hball x = (-2 : ℝ) • x := by
  refine ext_inner_right ℝ fun u => ?_
  rw [inner_yiN, fderiv_hball_apply, real_inner_smul_left]
  ring

lemma fderiv_hball_ne_zero {x : Ed 3} (hx : ‖x‖ = 1) : fderiv ℝ hball x ≠ 0 := by
  intro h
  have := congrArg (fun L : Ed 3 →L[ℝ] ℝ => L x) h
  simp only [fderiv_hball_apply, real_inner_self_eq_norm_sq, hx,
    zero_apply] at this
  norm_num at this

lemma hball_eq_zero {x : Ed 3} (hx : x ∈ sphere (0 : Ed 3) 1) : hball x = 0 := by
  simp [hball, mem_sphere_zero_iff_norm.1 hx]

/-- In every immersed chart of the sphere, a vector normal to the chart's range is a multiple of
the base point. -/
theorem sphere_normal {φ : Ed 2 → Ed 3} {V : Set (Ed 2)}
    (hφ : IsImmersedChartOn (sphere (0 : Ed 3) 1) φ V) {w : Ed 2} (hw : w ∈ V) {v : Ed 3}
    (hv : ∀ u, ⟪v, fderiv ℝ φ w u⟫ = 0) : ∃ c : ℝ, v = c • φ w := by
  have hp1 : ‖φ w‖ = 1 := mem_sphere_zero_iff_norm.1 (hφ.2.2.1 ⟨w, hw, rfl⟩)
  have hL := fderiv_hball_ne_zero hp1
  have hφd : DifferentiableAt ℝ φ w := (hφ.1.differentiable (by norm_num)) w
  have hhd : DifferentiableAt ℝ hball (φ w) := (hasFDerivAt_hball _).differentiableAt
  have h0 : ∀ᶠ w' in 𝓝 w, hball (φ w') = 0 := by
    filter_upwards [hφ.2.1.mem_nhds hw] with w' hw' using hball_eq_zero (hφ.2.2.1 ⟨w', hw', rfl⟩)
  have hrange := range_eq_ker_of_finrank (hφ.2.2.2 w hw) hL (by simp)
    (range_fderiv_le_ker hφd hhd h0)
  obtain ⟨c, hc⟩ := exists_eq_smul_of_ker_le (f := innerSL ℝ v) hL fun u hu => by
    have hu' : u ∈ LinearMap.range (fderiv ℝ φ w : Ed 2 →ₗ[ℝ] Ed 3) := by
      rw [hrange]; exact hu
    obtain ⟨u', rfl⟩ := hu'
    simpa using hv u'
  refine ⟨-(2 * c), ext_inner_right ℝ fun u => ?_⟩
  have := congrArg (fun L : Ed 3 →L[ℝ] ℝ => L u) hc
  simp only [innerSL_apply_apply, smul_apply, fderiv_hball_apply,
    smul_eq_mul] at this
  rw [this, real_inner_smul_left]
  ring

/-- Chart ranges are tangent: `⟨φ w, Dφ(w) u⟩ = 0`. -/
theorem sphere_tangent {φ : Ed 2 → Ed 3} {V : Set (Ed 2)}
    (hφ : IsImmersedChartOn (sphere (0 : Ed 3) 1) φ V) {w : Ed 2} (hw : w ∈ V) (u : Ed 2) :
    ⟪φ w, fderiv ℝ φ w u⟫ = 0 := by
  have hφd : DifferentiableAt ℝ φ w := (hφ.1.differentiable (by norm_num)) w
  have hhd : DifferentiableAt ℝ hball (φ w) := (hasFDerivAt_hball _).differentiableAt
  have h0 : ∀ᶠ w' in 𝓝 w, hball (φ w') = 0 := by
    filter_upwards [hφ.2.1.mem_nhds hw] with w' hw' using hball_eq_zero (hφ.2.2.1 ⟨w', hw', rfl⟩)
  have := range_fderiv_le_ker hφd hhd h0 ⟨u, rfl⟩
  rw [LinearMap.mem_ker] at this
  change fderiv ℝ hball (φ w) (fderiv ℝ φ w u) = 0 at this
  rw [fderiv_hball_apply] at this
  linarith

instance fact_finrank_three : Fact (Module.finrank ℝ (Ed 3) = 2 + 1) := ⟨by simp⟩

/-- An isometry `ℝ² → p^⊥ ⊆ ℝ³` (zero for `p = 0`). -/
noncomputable def perpA (p : Ed 3) : Ed 2 →L[ℝ] Ed 3 :=
  if hp : p = 0 then 0 else
    (ℝ ∙ p)ᗮ.subtypeL.comp
      ((((stdOrthonormalBasis ℝ (ℝ ∙ p)ᗮ).reindex
        (finCongr (Submodule.finrank_orthogonal_span_singleton hp))).repr.symm :
          Ed 2 ≃ₗᵢ[ℝ] (ℝ ∙ p)ᗮ).toContinuousLinearEquiv : Ed 2 →L[ℝ] (ℝ ∙ p)ᗮ)

lemma perpA_spec {p : Ed 3} (hp : p ≠ 0) :
    (∀ w, ⟪p, perpA p w⟫ = 0) ∧ Injective (perpA p) ∧
      ∀ u, ⟪p, u⟫ = 0 → ∃ w, perpA p w = u := by
  set e : Ed 2 ≃ₗᵢ[ℝ] (ℝ ∙ p)ᗮ := ((stdOrthonormalBasis ℝ (ℝ ∙ p)ᗮ).reindex
    (finCongr (Submodule.finrank_orthogonal_span_singleton hp))).repr.symm with he
  have hA : ∀ w, perpA p w = (e w : Ed 3) := fun w => by
    simp only [perpA, hp, ↓reduceDIte, he]
    rfl
  refine ⟨fun w => ?_, fun w w' h => ?_, fun u hu => ?_⟩
  · rw [hA]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (e w).2
  · rw [hA, hA] at h; exact e.injective (Subtype.ext h)
  · refine ⟨e.symm ⟨u, Submodule.mem_orthogonal_singleton_iff_inner_right.2 hu⟩, ?_⟩
    rw [hA]; simp

/-- The radial-projection chart of the sphere at `p`: `w ↦ (p + A w) / ‖p + A w‖`. -/
noncomputable def sphChart (p : Ed 3) (w : Ed 2) : Ed 3 :=
  ‖p + perpA p w‖⁻¹ • (p + perpA p w)

section Chart

variable {p : Ed 3} (hp1 : ‖p‖ = 1)
include hp1

lemma ne_zero_of_norm_one : p ≠ 0 := by
  rintro rfl; simp at hp1

lemma inner_base (w : Ed 2) : ⟪p, p + perpA p w⟫ = 1 := by
  rw [inner_add_right, (perpA_spec (ne_zero_of_norm_one hp1)).1, real_inner_self_eq_norm_sq, hp1]
  norm_num

lemma base_ne_zero (w : Ed 2) : p + perpA p w ≠ 0 := by
  intro h
  have := inner_base hp1 w
  rw [h, inner_zero_right] at this
  norm_num at this

lemma norm_sphChart (w : Ed 2) : ‖sphChart p w‖ = 1 := by
  rw [sphChart, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (base_ne_zero hp1 w))]

lemma sphChart_zero : sphChart p 0 = p := by
  simp [sphChart, hp1]

lemma contDiff_sphChart : ContDiff ℝ 3 (sphChart p) := by
  have hg : ContDiff ℝ 3 fun w : Ed 2 => p + perpA p w :=
    contDiff_const.add (perpA p).contDiff
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  have hn : ContDiffAt ℝ 3 (fun w : Ed 2 => ‖p + perpA p w‖) w :=
    hg.contDiffAt.norm ℝ (base_ne_zero hp1 w)
  exact (hn.inv (norm_ne_zero_iff.2 (base_ne_zero hp1 w))).smul hg.contDiffAt

/-- The left inverse `q ↦ q / ⟨p, q⟩ - p` of the chart, onto `A w`. -/
lemma sphChart_leftInv (w : Ed 2) :
    ⟪p, sphChart p w⟫⁻¹ • sphChart p w - p = perpA p w := by
  have hn : ‖p + perpA p w‖ ≠ 0 := norm_ne_zero_iff.2 (base_ne_zero hp1 w)
  have hi : ⟪p, sphChart p w⟫ = ‖p + perpA p w‖⁻¹ := by
    rw [sphChart, real_inner_smul_right, inner_base hp1, mul_one]
  rw [hi, inv_inv, sphChart, smul_smul, mul_inv_cancel₀ hn, one_smul]; abel

lemma injective_fderiv_sphChart (w : Ed 2) : Injective (fderiv ℝ (sphChart p) w) := by
  set L : Ed 3 → Ed 3 := fun q => ⟪p, q⟫⁻¹ • q - p
  have hi : ⟪p, sphChart p w⟫ ≠ 0 := by
    rw [sphChart, real_inner_smul_right, inner_base hp1, mul_one]
    exact inv_ne_zero (norm_ne_zero_iff.2 (base_ne_zero hp1 w))
  have hLd : DifferentiableAt ℝ L (sphChart p w) :=
    (((differentiableAt_const p).inner ℝ differentiableAt_id).inv hi).smul
      differentiableAt_id |>.sub_const p
  have hφd : DifferentiableAt ℝ (sphChart p) w :=
    (contDiff_sphChart hp1).differentiable (by norm_num) w
  have hcomp : L ∘ sphChart p = ⇑(perpA p) := funext fun w' => sphChart_leftInv hp1 w'
  have hfd := fderiv_comp w hLd hφd
  rw [hcomp, ContinuousLinearMap.fderiv] at hfd
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have : perpA p v = 0 := by
    rw [hfd, ContinuousLinearMap.comp_apply, hv, map_zero]
  exact (perpA_spec (ne_zero_of_norm_one hp1)).2.1 (this.trans (map_zero _).symm)

lemma isImmersedChartOn_sphChart :
    IsImmersedChartOn (sphere (0 : Ed 3) 1) (sphChart p) univ :=
  ⟨contDiff_sphChart hp1, isOpen_univ,
    fun _ ⟨w, _, hw⟩ => hw ▸ mem_sphere_zero_iff_norm.2 (norm_sphChart hp1 w),
    fun w _ => injective_fderiv_sphChart hp1 w⟩

/-- The chart covers the open hemisphere `⟨p, q⟩ > 0`. -/
lemma sphChart_cover {q : Ed 3} (hq : q ∈ sphere (0 : Ed 3) 1) (hpq : 0 < ⟪p, q⟫) :
    q ∈ sphChart p '' univ := by
  have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  set c := ⟪p, q⟫
  have hu : ⟪p, c⁻¹ • q - p⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp1,
      inv_mul_cancel₀ hpq.ne']
    norm_num
  obtain ⟨w, hw⟩ := (perpA_spec (ne_zero_of_norm_one hp1)).2.2 _ hu
  refine ⟨w, mem_univ _, ?_⟩
  have hg : p + perpA p w = c⁻¹ • q := by rw [hw]; abel
  rw [sphChart, hg, norm_smul, norm_inv, Real.norm_of_nonneg hpq.le, hq1, mul_one, inv_inv,
    smul_smul, mul_inv_cancel₀ hpq.ne', one_smul]

end Chart

/-- **The unit sphere is covered by immersed `C³` charts on preconnected domains.** -/
theorem isImmersedChartCovered_sphere : IsImmersedChartCovered (sphere (0 : Ed 3) 1) := by
  intro p hp
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
  refine ⟨sphChart p, univ, isImmersedChartOn_sphChart hp1, isPreconnected_univ, 0, mem_univ _,
    sphChart_zero hp1, {q | 0 < ⟪p, q⟫}, ?_, fun q hq => sphChart_cover hp1 hq.2 hq.1⟩
  refine (isOpen_lt continuous_const (continuous_const.inner continuous_id)).mem_nhds ?_
  change 0 < ⟪p, p⟫
  rw [real_inner_self_eq_norm_sq, hp1]; norm_num

/-! ## Strict convexity and Yi's condition (ii) -/

/-- On the unit sphere, `⟨p, x⟩ < 1` for `x ≠ p` in the closed ball. -/
lemma inner_lt_one {p x : Ed 3} (hp1 : ‖p‖ = 1) (hx : ‖x‖ ≤ 1) (hxp : x ≠ p) : ⟪p, x⟫ < 1 := by
  have h := norm_sub_sq_real x p
  have hpos : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
  rw [hp1, real_inner_comm] at h
  nlinarith [norm_nonneg x]

lemma initCov_inner_neg {p x : Ed 3} (hp1 : ‖p‖ = 1) (hx : ‖x‖ ≤ 1) (hxp : x ≠ p) :
    ⟪‖x - p‖⁻¹ • (x - p), p⟫ < 0 := by
  have hpos : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
  rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hp1, real_inner_comm]
  have := inner_lt_one hp1 hx hxp
  have : 0 < ‖x - p‖⁻¹ := inv_pos.2 hpos
  nlinarith

lemma mem_U_of_mem_M {x : Ed 3} (hx : x ∈ closedBall (0 : Ed 3) 1) :
    x ∈ ball (0 : Ed 3) (3 / 2) :=
  closedBall_subset_ball (by norm_num) hx

/-- **Strict convexity of the unit sphere:** every point of the closed ball other than `p` is
seen from `p` along an inward direction. -/
theorem hin_flat {p : Ed 3} (hp : p ∈ sphere (0 : Ed 3) 1) {x : Ed 3}
    (hx : x ∈ closedBall (0 : Ed 3) 1) (hxp : x ≠ p) :
    0 < ⟪yiN hball p, flatCometric 3 p
      (metricInitCovector (isCometric_flat 3) flatR_pos (ball 0 (3 / 2)) p x)⟫ := by
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
  rw [flatCometric_apply, metricInitCovector_flat (mem_U_of_mem_M (sphere_subset_closedBall hp))
    (mem_U_of_mem_M hx) hxp, yiN_hball, real_inner_smul_left, real_inner_comm]
  have := initCov_inner_neg hp1 (mem_closedBall_zero_iff.1 hx) hxp
  linarith

/-- Two unit vectors with negative normal parts that differ by a normal multiple are equal. -/
lemma eq_of_sub_eq_smul {a b p : Ed 3} (hp1 : ‖p‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hap : ⟪a, p⟫ < 0) (hbp : ⟪b, p⟫ < 0) {c : ℝ} (hc : a - b = c • p) : a = b := by
  have hb' : b = a - c • p := by rw [← hc]; abel
  have h1 : ⟪b, p⟫ = ⟪a, p⟫ - c := by
    rw [hb', inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp1]; ring
  have h2 := norm_sub_sq_real a (c • p)
  rw [← hb', hb, ha, norm_smul, hp1, real_inner_smul_right, Real.norm_eq_abs, mul_one,
    sq_abs] at h2
  have hc0 : c = 0 := by
    have : c * (c - 2 * ⟪a, p⟫) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exfalso; linarith
  rw [hc0, zero_smul, sub_eq_zero] at hc
  exact hc

/-- **Yi's condition (ii) for the flat ball, in every immersed chart of the sphere.** -/
theorem yiCondII_flat {φ : Ed 2 → Ed 3} {V : Set (Ed 2)}
    (hφ : IsImmersedChartOn (sphere (0 : Ed 3) 1) φ V) :
    YiCondII (isCometric_flat 3) (isCometric_flat 3) flatR_pos (ball 0 (3 / 2))
      (closedBall 0 1) φ V := by
  intro w hw x hx y hy hxp hyp hcrit
  set p := φ w with hp_def
  have hpS : p ∈ sphere (0 : Ed 3) 1 := hφ.2.2.1 ⟨w, hw, rfl⟩
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hpS
  have hpU := mem_U_of_mem_M (sphere_subset_closedBall hpS)
  have hxU := mem_U_of_mem_M hx
  have hyU := mem_U_of_mem_M hy
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
  have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
  set Rf : Ed 3 → ℝ := fun q => ‖y - q‖ - ‖x - q‖ with hRf
  have hloc : yiR (isCometric_flat 3) (isCometric_flat 3) flatR_pos (ball 0 (3 / 2)) x y
      =ᶠ[𝓝 p] Rf := by
    filter_upwards [isOpen_ball.mem_nhds hpU, isOpen_compl_singleton.mem_nhds hxp.symm,
      isOpen_compl_singleton.mem_nhds hyp.symm] with q hq hqx hqy
    simp only [yiR, Rf]
    rw [metricPolarCalib_flat hq hyU (Ne.symm hqy), metricPolarCalib_flat hq hxU (Ne.symm hqx)]
  -- the critical condition forces equal initial covectors
  have hD := hasFDerivAt_yiR (isCometric_flat 3) (isCometric_flat 3) flatR_pos
    isMetricSimpleOn_flat isMetricSimpleOn_flat hpU hxU hyU hxp hyp
  rw [metricInitCovector_flat hpU hxU hxp, metricInitCovector_flat hpU hyU hyp] at hD
  set a := ‖x - p‖⁻¹ • (x - p) with ha_def
  set b := ‖y - p‖⁻¹ • (y - p) with hb_def
  have hcr : ∀ u, ⟪a - b, fderiv ℝ φ w u⟫ = 0 := fun u => by
    have := hcrit u
    rwa [hD.fderiv, innerSL_apply_apply] at this
  obtain ⟨c, hc⟩ := sphere_normal hφ hw hcr
  have hxp0 : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
  have hyp0 : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hyp)
  have hna : ‖a‖ = 1 := by
    rw [ha_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxp0.ne']
  have hnb : ‖b‖ = 1 := by
    rw [hb_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyp0.ne']
  have hab : a = b := eq_of_sub_eq_smul hp1 hna hnb (initCov_inner_neg hp1 hx1 hxp)
    (initCov_inner_neg hp1 hy1 hyp) hc
  -- so `x`, `y`, `p` are collinear: `x - p = r_x a`, `y - p = r_y a`
  have hxa : x - p = ‖x - p‖ • a := by
    rw [ha_def, smul_smul, mul_inv_cancel₀ hxp0.ne', one_smul]
  have hya : y - p = ‖y - p‖ • a := by
    rw [hab, hb_def, smul_smul, mul_inv_cancel₀ hyp0.ne', one_smul]
  have hyx : ‖y - x‖ = |‖y - p‖ - ‖x - p‖| := by
    have : y - x = (‖y - p‖ - ‖x - p‖) • a := by
      rw [sub_smul, ← hxa, ← hya]; abel
    rw [this, norm_smul, hna, mul_one, Real.norm_eq_abs]
  have hRp : Rf p = ‖y - p‖ - ‖x - p‖ := rfl
  -- the chart function and its regularity
  set g : Ed 2 → ℝ := fun v' => yiR (isCometric_flat 3) (isCometric_flat 3) flatR_pos
    (ball 0 (3 / 2)) x y (shiftChart φ w v') with hg_def
  have hsc : ContDiff ℝ 3 (shiftChart φ w) := contDiff_shiftChart hφ.1 w
  have hsc0 : shiftChart φ w 0 = p := shiftChart_zero φ w
  have hgeq : g =ᶠ[𝓝 0] Rf ∘ shiftChart φ w := by
    have ht : Tendsto (shiftChart φ w) (𝓝 0) (𝓝 p) := by
      rw [← hsc0]; exact hsc.continuous.continuousAt.tendsto
    exact ht.eventually hloc
  have hRfd : ContDiffAt ℝ 2 Rf p :=
    ((contDiffAt_const.sub contDiffAt_id).norm ℝ (sub_ne_zero.2 hyp)).sub
      ((contDiffAt_const.sub contDiffAt_id).norm ℝ (sub_ne_zero.2 hxp))
  have hg2 : ContDiffAt ℝ 2 g 0 := by
    have : ContDiffAt ℝ 2 (Rf ∘ shiftChart φ w) 0 := by
      refine ContDiffAt.comp (0 : Ed 2) ?_ (hsc.contDiffAt.of_le (by norm_num))
      rw [hsc0]; exact hRfd
    exact this.congr_of_eventuallyEq hgeq
  have hg0 : g 0 = Rf p := by
    rw [hgeq.eq_of_nhds]; simp [hsc0]
  have hT : Tendsto (shiftChart φ w) (𝓝 0) (𝓝 p) := by
    rw [← hsc0]; exact hsc.continuous.continuousAt.tendsto
  rcases le_total ‖x - p‖ ‖y - p‖ with hle | hle
  · -- `p` maximises `R`: the Hessian is nonpositive
    right
    intro v
    have hmax : IsLocalMax g 0 := by
      filter_upwards [hgeq] with v' hv'
      rw [hv', hg0, hRp]
      simp only [comp_apply, Rf]
      have h1 := norm_sub_le_norm_sub_add_norm_sub y x (shiftChart φ w v')
      rw [hyx, abs_of_nonneg (by linarith)] at h1
      linarith
    have := iteratedFDeriv_two_nonpos_of_isLocalMax hg2 hmax v
    rw [iteratedFDeriv_two_apply] at this
    simpa using this
  · -- `p` minimises `R`: the Hessian is nonnegative
    left
    intro v
    have hmin : IsLocalMin g 0 := by
      filter_upwards [hgeq] with v' hv'
      rw [hv', hg0, hRp]
      simp only [comp_apply, Rf]
      have h1 := norm_sub_le_norm_sub_add_norm_sub x y (shiftChart φ w v')
      rw [norm_sub_rev x y, hyx, abs_of_nonpos (by linarith)] at h1
      linarith
    have hng : ContDiffAt ℝ 2 (-g) 0 := hg2.neg
    have := iteratedFDeriv_two_nonpos_of_isLocalMax hng hmin.neg v
    simp only [iteratedFDeriv_neg_apply, neg_apply,
      iteratedFDeriv_two_apply] at this
    simpa using this

/-! ## All hypotheses of `yi_theorem1_main` at once -/

/-- The base point `p₀ = e₀` of the boundary. -/
noncomputable def p0 : Ed 3 := EuclideanSpace.single 0 1

lemma norm_p0 : ‖p0‖ = 1 := by simp [p0]

lemma hfrontier : frontier (closedBall (0 : Ed 3) 1) = sphere 0 1 :=
  frontier_closedBall 0 one_ne_zero

lemma hinterior : interior (closedBall (0 : Ed 3) 1) = ball 0 1 :=
  interior_closedBall 0 one_ne_zero

/-- **Yi's Theorem 1 (`yi_theorem1_main`) applied to the flat unit ball.** Every hypothesis of
`yi_theorem1_main` is discharged for `G₁ = G₂ = I`, `R = 2`, `U = B(0, 3/2)`, `M = B̄(0, 1)`,
`h = 1 - ‖x‖²`, the radial chart at `p₀ = e₀`, and `ν₁ = ν₂ = -p₀`. -/
theorem yi_theorem1_main_flat_ball :
    let F := yiF (isCometric_flat 3) (isCometric_flat 3) flatR_pos (ball 0 (3 / 2))
      (sphChart p0) (yiN hball (sphChart p0 0))
    (∀ x ∈ interior (closedBall (0 : Ed 3) 1), ∀ p ∈ frontier (closedBall (0 : Ed 3) 1),
        metricPolarCalib (isCometric_flat 3) flatR_pos (ball 0 (3 / 2)) p (F x) =
          metricPolarCalib (isCometric_flat 3) flatR_pos (ball 0 (3 / 2)) p x) ∧
      (∀ x ∈ interior (closedBall (0 : Ed 3) 1), ∀ α,
        metricNorm (flatCometric 3) x (ContinuousLinearMap.adjoint (fderiv ℝ F x) α) =
          metricNorm (flatCometric 3) (F x) α) ∧
      (∀ x ∈ interior (closedBall (0 : Ed 3) 1), ∀ x' ∈ interior (closedBall (0 : Ed 3) 1),
        x ≠ x' → F x ≠ F x' ∧
          metricPolarCalib (isCometric_flat 3) flatR_pos (ball 0 (3 / 2)) (F x') (F x) =
            metricPolarCalib (isCometric_flat 3) flatR_pos (ball 0 (3 / 2)) x' x) ∧
      F '' interior (closedBall (0 : Ed 3) 1) = interior (closedBall (0 : Ed 3) 1) ∧
      ContinuousOn (yiExtend (closedBall (0 : Ed 3) 1) F) (closedBall (0 : Ed 3) 1) ∧
      (∀ p ∈ frontier (closedBall (0 : Ed 3) 1), yiExtend (closedBall (0 : Ed 3) 1) F p = p) ∧
      BijOn (yiExtend (closedBall (0 : Ed 3) 1) F) (closedBall (0 : Ed 3) 1)
        (closedBall (0 : Ed 3) 1) := by
  have hc0 : sphChart p0 0 = p0 := sphChart_zero norm_p0
  have hchart := isImmersedChartOn_sphChart norm_p0
  have hchart' : IsImmersedChartOn (frontier (closedBall (0 : Ed 3) 1)) (sphChart p0) univ := by
    rw [hfrontier]; exact hchart
  have htan := sphere_tangent hchart (mem_univ 0)
  rw [hc0] at htan
  have hflow : ∀ s ∈ Icc (0 : ℝ) 1, metricFlow (isCometric_flat 3) flatR_pos s (p0, -p0) =
      (p0 + s • -p0, -p0) := by
    refine metricFlow_flat flatR_pos (by rw [norm_neg, norm_p0]) fun s hs => ?_
    have : p0 + s • -p0 = (1 - s) • p0 := by rw [smul_neg, sub_smul, one_smul]; abel
    rw [this, norm_smul, norm_p0, mul_one, Real.norm_of_nonneg (by linarith [hs.2])]
    linarith [hs.1]
  refine yi_theorem1_main (isCometric_flat 3) (isCometric_flat 3) flatR_pos
    isMetricSimpleOn_flat isMetricSimpleOn_flat rfl (isCompact_closedBall _ _)
    (closedBall_subset_ball (by norm_num)) isMetricConvexIn_flat isMetricConvexIn_flat
    (g1 := flatMetric 3) (g2 := flatMetric 3) flatMetric_mulVec flatMetric_mulVec
    (by rw [hinterior]; exact (convex_ball _ _).isPreconnected)
    (by
      rw [hfrontier]
      refine isPreconnected_sphere ?_ 0 1
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num)
    (by rw [hfrontier]; exact isImmersedChartCovered_sphere)
    (fun p _ => contDiff_hball.contDiffAt.of_le (by norm_cast))
    (fun p hp => hball_eq_zero (hfrontier ▸ hp))
    (fun p hp => fderiv_hball_ne_zero (mem_sphere_zero_iff_norm.1 (hfrontier ▸ hp)))
    hchart' (mem_univ 0) ?_ (fun _ _ _ _ => rfl)
    (fun p hp x hx hxp => hin_flat (hfrontier ▸ hp) hx hxp)
    (fun p hp x hx hxp => hin_flat (hfrontier ▸ hp) hx hxp)
    (fun φ V hφ => yiCondII_flat (hfrontier ▸ hφ))
    (ν1 := -p0) (ν2 := -p0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `hnorm`
    intro v hv
    obtain ⟨c, hc⟩ := sphere_normal hchart (mem_univ 0) hv
    refine ⟨-(c / 2), ?_⟩
    rw [hc, yiN_hball, smul_smul]
    congr 1; ring
  · rw [hc0, metricHam_flat, norm_neg, norm_p0]; norm_num
  · rw [hc0, metricHam_flat, norm_neg, norm_p0]; norm_num
  · intro u; rw [inner_neg_left, htan u, neg_zero]
  · intro u; rw [inner_neg_left, htan u, neg_zero]
  · rw [hc0, yiN_hball, flatCometric_apply, real_inner_smul_left, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_p0]; norm_num
  · rw [hc0, yiN_hball, flatCometric_apply, real_inner_smul_left, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_p0]; norm_num
  · refine ⟨1, one_pos, fun s hs => ?_⟩
    rw [hc0, hflow s ⟨hs.1.le, hs.2⟩, hinterior]
    have : p0 + s • -p0 = (1 - s) • p0 := by rw [smul_neg, sub_smul, one_smul]; abel
    refine ⟨?_, ?_⟩ <;>
    · rw [this, mem_ball_zero_iff, norm_smul, norm_p0, mul_one,
        Real.norm_of_nonneg (by linarith [hs.2])]
      linarith [hs.1]

end YiFlatBall

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
