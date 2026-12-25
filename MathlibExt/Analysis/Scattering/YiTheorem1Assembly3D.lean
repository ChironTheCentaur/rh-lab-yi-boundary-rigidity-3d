/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiCosphereCoverage3D
public import MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov

/-!
# Yi's Theorem 1, the last part assembled: from the focus map to a distance-preserving map
(BR3, rung T2i)

PARTIAL. Yi, arXiv 2612.02842, Theorem 1 (ii) ⇒ (i), §3.4 after Prop 3.4. One statement chains
Yi's (9), (10) (with Lemma 2.1 now proved, `YiCosphereCoverage3D`), `dc = 0`, `c = 0` from the
collar, and Yi's Lemma 2.2 (the max formula) to a distance identity.

* `metricPolarCalib_triangle`: `r_p(x) ≤ r_p(x') + r_{x'}(x)` on a convex `M` (through `d_M`).
* `exists_frontier_metricPolarCalib_eq`: extending the geodesic `x → x'` backwards from `x'` to its
  first exit `p ∈ ∂M` gives `r_p(x) = r_p(x') + r_{x'}(x)`.
* `yi_lemma22_max`: **Yi's Lemma 2.2**, `d(x', x) = max_{p ∈ ∂M} (d(p, x) − d(p, x'))` for interior
  `x ≠ x'`.
* `yi_dist_preserved`: if `F` maps the interior to the interior and preserves every boundary
  distance function, `d₁(p, x) = d₂(p, F x)`, then `F` is injective on the interior and
  `d₂(F x', F x) = d₁(x', x)`.
* `yi_theorem1_interior`: **the assembly.** From Prop 3.4's conclusion (`YiCriticalEverywhere`:
  every boundary point is a critical point of `R(x, F x, ·)`) and Prop 3.3's collar estimate
  (`YiCollar`), with `F` differentiable on the interior: `F` preserves the boundary distance
  functions, `dF` is a linear isometry `g₁ → g₂` at every interior point, `F` is injective and
  preserves distances on the interior.

Named inputs still to be wired from the chart-local results: `YiCriticalEverywhere` (Prop 3.4 is
proved at one boundary point in a chart, `YiFocusMap3D`, `YiFocusWiring3D`; Prop 3.2 globally,
`YiSigmaGlobal3D`), `YiCollar` (Prop 3.3, `YiNearBoundaryFocus3D`), differentiability of `F`
(`yi_prop34_focusMap_contDiffAt`). Geometric hypotheses kept as hypotheses: `IsMetricConvexIn`
(Yi: from strict convexity of `Σ`), `Σ = ∂M` connected and chart covered, `interior M` connected.
Not done: surjectivity of `F` and its extension to `M`.

This is a machine check of Yi's proof under Yi's condition. It proves nothing about which metrics
satisfy the condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

variable {d : ℕ}

/-! ## Yi's Lemma 2.2: the max formula -/

section MaxFormula

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The polar radius is positive off the diagonal. -/
lemma metricPolarCalib_pos {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {p x : Ed d}
    (hp : p ∈ U) (hx : x ∈ U) (hne : x ≠ p) : 0 < metricPolarCalib hG hR U p x := by
  obtain ⟨hmem, -⟩ := metricArrCovector_spec hG hR hU hp hx hne
  unfold metricPolarCalib
  exact metricNorm_pos hG hmem.1

/-- **Triangle inequality for the polar radius** on a geodesically convex `M` (through the
distance `d_M`). -/
theorem metricPolarCalib_triangle {U M : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    (hMU : M ⊆ U) (hM : IsMetricConvexIn hG hR U M) {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {p x x' : Ed d} (hp : p ∈ M) (hx : x ∈ M)
    (hx' : x' ∈ M) (hpx : x ≠ p) (hpx' : x' ≠ p) (hxx' : x ≠ x') :
    metricPolarCalib hG hR U p x ≤
      metricPolarCalib hG hR U p x' + metricPolarCalib hG hR U x' x := by
  have h1 := riemDist_eq_metricPolarCalib_of_convexIn hG hR hU hMU hM hg hx hp hpx
  have h2 := riemDist_eq_metricPolarCalib_of_convexIn hG hR hU hMU hM hg hx hx' hxx'
  have h3 := riemDist_eq_metricPolarCalib_of_convexIn hG hR hU hMU hM hg hx' hp hpx'
  obtain ⟨γ1, hγ1, -⟩ := exists_admissible_geodesic hG hR hU hMU hM hg hx hx' hxx'
  obtain ⟨γ2, hγ2, -⟩ := exists_admissible_geodesic hG hR hU hMU hM hg hx' hp hpx'
  have h := MichelBoundaryRigidityBuragoIvanov.riemDist_triangle
    (MetricBoundaryDetermination3D.continuous_of_cometric hG hg) ⟨γ1, hγ1⟩ ⟨γ2, hγ2⟩
  linarith

/-- **The maximiser of Lemma 2.2.** For `x' ∈ interior M` and `x ∈ M`, `x ≠ x'`: continue the
geodesic `x → x'` backwards from `x'` to its first exit `p ∈ ∂M`; then
`r_p(x) = r_p(x') + r_{x'}(x)`. -/
theorem exists_frontier_metricPolarCalib_eq {U M : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    (hMc : IsCompact M) (hMU : M ⊆ U) {x x' : Ed d} (hx' : x' ∈ interior M) (hx : x ∈ M)
    (hne : x ≠ x') :
    ∃ p ∈ frontier M, p ≠ x' ∧ metricPolarCalib hG hR U p x =
      metricPolarCalib hG hR U p x' + metricPolarCalib hG hR U x' x := by
  have hx'U : x' ∈ U := hMU (interior_subset hx')
  have hxU : x ∈ U := hMU hx
  obtain ⟨hmem, heq⟩ := metricArrCovector_spec hG hR hU hx'U hxU hne
  set ζ := invFunOn (metricExp hG hR x') (metricPolarDomain hG hR x' U) x with hζdef
  set L := metricNorm G x' ζ with hLdef
  set θ := metricDir G x' ζ with hθdef
  have hL : 0 < L := metricNorm_pos hG hmem.1
  have hθH : metricHam G (x', θ) = 1 / 2 := metricHam_metricDir hG hmem.1
  obtain ⟨p, hpfr, hpx', hpθ⟩ :=
    exists_frontier_arrCovector hG hR hU hMc hMU hx' (metricNorm_eq_one hθH)
  have hpM : p ∈ M := hMc.isClosed.frontier_subset hpfr
  have hpU : p ∈ U := hMU hpM
  obtain ⟨hmemp, heqp⟩ := metricArrCovector_spec hG hR hU hpU hx'U hpx'.symm
  set ζp := invFunOn (metricExp hG hR p) (metricPolarDomain hG hR p U) x' with hζpdef
  set a := metricNorm G p ζp with hadef
  set θp := metricDir G p ζp with hθpdef
  have ha : 0 < a := metricNorm_pos hG hmemp.1
  have hθpH : metricHam G (p, θp) = 1 / 2 := metricHam_metricDir hG hmemp.1
  have hθpN : metricNorm G p θp = 1 := metricNorm_eq_one hθpH
  have hθpD : metricDir G p θp = θp := metricDir_eq_self hθpH
  have hθp0 : θp ≠ 0 := ne_zero_of_metricHam hθpH
  -- the flow from `(p, θp)` reaches `(x', θ)` at time `a`
  have hflow_p : metricFlow hG hR a (p, θp) = (x', θ) := Prod.ext heqp hpθ
  have hexp : ∀ s, 0 < s → metricExp hG hR p (s • θp) = (metricFlow hG hR s (p, θp)).1 := by
    intro s hs
    rw [metricExp_smul hG hR p θp hs, hθpN, hθpD, mul_one]
  have hU_along : ∀ t, 0 < t → t ≤ a + L → (metricFlow hG hR t (p, θp)).1 ∈ U := by
    intro t ht htl
    rcases le_or_gt t a with hta | hta
    · have hs : t / a ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht ha, (div_le_one ha).2 hta⟩
      have := hmemp.2 _ hs
      rwa [metricExp_smul hG hR p ζp hs.1, div_mul_cancel₀ _ ha.ne'] at this
    · have hsplit : metricFlow hG hR t (p, θp) = metricFlow hG hR (t - a) (x', θ) := by
        rw [← hflow_p, ← metricFlow_add, sub_add_cancel]
      rw [hsplit]
      have hs : (t - a) / L ∈ Ioc (0 : ℝ) 1 :=
        ⟨div_pos (by linarith) hL, (div_le_one hL).2 (by linarith)⟩
      have := hmem.2 _ hs
      rwa [metricExp_smul hG hR x' ζ hs.1, div_mul_cancel₀ _ hL.ne'] at this
  have haL : 0 < a + L := by linarith
  have hdom : (a + L) • θp ∈ metricPolarDomain hG hR p U := by
    refine ⟨smul_ne_zero haL.ne' hθp0, fun s hs => ?_⟩
    rw [smul_smul, hexp _ (mul_pos hs.1 haL)]
    exact hU_along _ (mul_pos hs.1 haL) (by nlinarith [hs.1, hs.2])
  have hend : metricExp hG hR p ((a + L) • θp) = x := by
    rw [hexp _ haL, add_comm, metricFlow_add, hflow_p]
    exact heq
  have hr := metricPolarCalib_metricExp hG hR hU hpU hdom
  rw [hend, metricNorm_smul p θp haL.le, hθpN, mul_one] at hr
  refine ⟨p, hpfr, hpx', ?_⟩
  rw [hr]
  rfl

/-- **Yi's Lemma 2.2 (max formula).** For interior points `x ≠ x'` of a compact geodesically
convex `M ⊆ U`, `d(x', x) = max_{p ∈ ∂M} (d(p, x) − d(p, x'))`. -/
theorem yi_lemma22_max {U M : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) (hMc : IsCompact M)
    (hMU : M ⊆ U) (hM : IsMetricConvexIn hG hR U M) {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {x x' : Ed d} (hx : x ∈ interior M)
    (hx' : x' ∈ interior M) (hne : x ≠ x') :
    IsGreatest ((fun p => metricPolarCalib hG hR U p x - metricPolarCalib hG hR U p x') ''
      frontier M) (metricPolarCalib hG hR U x' x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, -, hpe⟩ :=
      exists_frontier_metricPolarCalib_eq hG hR hU hMc hMU hx' (interior_subset hx) hne
    exact ⟨p, hp, by simp only; linarith⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hpM : p ∈ M := hMc.isClosed.frontier_subset hp
    have hxp : x ≠ p := fun h => hp.2 (h ▸ hx)
    have hx'p : x' ≠ p := fun h => hp.2 (h ▸ hx')
    have := metricPolarCalib_triangle hG hR hU hMU hM hg hpM (interior_subset hx)
      (interior_subset hx') hxp hx'p hne
    simp only
    linarith

end MaxFormula

/-! ## Preserving the boundary distance functions preserves distance -/

section Distance

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)
  {R : ℝ} (hR : 0 < R)

/-- **The distance identity.** If `F` maps the interior of `M` into itself and preserves every
boundary distance function, `d₂(p, F x) = d₁(p, x)` for `p ∈ ∂M`, then `F` is injective on the
interior and `d₂(F x', F x) = d₁(x', x)`. -/
theorem yi_dist_preserved {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hMc : IsCompact M) (hMU : M ⊆ U)
    (hM1 : IsMetricConvexIn hG1 hR U M) (hM2 : IsMetricConvexIn hG2 hR U M)
    {g1 g2 : AnisoMatR d} (hg1 : ∀ x v, (g1 x).mulVec (G1 x v).ofLp = v.ofLp)
    (hg2 : ∀ x v, (g2 x).mulVec (G2 x v).ofLp = v.ofLp) {F : Ed d → Ed d}
    (hF : ∀ x ∈ interior M, F x ∈ interior M)
    (hbd : ∀ x ∈ interior M, ∀ p ∈ frontier M,
      metricPolarCalib hG2 hR U p (F x) = metricPolarCalib hG1 hR U p x)
    {x x' : Ed d} (hx : x ∈ interior M) (hx' : x' ∈ interior M) (hne : x ≠ x') :
    F x ≠ F x' ∧ metricPolarCalib hG2 hR U (F x') (F x) = metricPolarCalib hG1 hR U x' x := by
  have hmax1 := yi_lemma22_max hG1 hR hU1 hMc hMU hM1 hg1 hx hx' hne
  have hFne : F x ≠ F x' := by
    intro hFx
    obtain ⟨p, hp, hpv⟩ := hmax1.1
    simp only at hpv
    have h1 := hbd x hx p hp
    have h2 := hbd x' hx' p hp
    rw [hFx] at h1
    have hpos := metricPolarCalib_pos hG1 hR hU1 (hMU (interior_subset hx'))
      (hMU (interior_subset hx)) hne
    linarith
  refine ⟨hFne, ?_⟩
  have hmax2 := yi_lemma22_max hG2 hR hU2 hMc hMU hM2 hg2 (hF x hx) (hF x' hx') hFne
  have himg : ((fun p => metricPolarCalib hG2 hR U p (F x) - metricPolarCalib hG2 hR U p (F x')) ''
      frontier M) = ((fun p => metricPolarCalib hG1 hR U p x - metricPolarCalib hG1 hR U p x') ''
      frontier M) :=
    image_congr fun p hp => by rw [hbd x hx p hp, hbd x' hx' p hp]
  rw [himg] at hmax2
  exact hmax2.unique hmax1

end Distance

/-! ## The assembly -/

section Assembly

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)
  {R : ℝ} (hR : 0 < R)

/-- **Prop 3.4's conclusion** (named input): for every interior `x`, every boundary point is a
critical point of `R(x, F x, ·)`, read in every `C³` chart of `Σ = ∂M`. -/
def YiCriticalEverywhere (U M : Set (Ed d)) (F : Ed d → Ed d) : Prop :=
  ∀ x ∈ interior M, ∀ φ : Ed 2 → Ed d, ContDiff ℝ 3 φ → ∀ V : Set (Ed 2), IsOpen V →
    φ '' V ⊆ frontier M →
      DifferentiableOn ℝ (fun w => yiR hG1 hG2 hR U x (F x) (φ w)) V ∧
      ∀ w ∈ V, fderiv ℝ (fun w' => yiR hG1 hG2 hR U x (F x) (φ w')) w = 0

/-- **Prop 3.3's collar estimate** (named input) at a boundary point `p₀`: for every small
`t > 0` some interior `x` at `g₁`-distance `t` from `p₀` has `t/2 < d₂(p₀, F x) < 2t`. -/
def YiCollar (U M : Set (Ed d)) (F : Ed d → Ed d) (p0 : Ed d) : Prop :=
  ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, ∃ x ∈ interior M, metricPolarCalib hG1 hR U p0 x = t ∧
    t / 2 < metricPolarCalib hG2 hR U p0 (F x) ∧ metricPolarCalib hG2 hR U p0 (F x) < 2 * t

include hG1 hG2 in
/-- **Yi's Theorem 1, from the focus map on (assembled).** Let `U` be simple for both cometrics,
`M ⊆ U` compact and geodesically convex for both, with connected interior and a connected,
chart-covered boundary `Σ = ∂M`. Let `F` map the interior into itself, be differentiable there,
satisfy Prop 3.4's conclusion (`YiCriticalEverywhere`) and Prop 3.3's collar estimate at one
boundary point. Then on the interior:
1. `F` preserves every boundary distance function, `d₂(p, F x) = d₁(p, x)` (Yi's (9) with `c = 0`);
2. `dF` is a linear isometry: `|(dF_x)* α|_{g₁*} = |α|_{g₂*}` (Yi's (10), `dc = 0`);
3. `F` is injective and `d₂(F x', F x) = d₁(x', x)` (Lemma 2.2). -/
theorem yi_theorem1_interior {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hMc : IsCompact M) (hMU : M ⊆ U)
    (hM1 : IsMetricConvexIn hG1 hR U M) (hM2 : IsMetricConvexIn hG2 hR U M)
    {g1 g2 : AnisoMatR d} (hg1 : ∀ x v, (g1 x).mulVec (G1 x v).ofLp = v.ofLp)
    (hg2 : ∀ x v, (g2 x).mulVec (G2 x v).ofLp = v.ofLp)
    (hΩc : IsPreconnected (interior M)) (hS : IsPreconnected (frontier M))
    (hcov : IsChartCovered (frontier M)) {p0 : Ed d} (hp0 : p0 ∈ frontier M)
    {F : Ed d → Ed d} (hF : ∀ x ∈ interior M, F x ∈ interior M)
    (hFd : ∀ x ∈ interior M, DifferentiableAt ℝ F x)
    (hcrit : YiCriticalEverywhere hG1 hG2 hR U M F) (hcol : YiCollar hG1 hG2 hR U M F p0) :
    (∀ x ∈ interior M, ∀ p ∈ frontier M,
        metricPolarCalib hG2 hR U p (F x) = metricPolarCalib hG1 hR U p x) ∧
      (∀ x ∈ interior M, ∀ α, metricNorm G1 x (ContinuousLinearMap.adjoint (fderiv ℝ F x) α) =
        metricNorm G2 (F x) α) ∧
      (∀ x ∈ interior M, ∀ x' ∈ interior M, x ≠ x' →
        F x ≠ F x' ∧ metricPolarCalib hG2 hR U (F x') (F x) = metricPolarCalib hG1 hR U x' x) := by
  have hfrM : frontier M ⊆ M := hMc.isClosed.frontier_subset
  have hxp : ∀ x ∈ interior M, ∀ p ∈ frontier M, x ≠ p := fun x hx p hp h => hp.2 (h ▸ hx)
  have hΩU : ∀ x ∈ interior M, x ∈ U := fun x hx => hMU (interior_subset hx)
  have hp0U : p0 ∈ U := hMU (hfrM hp0)
  set c : Ed d → ℝ := fun x => metricPolarCalib hG2 hR U p0 (F x) - metricPolarCalib hG1 hR U p0 x
    with hcdef
  -- Yi's (9) with the explicit `c`
  have h9 : ∀ x ∈ interior M, ∀ p ∈ frontier M,
      metricPolarCalib hG2 hR U p (F x) = metricPolarCalib hG1 hR U p x + c x := by
    intro x hx p hp
    obtain ⟨c0, hc0⟩ := yi_eq9_global hG1 hG2 hR hS hcov hp0
      (fun φ hφ V hV hφV => hcrit x hx φ hφ V hV hφV)
    have h1 := hc0 p hp
    have h2 := hc0 p0 hp0
    simp only [hcdef]
    linarith
  have hcd : ∀ x ∈ interior M, DifferentiableAt ℝ c x := by
    intro x hx
    have h2 := (hasFDerivAt_metricPolarCalib_arr hG2 hR hU2 hp0U (hΩU _ (hF x hx))
      (hxp _ (hF x hx) p0 hp0)).differentiableAt
    have h1 := (hasFDerivAt_metricPolarCalib_arr hG1 hR hU1 hp0U (hΩU x hx)
      (hxp x hx p0 hp0)).differentiableAt
    exact (h2.comp x (hFd x hx)).sub h1
  -- Yi's (10): `dc = 0` and `dF` an isometry
  have h10 : ∀ x ∈ interior M, fderiv ℝ c x = 0 ∧
      ∀ α, metricNorm G1 x (ContinuousLinearMap.adjoint (fderiv ℝ F x) α) =
        metricNorm G2 (F x) α := by
    intro x hx
    have hcov1 := yi_lemma21_cosphere hG1 hR hU1 hMc hMU hx
    have hcov2 := yi_lemma21_cosphere hG2 hR hU2 hMc hMU (hF x hx)
    have hne : {α : Ed d | metricNorm G1 x α = 1}.Nonempty := by
      rw [← hcov1]; exact ⟨_, mem_image_of_mem _ hp0⟩
    exact yi_eq10_isometry hG1 hG2 (r1 := metricPolarCalib hG1 hR U)
      (r2 := metricPolarCalib hG2 hR U) (P := frontier M)
      (hFd x hx).hasFDerivAt (hcd x hx).hasFDerivAt
      (fun p hp => by
        filter_upwards [isOpen_interior.mem_nhds hx] with x' hx' using h9 x' hx' p hp)
      (η1 := fun p => metricArrCovector hG1 hR U p x)
      (η2 := fun p => metricArrCovector hG2 hR U p (F x))
      (fun p hp => hasFDerivAt_metricPolarCalib_arr hG1 hR hU1 (hMU (hfrM hp)) (hΩU x hx)
        (hxp x hx p hp))
      (fun p hp => hasFDerivAt_metricPolarCalib_arr hG2 hR hU2 (hMU (hfrM hp))
        (hΩU _ (hF x hx)) (hxp _ (hF x hx) p hp))
      hcov1 hcov2 hne
  -- `c` is constant, and the collar makes it `0`
  obtain ⟨a, ha⟩ := yi_c_const isOpen_interior hΩc
    (fun x hx => (hcd x hx).differentiableWithinAt) (fun x hx => (h10 x hx).1)
  obtain ⟨t₀, ht₀, hcol'⟩ := hcol
  have ha0 : a = 0 := yi_c_eq_zero ha ht₀ fun t ht => by
    obtain ⟨x, hx, h1, h2, h3⟩ := hcol' t ht
    exact ⟨x, hx, metricPolarCalib hG2 hR U p0 (F x), h2, h3, by simp only [hcdef, h1]⟩
  have hbd : ∀ x ∈ interior M, ∀ p ∈ frontier M,
      metricPolarCalib hG2 hR U p (F x) = metricPolarCalib hG1 hR U p x := by
    intro x hx p hp
    rw [h9 x hx p hp, ha x hx, ha0, add_zero]
  exact ⟨hbd, fun x hx => (h10 x hx).2, fun x hx x' hx' hne =>
    yi_dist_preserved hG1 hG2 hR hU1 hU2 hMc hMU hM1 hM2 hg1 hg2 hF hbd hx hx' hne⟩

end Assembly

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
