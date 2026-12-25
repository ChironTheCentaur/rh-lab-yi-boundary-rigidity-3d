/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusMap3D
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Wiring for Yi's Proposition 3.4: cut-off and compactness (BR3, rung T2f-w)

* `exists_contDiff_eventuallyEq`: a map that is `C^n` at `x₀` agrees near `x₀` with a global
  `C^n` map (bump cut-off). This removes the "global `C³` launch family" input of
  `yi_prop34_focus_avoids_pole`: `yi_prop34_focus_avoids_pole_local`.
* `exists_mem_closure_graph`: if `x` is in the closure of `S` and `f` maps `S` into a compact
  set `K`, some `y ∈ K` has `(x, y)` in the closure of the graph of `f` on `S` (Yi: a subsequence
  of `F xⱼ` converges, by compactness of `M₂`).
* `yi_prop34_closed_at`: the closedness step of Prop 3.4 at one boundary point `p`, assembled:
  if `x` is a limit of interior points with foci `F x' ∈ K` (compact, inside the simple domain),
  and every focus from `p` of a point near `x` is a critical zero, then some `y ∈ K`, `y ≠ p`,
  makes `0` a critical zero of `R(x, y, φ ·)`.

This is a machine check of a step of Yi's proof under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d m : ℕ}

section CutOff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Cut-off.** A map that is `C^n` at `x₀` (`n` finite) agrees near `x₀` with a global `C^n`
map. -/
theorem exists_contDiff_eventuallyEq {n : ℕ} {f : E → F} {x0 : E}
    (hf : ContDiffAt ℝ n f x0) : ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[𝓝 x0] f := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually (by simp))
  let b : ContDiffBump x0 := ⟨r / 3, r / 2, by positivity, by linarith⟩
  refine ⟨fun x => b x • f x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball x0 r
    · exact (b.contDiff.contDiffAt).smul (hball y hy)
    · have hyt : y ∉ tsupport b := by
        rw [b.tsupport_eq]
        intro h
        apply hy
        rw [mem_closedBall] at h; rw [mem_ball]
        have : b.rOut = r / 2 := rfl
        linarith
      have h0 : (fun x => b x • f x) =ᶠ[𝓝 y] fun _ => (0 : F) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hyt] with x hx
        simp [hx]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · filter_upwards [Metric.ball_mem_nhds x0 (show (0 : ℝ) < r / 3 by positivity)] with x hx
    rw [b.one_of_mem_closedBall (mem_closedBall.2 (le_of_lt (mem_ball.1 hx))), one_smul]

end CutOff

section Compact

/-- **Compactness of `M₂`.** If `x ∈ closure S` and `f` maps `S` into a compact `K`, then some
`y ∈ K` has `(x, y)` in the closure of the graph of `f` over `S`. -/
theorem exists_mem_closure_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {K : Set Y} (hK : IsCompact K) {f : X → Y} (hfK : ∀ x ∈ S, f x ∈ K) {x : X}
    (hx : x ∈ closure S) : ∃ y ∈ K, (x, y) ∈ closure ((fun s => (s, f s)) '' S) := by
  have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hle : map f (𝓝[S] x) ≤ 𝓟 K :=
    le_principal_iff.2 (mem_map.2 (mem_of_superset self_mem_nhdsWithin fun s hs => hfK s hs))
  obtain ⟨y, hyK, hy⟩ := hK.exists_clusterPt hle
  refine ⟨y, hyK, ?_⟩
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 ht
  have hmem : f '' (S ∩ A) ∈ map f (𝓝[S] x) :=
    mem_map.2 (mem_of_superset (inter_mem_nhdsWithin S hA) fun s hs => mem_image_of_mem f hs)
  obtain ⟨z, hzB, s, hs, rfl⟩ := clusterPt_iff_nonempty.1 hy hB hmem
  exact ⟨(s, f s), hAB ⟨hs.2, hzB⟩, s, hs.1, rfl⟩

end Compact

section Assembly

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- `yi_prop34_focus_avoids_pole` with the launch family only `C³` at `x₀` (cut-off). -/
theorem yi_prop34_focus_avoids_pole_local {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ) {p : Ed d}
    (hp : φ 0 = p) (hpU : p ∈ U) {Θ : Ed d → Ed d} {x0 : Ed d} (hΘ : ContDiffAt ℝ 3 Θ x0)
    (hx0 : x0 ∈ U) (hx0p : x0 ≠ p)
    (hunit : ∀ᶠ x in 𝓝 x0, metricHam G2 (p, Θ x) = 1 / 2)
    (htr : ∀ᶠ x in 𝓝 x0, ∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p (Θ x)}) :
    ∃ W ∈ 𝓝 p, ∀ᶠ x in 𝓝 x0, ∀ s, 0 < s → s • Θ x ∈ metricPolarDomain hG2 hR p U →
      (∃ v, v ≠ 0 ∧ yiQ hG1 hG2 hR U φ p (Θ x) x s v = 0) →
      (metricFlow hG2 hR s (p, Θ x)).1 ∉ W := by
  obtain ⟨Θ', hΘ', heq⟩ := exists_contDiff_eventuallyEq hΘ
  obtain ⟨W, hW, hev⟩ := yi_prop34_focus_avoids_pole hG1 hG2 hR hU1 hU2 hφ hp hpU hΘ' hx0 hx0p
    (by filter_upwards [hunit, heq] with x hx hxe; rwa [hxe])
    (by filter_upwards [htr, heq] with x hx hxe; rwa [hxe])
  refine ⟨W, hW, ?_⟩
  filter_upwards [hev, heq] with x hx hxe
  rw [← hxe]
  exact hx

/-- **Yi's Prop 3.4, closedness at one boundary point, assembled.** Let `p = φ 0`. Let `S` be a
set of interior points with focus map `Fm` (values in a compact `K ⊆ U`): for `x' ∈ S`, `Fm x'`
is a focus from `p` along the launch covector `Θ x'`, and `0` is a critical zero of
`R(x', Fm x', φ ·)`. If `x ∈ U`, `x ≠ p`, is a limit of `S`, then some `y ∈ K` with `y ≠ p` makes
`0` a critical zero of `R(x, y, φ ·)` (so `y` is the focus of `(x, p)` by
`yi_prop32_focus_of_criticalZero`). -/
theorem yi_prop34_closed_at {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {p : Ed d}
    (hp : φ 0 = p) (hpU : p ∈ U) {Θ : Ed d → Ed d} {x : Ed d} (hΘ : ContDiffAt ℝ 3 Θ x)
    (hx : x ∈ U) (hxp : x ≠ p)
    (hunit : ∀ᶠ x' in 𝓝 x, metricHam G2 (p, Θ x') = 1 / 2)
    (htr : ∀ᶠ x' in 𝓝 x, ∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p (Θ x')})
    {S K : Set (Ed d)} (hKc : IsCompact K) (hKU : K ⊆ U) {Fm : Ed d → Ed d}
    (hFK : ∀ x' ∈ S, Fm x' ∈ K)
    (hfoc : ∀ x' ∈ S, ∃ s, 0 < s ∧ s • Θ x' ∈ metricPolarDomain hG2 hR p U ∧
      Fm x' = (metricFlow hG2 hR s (p, Θ x')).1 ∧
      ∃ v, v ≠ 0 ∧ yiQ hG1 hG2 hR U φ p (Θ x') x' s v = 0)
    (hcz : ∀ x' ∈ S, IsCriticalZero (fun w => yiR hG1 hG2 hR U x' (Fm x') (φ w)) 0)
    (hxS : x ∈ closure S) :
    ∃ y ∈ K, y ≠ p ∧ IsCriticalZero (fun w => yiR hG1 hG2 hR U x y (φ w)) 0 := by
  obtain ⟨y, hyK, hy⟩ := exists_mem_closure_graph hKc hFK hxS
  obtain ⟨W, hW, hev⟩ := yi_prop34_focus_avoids_pole_local hG1 hG2 hR hU1 hU2 hφ hp hpU hΘ hx hxp
    hunit htr
  have hyp : y ≠ p := by
    rintro rfl
    have hN : {x' | ∀ s, 0 < s → s • Θ x' ∈ metricPolarDomain hG2 hR y U →
        (∃ v, v ≠ 0 ∧ yiQ hG1 hG2 hR U φ y (Θ x') x' s v = 0) →
        (metricFlow hG2 hR s (y, Θ x')).1 ∉ W} ×ˢ W ∈ 𝓝 (x, y) := prod_mem_nhds hev hW
    obtain ⟨_, ⟨hz1, hz2⟩, x', hx'S, rfl⟩ := mem_closure_iff_nhds.1 hy _ hN
    obtain ⟨s, hs, hsθ, hFe, hv⟩ := hfoc x' hx'S
    exact hz1 s hs hsθ hv (hFe ▸ hz2)
  refine ⟨y, hyK, hyp, ?_⟩
  refine yi_prop34_criticalZero_of_mem_closure hG1 hG2 hR hU1 hU2 hφ hp hpU hx (hKU hyK) hxp hyp
    (closure_mono ?_ hy)
  rintro _ ⟨x', hx'S, rfl⟩
  exact hcz x' hx'S

end Assembly

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
