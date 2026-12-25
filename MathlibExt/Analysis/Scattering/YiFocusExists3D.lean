/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusPoint3D

/-!
# Every interior point has a focus from `p₀` (BR3, wiring rung W3b, step 2)

PARTIAL. Yi, arXiv 2612.02842, Prop 3.4: for every `x ∈ M₁°` the matched ray from the fixed
boundary point `p₀ = φ₀ 0` has a focus time. Proof: the set `A` of interior `x` with a focus whose
point lies in `M°` is nonempty (Prop 3.3), relatively open (Prop 3.1 along nearby rays + the trace
sign change, `yi_prop34_focus_open`, with a tube around the focus time keeping the nearby focus
points in `M°`) and relatively closed (a limit `y` of focus points is not on `∂M` by `hfr`, so
`y ∈ M°`, `y ≠ p₀`; it is a critical zero of `R(x, y, ·)` at `p₀`, and then the matched ray reaches
`y` at a focus time), so `A = M°` (`M°` connected).

* `metricHam_initCovector`: `θ_p(z)` is unit.
* `yi_launch_transverse`: an inward launch covector is transverse to the chart.
* `yi_reach_polar_of_criticalZero`: `yi_reach_of_criticalZero` plus `ℓ • ξ` in the polar domain.
* `yi_focus_semidef`: Yi's condition (ii) gives the semidefiniteness of Prop 3.1 along a matched
  ray that stays in `M`.
* `yi_focusTime_unique`: the focus time is unique (the trace is strictly decreasing).
* `yi_focus_exists`: the clopen argument.
* `yi_focus_seed`: the seed, from Prop 3.3 (`yi_prop33_focus`) on the normal rays at `p₀`.
* `yi_focus_all`: every interior `x` has exactly one focus time, `yiFocusTime` picks it, and
  `F x = yiF x ∈ M°` (the input `hF` of the assembly).
* `yi_focus_contDiffAt`: `F` is `C¹` on `M°` (the input `hFd` of the assembly).

Named inputs, all of them geometric facts of Yi's setting:
* `hin1`, `hin2`: strict convexity at `p₀` (the initial covector toward any point of `M \ {p₀}`
  points inward), for both metrics;
* `hnorm`: the conormal line at `p₀` is spanned by `n` (dimension count, `d = 3`);
* `hII`: Yi's condition (ii) at `p₀` (`YiCondII` on `{0}`);
* `hfr` (`YiFocusAvoidsFrontier`): foci from `p₀` with interior focus points do not accumulate on
  `∂M` over an interior point. This is the `y ∈ Σ` case of Yi's closedness step (proof of
  Prop 3.4, p. 14: "If y belongs to Σ, fix p = y. By Proposition 3.2, each yj is the focus from p
  for xj ... This proves that y ∈ M2°"); it is proved in `YiFocusFrontier3D` the same way.
* `hseed`: one interior point with a focus in `M°` (Prop 3.3; discharged by `yi_focus_seed`, whose
  inputs are the inward unit conormals `ν₁, ν₂` at `p₀` and their geodesics staying in `M` for a
  short time).

This is part of a machine check of Yi's Theorem 1 under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Calculus.FocusTime

variable {d : ℕ}

section Helpers

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The initial covector toward a point of the punctured simple domain is unit. -/
lemma metricHam_initCovector {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {p z : Ed d}
    (hp : p ∈ U) (hz : z ∈ U) (hne : z ≠ p) :
    metricHam G (p, metricInitCovector hG hR U p z) = 1 / 2 := by
  have hmem : z ∈ metricExp hG hR p '' metricPolarDomain hG hR p U :=
    (hU.bijOn p hp).surjOn ⟨hz, hne⟩
  have hinv := Function.invFunOn_mem hmem
  exact metricHam_metricDir hG hinv.1

end Helpers

section Focus

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)
  {R : ℝ} (hR : 0 < R)

/-- **An inward launch covector is transverse to the chart** (Yi: strict convexity makes the
inward ray transverse to `Σ`). -/
lemma yi_launch_transverse {φ : Ed 2 → Ed d} {p n ξ : Ed d}
    (hcon : ∀ u, ⟪n, fderiv ℝ φ 0 u⟫ = 0) (hinj : ∀ v, v ≠ 0 → fderiv ℝ φ 0 v ≠ 0)
    (hin : 0 < ⟪n, G2 p ξ⟫) :
    ∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p ξ} := by
  intro v hv hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have h := hcon v
  rw [← hc, real_inner_smul_right] at h
  have hc0 : c = 0 := by
    rcases mul_eq_zero.1 h with h' | h'
    · exact h'
    · exact absurd h' hin.ne'
  exact hinj v hv (by rw [← hc, hc0, zero_smul])

/-- **`yi_reach_of_criticalZero` with the polar-domain membership of the reaching time.** -/
theorem yi_reach_polar_of_criticalZero {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {w : Ed 2}
    (hpU : φ w ∈ U) {x y0 : Ed d} (hx : x ∈ U) (hy0 : y0 ∈ U) (hxp : x ≠ φ w) (hyp : y0 ≠ φ w)
    (hcz : IsCriticalZero (fun w' => yiR hG1 hG2 hR U x y0 (φ w')) w)
    {ξ : Ed d} (hξ1 : metricHam G2 (φ w, ξ) = 1 / 2)
    (hmatch : ∀ u, ⟪metricInitCovector hG1 hR U (φ w) x - ξ, fderiv ℝ φ w u⟫ = 0) {n : Ed d}
    (hnorm : ∀ v, (∀ u, ⟪v, fderiv ℝ φ w u⟫ = 0) → ∃ c : ℝ, v = c • n)
    (hin : 0 < ⟪n, G2 (φ w) ξ⟫)
    (hin2 : 0 < ⟪n, G2 (φ w) (metricInitCovector hG2 hR U (φ w) y0)⟫) :
    0 < metricPolarCalib hG2 hR U (φ w) y0 ∧
      metricPolarCalib hG2 hR U (φ w) y0 • ξ ∈ metricPolarDomain hG2 hR (φ w) U ∧
      (metricFlow hG2 hR (metricPolarCalib hG2 hR U (φ w) y0) (φ w, ξ)).1 = y0 ∧
      ∀ v, yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) ξ x (metricPolarCalib hG2 hR U (φ w) y0) v
        = 0 := by
  obtain ⟨hℓpos, hreach, hzero⟩ := yi_reach_of_criticalZero hG1 hG2 hR hU1 hU2 hφ hpU hx hy0
    hxp hyp hcz hξ1 hmatch hnorm hin hin2
  refine ⟨hℓpos, ?_, hreach, hzero⟩
  set θ2 := metricInitCovector hG2 hR U (φ w) y0 with hθ2_def
  obtain ⟨ζ, hζ, hζe⟩ := (hU2.bijOn (φ w) hpU).surjOn ⟨hy0, hyp⟩
  have hθ2 : θ2 = metricDir G2 (φ w) ζ := by
    rw [hθ2_def, metricInitCovector, ← hζe, (hU2.bijOn (φ w) hpU).injOn.leftInvOn_invFunOn hζ]
  have hθ21 : metricHam G2 (φ w, θ2) = 1 / 2 := by rw [hθ2]; exact metricHam_metricDir hG2 hζ.1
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
  have hℓ : metricPolarCalib hG2 hR U (φ w) y0 = metricNorm G2 (φ w) ζ := by
    rw [← hζe, metricPolarCalib_metricExp hG2 hR hU2 hpU hζ]
  rw [hℓ, ← hθeq, hθ2, smul_metricDir hG2]
  exact hζ

/-- **The focus time is unique** (the trace of Yi's boundary Hessian is strictly decreasing along
the ray, Lemma 3.2), for a unit launch transverse to the chart. -/
theorem yi_focusTime_unique {U : Set (Ed d)} (hU2 : IsMetricSimpleOn hG2 hR U)
    {φ0 : Ed 2 → Ed d} (hφ0 : ContDiff ℝ 3 φ0) (hp0U : φ0 0 ∈ U) {n x : Ed d}
    (hu : metricHam G2 (φ0 0, yiLaunch G2 hG1 hR U φ0 n x) = 1 / 2)
    (htr : ∀ v, v ≠ 0 →
      fderiv ℝ φ0 0 v ∉ Submodule.span ℝ {G2 (φ0 0) (yiLaunch G2 hG1 hR U φ0 n x)})
    {s s' : ℝ} (hs : IsYiFocusTime hG1 hG2 hR U φ0 n x s)
    (hs' : IsYiFocusTime hG1 hG2 hR U φ0 n x s') : s = s' := by
  set Θ := yiLaunch G2 hG1 hR U φ0 n with hΘ_def
  set t := max s s' with ht_def
  have htθ : t • Θ x ∈ metricPolarDomain hG2 hR (φ0 0) U := by
    rcases le_total s s' with h | h
    · rw [ht_def, max_eq_right h]; exact hs'.2.1
    · rw [ht_def, max_eq_left h]; exact hs.2.1
  have hcs : Continuous (fun r : ℝ => r • Θ x) := continuous_id.smul continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcs.continuousAt.eventually
    ((isOpen_metricPolarDomain hG2 hR hU2.isOpen hp0U).mem_nhds htθ))
  set τ := t + ε / 2 with hτ_def
  have hτθ : τ • Θ x ∈ metricPolarDomain hG2 hR (φ0 0) U := hball (y := τ) (by
    rw [Real.dist_eq, hτ_def, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  have hst : s ≤ t := le_max_left _ _
  have hs't : s' ≤ t := le_max_right _ _
  have hτ : 0 < τ := by linarith [hs.1]
  have hd := hasDerivAt_yiTraceX_neg hG1 hG2 hR hU2 hφ0 rfl hp0U hu hτ hτθ htr
  have hanti : StrictAntiOn (fun r => yiTraceX hG1 hG2 hR U φ0 (φ0 0) Θ (r, x)) (Ioo 0 τ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 τ) (fun r hr => ?_) fun r hr => ?_
    · obtain ⟨D, -, hD⟩ := hd r hr
      exact hD.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hr
      obtain ⟨D, hD, hdD⟩ := hd r hr
      rw [hdD.deriv]; exact hD
  refine hanti.injOn ⟨hs.1, by linarith⟩ ⟨hs'.1, by linarith⟩ ?_
  show yiTraceX hG1 hG2 hR U φ0 (φ0 0) Θ (s, x) = yiTraceX hG1 hG2 hR U φ0 (φ0 0) Θ (s', x)
  rw [yiTraceX_zero_of_focus hG1 hG2 hR hs.2.2, yiTraceX_zero_of_focus hG1 hG2 hR hs'.2.2]

/-- **Foci from `p₀` with interior focus points do not accumulate on `∂M` over `M°`** (the
`y ∈ Σ` case of Yi's closedness step, Prop 3.4): for `S ⊆ M°` and focus points `Fm x' ∈ M°` from
`p₀`, no point `(x, y)` with `x ∈ M°`, `y ∈ ∂M` lies in the closure of the graph of `Fm` on `S`.
Proved from Prop 3.2 over `Σ` and Lemma 3.1 at the launch point `y` in `YiFocusFrontier3D`. -/
def YiFocusAvoidsFrontier (U M : Set (Ed d)) (φ0 : Ed 2 → Ed d) (n : Ed d) : Prop :=
  ∀ S : Set (Ed d), ∀ Fm : Ed d → Ed d, S ⊆ interior M →
    (∀ x' ∈ S, Fm x' ∈ interior M ∧ ∃ s, IsYiFocusTime hG1 hG2 hR U φ0 n x' s ∧
      (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 n x')).1 = Fm x') →
    ∀ x ∈ interior M, ∀ y ∈ frontier M, (x, y) ∉ closure ((fun x' => (x', Fm x')) '' S)

/-- **Yi, Prop 3.4, existence: every interior point has a focus from `p₀ = φ₀ 0`**, with focus
point in `M°`. Clopen argument in `M°`; the named inputs are listed in the module docstring. -/
theorem yi_focus_exists {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hMc : IsCompact M) (hMU : M ⊆ U)
    (hM2 : IsMetricConvexIn hG2 hR U M) (hΩc : IsPreconnected (interior M))
    {φ0 : Ed 2 → Ed d} (hφ0 : ContDiff ℝ 3 φ0) (hp0 : φ0 0 ∈ frontier M) {n : Ed d} (hn : n ≠ 0)
    (hcon : ∀ u, ⟪n, fderiv ℝ φ0 0 u⟫ = 0) (hinj : ∀ v, v ≠ 0 → fderiv ℝ φ0 0 v ≠ 0)
    (hnorm : ∀ v, (∀ u, ⟪v, fderiv ℝ φ0 0 u⟫ = 0) → ∃ c : ℝ, v = c • n)
    (hbd : ∀ u, ⟪n, u⟫ = 0 →
      ⟪(cometricEquiv hG1 (φ0 0)).symm u, u⟫ = ⟪(cometricEquiv hG2 (φ0 0)).symm u, u⟫)
    (hin1 : ∀ x ∈ M, x ≠ φ0 0 → 0 < ⟪n, G1 (φ0 0) (metricInitCovector hG1 hR U (φ0 0) x)⟫)
    (hin2 : ∀ y ∈ M, y ≠ φ0 0 → 0 < ⟪n, G2 (φ0 0) (metricInitCovector hG2 hR U (φ0 0) y)⟫)
    (hII : YiCondII hG1 hG2 hR U M φ0 {0})
    (hfr : YiFocusAvoidsFrontier hG1 hG2 hR U M φ0 n)
    (hseed : ∃ x ∈ interior M, ∃ s, IsYiFocusTime hG1 hG2 hR U φ0 n x s ∧
      (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 n x)).1 ∈ interior M) :
    ∀ x ∈ interior M, ∃ s, IsYiFocusTime hG1 hG2 hR U φ0 n x s ∧
      (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 n x)).1 ∈ interior M := by
  set p0 := φ0 0 with hp0_def
  set Θ := yiLaunch G2 hG1 hR U φ0 n with hΘ_def
  set A := {x | ∃ s, IsYiFocusTime hG1 hG2 hR U φ0 n x s ∧
    (metricFlow hG2 hR s (p0, Θ x)).1 ∈ interior M} with hA_def
  have hp0M : p0 ∈ M := hMc.isClosed.frontier_subset hp0
  have hp0U : p0 ∈ U := hMU hp0M
  have hxp : ∀ x ∈ interior M, x ≠ p0 := fun x hx h => hp0.2 (h ▸ hx)
  have hΩo : IsOpen (interior M) := isOpen_interior
  have hPDo : IsOpen (metricPolarDomain hG2 hR p0 U) :=
    isOpen_metricPolarDomain hG2 hR hU2.isOpen hp0U
  have hfl : Continuous (fun q : Phase d × ℝ => metricFlow hG2 hR q.2 q.1) :=
    (metricFlow_contDiff hG2 hR 0).continuous
  -- pointwise facts about the launch
  have hθ1 : ∀ x ∈ U, x ≠ p0 → metricHam G1 (p0, metricInitCovector hG1 hR U p0 x) = 1 / 2 :=
    fun x hx hne => metricHam_initCovector hG1 hR hU1 hp0U hx hne
  have hspec : ∀ x ∈ M, x ≠ p0 → metricHam G2 (p0, Θ x) = 1 / 2 ∧ 0 < ⟪n, G2 p0 (Θ x)⟫ := by
    intro x hx hne
    have h := matchedCovector_spec hG1 hG2 hn hbd (hθ1 x (hMU hx) hne) (hin1 x hx hne)
    exact ⟨h.2.1, h.2.2⟩
  have hmatch : ∀ x, ∀ u, ⟪metricInitCovector hG1 hR U p0 x - Θ x, fderiv ℝ φ0 0 u⟫ = 0 := by
    intro x u
    have h := matchedCovector_tangential (G2 := G2) p0 n (metricInitCovector hG1 hR U p0 x)
      (hcon u)
    rw [← neg_sub, inner_neg_left, neg_eq_zero]; exact h
  have htr : ∀ x ∈ M, x ≠ p0 → ∀ v, v ≠ 0 →
      fderiv ℝ φ0 0 v ∉ Submodule.span ℝ {G2 p0 (Θ x)} :=
    fun x hx hne => yi_launch_transverse hcon hinj (hspec x hx hne).2
  -- the launch is `C³` near interior points
  have hΘc : ∀ x ∈ interior M, ContDiffAt ℝ 3 Θ x := by
    intro x hx
    have hev : ∀ᶠ x' in 𝓝 x, metricHam G1 (p0, metricInitCovector hG1 hR U p0 x') = 1 / 2 := by
      filter_upwards [hΩo.mem_nhds hx] with x' hx'
      exact hθ1 x' (hMU (interior_subset hx')) (hxp x' hx')
    exact (yi_launch_contDiffAt hG1 hG2 hR hU1 hp0U (hMU (interior_subset hx)) (hxp x hx) hn hbd
      hev (hin1 x (interior_subset hx) (hxp x hx))).1
  -- rays from `p₀` that end in `M` stay in `M` (convexity)
  have hrayM : ∀ x ∈ M, x ≠ p0 → ∀ τ, 0 < τ → τ • Θ x ∈ metricPolarDomain hG2 hR p0 U →
      (metricFlow hG2 hR τ (p0, Θ x)).1 ∈ M →
      ∀ s ∈ Ioc 0 τ, (metricFlow hG2 hR s (p0, Θ x)).1 ∈ M := by
    intro x hx hne τ hτ hτθ hτM s hs
    have hu := (hspec x hx hne).1
    have h := hM2 p0 hp0M (τ • Θ x) hτθ (by rwa [metricExp_smul_unit hG2 hR hu hτ]) (s / τ)
      ⟨div_pos hs.1 hτ, (div_le_one hτ).2 hs.2⟩
    rwa [smul_smul, div_mul_cancel₀ _ hτ.ne', metricExp_smul_unit hG2 hR hu hs.1] at h
  -- Yi's condition (ii) gives Prop 3.1's semidefiniteness along rays in `M`
  have hsemi : ∀ x ∈ M, x ≠ p0 → ∀ s, 0 < s → s • Θ x ∈ metricPolarDomain hG2 hR p0 U →
      (metricFlow hG2 hR s (p0, Θ x)).1 ∈ M →
      (∀ v, 0 ≤ yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s v) ∨
        (∀ v, yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s v ≤ 0) := by
    intro x hx hne s hs hsθ hyM
    have hu := (hspec x hx hne).1
    set y := (metricFlow hG2 hR s (p0, Θ x)).1 with hy_def
    obtain ⟨-, hyU, hyp⟩ := ray_mem hG2 hR hU2 hp0U hu hs hsθ ⟨hs, le_rfl⟩
    have hcrit : ∀ v, fderiv ℝ (yiR hG1 hG2 hR U x y) (φ0 0) (fderiv ℝ φ0 0 v) = 0 := by
      intro v
      have key := yiR_critical_along_matchedRay hG1 hG2 hR hU1 hU2 hp0U (hMU hx) hne hu
        (T := range (fderiv ℝ φ0 0)) (by rintro _ ⟨u, rfl⟩; exact hmatch x u) hs hsθ
      rw [metricExp_smul_unit hG2 hR hu hs] at key
      exact key.2 _ ⟨v, rfl⟩
    have hII' := hII 0 (mem_singleton 0) x hx y hyM hne hyp hcrit
    have heq : ∀ v, fderiv ℝ (fderiv ℝ (fun v' => yiR hG1 hG2 hR U x y (shiftChart φ0 0 v'))) 0
        v v = yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s v := by
      intro v
      rw [shiftChart_zero_eq]
      have := fderiv_fderiv_yiR_comp hG1 hG2 hR hU1 hU2 hφ0 hp0U (hMU hx) hyU hne hyp
        hy_def.symm v
      rwa [shiftChart_zero_eq] at this
    rcases hII' with h | h
    · exact Or.inl fun v => heq v ▸ h v
    · exact Or.inr fun v => heq v ▸ h v
  -- Prop 3.1 along a ray that ends in `M`
  have hdich : ∀ x ∈ M, x ≠ p0 → ∀ τ, 0 < τ → τ • Θ x ∈ metricPolarDomain hG2 hR p0 U →
      (metricFlow hG2 hR τ (p0, Θ x)).1 ∈ M →
      (∀ s ∈ Ioo 0 τ, PosDef (yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s)) ∨
        ∃ s₀ ∈ Ioo 0 τ, (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s₀ v = 0) ∧
          (∀ s ∈ Ioo 0 s₀, PosDef (yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s)) ∧
          ∀ s ∈ Ioo s₀ τ, NegDef (yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s) := by
    intro x hx hne τ hτ hτθ hτM
    have hu := (hspec x hx hne).1
    refine yi_prop31_focus_dichotomy hG1 hG2 hR hU2 hφ0 rfl hp0U hu hτ hτθ (htr x hx hne) ?_
    intro s hs
    have hsθ := (ray_mem hG2 hR hU2 hp0U hu hτ hτθ ⟨hs.1, hs.2.le⟩).1
    exact hsemi x hx hne s hs.1 hsθ (hrayM x hx hne τ hτ hτθ hτM s ⟨hs.1, hs.2.le⟩)
  -- openness
  have hopen : ∀ x0 ∈ A ∩ interior M, ∃ W ∈ 𝓝 x0, W ∩ interior M ⊆ A ∩ interior M := by
    rintro x0 ⟨⟨s0, hfoc0, hy0i⟩, hx0⟩
    have hx0M := interior_subset hx0
    have hne0 := hxp x0 hx0
    have hu0 := (hspec x0 hx0M hne0).1
    have hcs : Continuous (fun s : ℝ => (s • Θ x0, (metricFlow hG2 hR s (p0, Θ x0)).1)) :=
      (continuous_id.smul continuous_const).prodMk
        (continuous_fst.comp (hfl.comp (continuous_const.prodMk continuous_id)))
    have hnb : (metricPolarDomain hG2 hR p0 U) ×ˢ interior M ∈
        𝓝 (s0 • Θ x0, (metricFlow hG2 hR s0 (p0, Θ x0)).1) :=
      prod_mem_nhds (hPDo.mem_nhds hfoc0.2.1) (hΩo.mem_nhds hy0i)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcs.continuousAt.eventually hnb)
    set s1 := s0 + ε / 2 with hs1_def
    have hs1 : s1 • Θ x0 ∈ metricPolarDomain hG2 hR p0 U ∧
        (metricFlow hG2 hR s1 (p0, Θ x0)).1 ∈ interior M := by
      have h := hball (y := s1) (by
        rw [Real.dist_eq, hs1_def, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
      exact h
    have hs0 := hfoc0.1
    have hs1pos : 0 < s1 := by positivity
    rcases hdich x0 hx0M hne0 s1 hs1pos hs1.1 (interior_subset hs1.2) with hpos |
      ⟨s₀, hs₀, -, hbef, haft⟩
    · exfalso
      have h := hpos s0 ⟨hs0, by linarith⟩ (yiBasis 0) (yiBasis_ne_zero 0)
      rw [hfoc0.2.2 _ (yiBasis_ne_zero 0)] at h
      exact lt_irrefl 0 h
    -- the dichotomy's focus time is `s0`
    have hs₀eq : s₀ = s0 := by
      rcases lt_trichotomy s0 s₀ with h | h | h
      · have h' := hbef s0 ⟨hs0, h⟩ (yiBasis 0) (yiBasis_ne_zero 0)
        rw [hfoc0.2.2 _ (yiBasis_ne_zero 0)] at h'
        exact absurd h' (lt_irrefl 0)
      · exact h.symm
      · have h' := haft s0 ⟨h, by linarith⟩ (yiBasis 0) (yiBasis_ne_zero 0)
        rw [hfoc0.2.2 _ (yiBasis_ne_zero 0)] at h'
        exact absurd h' (lt_irrefl 0)
    -- a window `[a, b]` around `s0` on which the ray from `x0` stays in `M°`
    set δ := min ε s0 / 2 with hδ_def
    have hδ : 0 < δ := by positivity
    have hδε : δ ≤ ε / 2 := by have := min_le_left ε s0; linarith
    have hδs : δ ≤ s0 / 2 := by have := min_le_right ε s0; linarith
    set a := s0 - δ with ha_def
    set b := s0 + δ / 2 with hb_def
    have ha : 0 < a := by linarith
    have hab : a < b := by linarith
    have hbs1 : b < s1 := by linarith
    have hΘ0 := hΘc x0 hx0
    have hc1 : ContinuousAt (fun x => s1 • Θ x) x0 := hΘ0.continuousAt.const_smul s1
    have hc2 : ContinuousAt (fun x => (metricFlow hG2 hR s1 (p0, Θ x)).1) x0 := by
      have hin : ContinuousAt (fun x : Ed d => (((p0, Θ x) : Phase d), s1)) x0 :=
        (continuousAt_const.prodMk hΘ0.continuousAt).prodMk continuousAt_const
      exact ContinuousAt.comp (g := Prod.fst) (f := fun x => metricFlow hG2 hR s1 (p0, Θ x))
        (x := x0) continuous_fst.continuousAt (ContinuousAt.comp
          (g := fun q : Phase d × ℝ => metricFlow hG2 hR q.2 q.1)
          (f := fun x : Ed d => (((p0, Θ x) : Phase d), s1)) (x := x0) hfl.continuousAt hin)
    have hcx : ContinuousAt (fun x => (s1 • Θ x, (metricFlow hG2 hR s1 (p0, Θ x)).1)) x0 :=
      hc1.prodMk hc2
    have hevx := hcx.eventually (prod_mem_nhds (hPDo.mem_nhds hs1.1) (hΩo.mem_nhds hs1.2))
    -- tube: near `x0` the rays stay in `M°` on `[a, b]`
    have htube : ∀ᶠ x in 𝓝 x0, ∀ s ∈ Icc a b, (metricFlow hG2 hR s (p0, Θ x)).1 ∈ interior M := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      have hsi : (metricFlow hG2 hR s (p0, Θ x0)).1 ∈ interior M := (hball (y := s) (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])).2
      have hin : ContinuousAt (fun z : Ed d × ℝ => (((p0, Θ z.1) : Phase d), z.2)) (x0, s) :=
        (continuousAt_const.prodMk (ContinuousAt.comp (g := Θ) (f := Prod.fst) (x := (x0, s))
          hΘ0.continuousAt continuousAt_fst)).prodMk continuousAt_snd
      have hcz : ContinuousAt (fun z : Ed d × ℝ => (metricFlow hG2 hR z.2 (p0, Θ z.1)).1)
          (x0, s) :=
        ContinuousAt.comp (g := Prod.fst)
          (f := fun z : Ed d × ℝ => metricFlow hG2 hR z.2 (p0, Θ z.1)) (x := (x0, s))
          continuous_fst.continuousAt (ContinuousAt.comp
            (g := fun q : Phase d × ℝ => metricFlow hG2 hR q.2 q.1)
            (f := fun z : Ed d × ℝ => (((p0, Θ z.1) : Phase d), z.2)) (x := (x0, s))
            hfl.continuousAt hin)
      exact hcz.eventually (hΩo.mem_nhds hsi)
    have hop := yi_prop34_focus_open hG1 hG2 hR hU1 hU2 hφ0 rfl hp0U hΘ0 hu0 (hMU hx0M) hne0
      ha hab hbs1 hs1.1 (hbef _ ⟨ha, by linarith⟩) (haft _ ⟨by linarith, hbs1⟩)
      (τ := fun _ => s1) (by
        filter_upwards [hevx, hΩo.mem_nhds hx0] with x hx hxΩ
        exact ⟨hbs1, hdich x (interior_subset hxΩ) (hxp x hxΩ) s1 hs1pos hx.1
          (interior_subset hx.2)⟩)
    refine ⟨_, hop.and (hevx.and htube),
      fun x ⟨⟨⟨s, hs, hzero⟩, ⟨hxPD, _⟩, hxt⟩, hxΩ⟩ => ⟨⟨s, ?_, ?_⟩, hxΩ⟩⟩
    · have hu := (hspec x (interior_subset hxΩ) (hxp x hxΩ)).1
      have hspos : 0 < s := ha.trans hs.1
      exact ⟨hspos, (ray_mem hG2 hR hU2 hp0U hu hs1pos hxPD ⟨hspos, by linarith [hs.2]⟩).1,
        hzero⟩
    · exact hxt s ⟨hs.1.le, hs.2.le⟩
  -- closedness: a limit of foci with interior points is a focus with an interior point
  have hclosed : ∀ x ∈ interior M, x ∈ closure (A ∩ interior M) → x ∈ A ∩ interior M := by
    intro x hx hxcl
    have hxM := interior_subset hx
    have hne := hxp x hx
    obtain ⟨hu, hinx⟩ := hspec x hxM hne
    have hS : ∀ x' ∈ A ∩ interior M, ∃ s, IsYiFocusTime hG1 hG2 hR U φ0 n x' s ∧
        (metricFlow hG2 hR s (p0, Θ x')).1 ∈ interior M := fun x' h => h.1
    choose! sA hsA using hS
    set Fm : Ed d → Ed d := fun x' => (metricFlow hG2 hR (sA x') (p0, Θ x')).1 with hFm_def
    obtain ⟨y, hyM, hy⟩ := exists_mem_closure_graph hMc (S := A ∩ interior M) (f := Fm)
      (fun x' hx' => interior_subset (hsA x' hx').2) hxcl
    -- Yi's `y ∈ Σ` case: the limit is not on the boundary
    have hyi : y ∈ interior M := by
      by_contra hyi
      exact hfr (A ∩ interior M) Fm inter_subset_right
        (fun x' hx' => ⟨(hsA x' hx').2, sA x', (hsA x' hx').1, rfl⟩) x hx y
        ⟨subset_closure hyM, hyi⟩ hy
    have hyp : y ≠ p0 := fun h => hp0.2 (by rw [← h]; exact hyi)
    have hcz := yi_prop34_criticalZero_of_mem_closure hG1 hG2 hR hU1 hU2 hφ0 rfl hp0U (hMU hxM)
      (hMU hyM) hne hyp (closure_mono (by
        rintro _ ⟨x', hx', rfl⟩
        have hx'M := interior_subset hx'.2
        have hne' := hxp x' hx'.2
        exact yi_prop32_criticalZero_of_focus hG1 hG2 hR hU1 hU2 hφ0 (w := 0) hp0U (hMU hx'M)
          hne' (hspec x' hx'M hne').1 (hmatch x') (hsA x' hx').1.1 (hsA x' hx').1.2.1
          (by rw [shiftChart_zero_eq]; exact (hsA x' hx').1.2.2)) hy)
    obtain ⟨hℓ, hℓθ, hreach, hzero⟩ := yi_reach_polar_of_criticalZero hG1 hG2 hR hU1 hU2 hφ0
      (w := 0) hp0U (hMU hxM) (hMU hyM) hne hyp hcz hu (hmatch x) hnorm hinx (hin2 y hyM hyp)
    refine ⟨⟨_, ⟨hℓ, hℓθ, fun v _ => ?_⟩, by rw [hreach]; exact hyi⟩, hx⟩
    have h := hzero v
    rwa [shiftChart_zero_eq] at h
  obtain ⟨xs, hxs, hseed'⟩ := hseed
  have hsub := isPreconnected_subset_of_relClopen hΩc (C := A ∩ interior M) inter_subset_right
    ⟨xs, hseed', hxs⟩ hopen hclosed
  intro x hx
  exact (hsub hx).1

/-- **The seed of the clopen argument (Yi, Prop 3.3 at `p₀`).** Let `ν₁, ν₂` be the inward unit
conormals at `p₀ = φ₀ 0` for `G1`, `G2`, with both normal geodesics in `M` for a short time, the
`G1` one in `M°`. Then some interior point (on the `G1` normal geodesic) has a focus from `p₀`
with focus point in `M`. -/
theorem yi_focus_seed {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hMU : M ⊆ U)
    {φ0 : Ed 2 → Ed d} (hφ0 : ContDiff ℝ 3 φ0) (hp0U : φ0 0 ∈ U) {n : Ed d} (hn : n ≠ 0)
    (hcon : ∀ u, ⟪n, fderiv ℝ φ0 0 u⟫ = 0) (hinj : ∀ v, v ≠ 0 → fderiv ℝ φ0 0 v ≠ 0)
    (hnorm : ∀ v, (∀ u, ⟪v, fderiv ℝ φ0 0 u⟫ = 0) → ∃ c : ℝ, v = c • n)
    (hbd : ∀ u, ⟪n, u⟫ = 0 →
      ⟪(cometricEquiv hG1 (φ0 0)).symm u, u⟫ = ⟪(cometricEquiv hG2 (φ0 0)).symm u, u⟫)
    {ν1 ν2 : Ed d} (hν1 : metricHam G1 (φ0 0, ν1) = 1 / 2) (hν2 : metricHam G2 (φ0 0, ν2) = 1 / 2)
    (hcon1 : ∀ u, ⟪ν1, fderiv ℝ φ0 0 u⟫ = 0) (hcon2 : ∀ u, ⟪ν2, fderiv ℝ φ0 0 u⟫ = 0)
    (hin1 : 0 < ⟪n, G1 (φ0 0) ν1⟫) (hin2 : 0 < ⟪n, G2 (φ0 0) ν2⟫)
    (hMray : ∃ τM > 0, ∀ s ∈ Ioc 0 τM,
      (metricFlow hG1 hR s (φ0 0, ν1)).1 ∈ interior M ∧
        (metricFlow hG2 hR s (φ0 0, ν2)).1 ∈ interior M)
    (hII : YiCondII hG1 hG2 hR U M φ0 {0}) :
    ∃ x ∈ interior M, ∃ s, IsYiFocusTime hG1 hG2 hR U φ0 n x s ∧
      (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 n x)).1 ∈ interior M := by
  set p0 := φ0 0 with hp0_def
  obtain ⟨τM, hτM, hMr⟩ := hMray
  have hbdry : ∀ w ∈ ({0} : Set (Ed 2)), ∀ v,
      ⟪(cometricEquiv hG1 (φ0 w)).symm (fderiv ℝ φ0 w v), fderiv ℝ φ0 w v⟫ =
        ⟪(cometricEquiv hG2 (φ0 w)).symm (fderiv ℝ φ0 w v), fderiv ℝ φ0 w v⟫ := by
    rintro w rfl v; exact hbd _ (hcon v)
  obtain ⟨t0, ht0, hfoc⟩ := yi_prop33_focus hG1 hG2 hR (m := 2) (by norm_num) hU1 hU2 hφ0
    (ν1 := fun _ => ν1) (ν2 := fun _ => ν2) contDiff_const contDiff_const isCompact_singleton
    (by rintro w rfl; exact hp0U) (by rintro w rfl; exact hν1) (by rintro w rfl; exact hν2)
    (by rintro w rfl; exact hcon1) (by rintro w rfl; exact hcon2) (by rintro w rfl; exact hinj)
    hbdry ⟨τM, hτM, fun w hw s hs => by
      obtain rfl := hw
      exact ⟨interior_subset (hMr s hs).1, interior_subset (hMr s hs).2⟩⟩ hII
  set t := min (t0 / 2) (τM / 4) with ht_def
  have htpos : 0 < t := by positivity
  have htt0 : t < t0 := (min_le_left _ _).trans_lt (by linarith)
  have ht4 : 4 * t ≤ τM := by have := min_le_right (t0 / 2) (τM / 4); linarith
  obtain ⟨-, s₀, hs₀, hzero, -, -⟩ := hfoc 0 rfl t ⟨htpos, htt0⟩
  set x := (metricFlow hG1 hR t (p0, ν1)).1 with hx_def
  have hxΩ : x ∈ interior M := (hMr t ⟨htpos, by linarith⟩).1
  -- the `G1`-initial covector toward `x` is `ν₁`, and its matched covector is `ν₂`
  have htν1 : t • ν1 ∈ metricPolarDomain hG1 hR p0 U := by
    refine smul_mem_metricPolarDomain_of_flow hG1 hR hν1 htpos fun s hs => ?_
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero]; exact hp0U
    · exact hMU (interior_subset (hMr s ⟨h, by linarith [hs.2]⟩).1)
  have hθ1 : metricInitCovector hG1 hR U p0 x = ν1 := by
    rw [hx_def, ← metricExp_smul_unit hG1 hR hν1 htpos,
      metricInitCovector_ray hG1 hR hU1 hp0U hν1 htpos htν1]
  have hΘ : yiLaunch G2 hG1 hR U φ0 n x = ν2 := by
    have hspec := matchedCovector_spec hG1 hG2 hn hbd hν1 hin1
    obtain ⟨c1, hc1⟩ := hnorm ν1 hcon1
    obtain ⟨c2, hc2⟩ := hnorm ν2 hcon2
    have hm : yiLaunch G2 hG1 hR U φ0 n x = ν1 + matchedCoeff G2 p0 n ν1 • n := by
      rw [yiLaunch, hθ1, matchedCovector]
    have hν2' : ν2 = ν1 + (c2 - c1) • n := by rw [hc1, hc2, sub_smul]; abel
    have hcc := matched_covector_unique hG2 (p := p0) (n := n) (ξ := ν1)
      hspec.2.1 hspec.2.2 (hν2' ▸ hν2) (hν2' ▸ hin2)
    rw [hm, hν2', hcc]
  have hs₀pos : 0 < s₀ := (half_pos htpos).trans hs₀.1
  have hs₀τ : s₀ ≤ τM := by linarith [hs₀.2]
  have hsν2 : s₀ • ν2 ∈ metricPolarDomain hG2 hR p0 U := by
    refine smul_mem_metricPolarDomain_of_flow hG2 hR hν2 hs₀pos fun s hs => ?_
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero]; exact hp0U
    · exact hMU (interior_subset (hMr s ⟨h, hs.2.trans hs₀τ⟩).2)
  refine ⟨x, hxΩ, s₀, ⟨hs₀pos, by rw [hΘ]; exact hsν2, fun v hv => ?_⟩, ?_⟩
  · have h := hzero v hv
    rw [shiftChart_zero_eq] at h
    rw [hΘ]; exact h
  · rw [hΘ]; exact (hMr s₀ ⟨hs₀pos, hs₀τ⟩).2

/-- **Yi, Prop 3.4, the map `F`:** under the hypotheses of `yi_focus_exists` and `yi_focus_seed`,
every interior `x` has exactly one focus time from `p₀`, `yiFocusTime` is it, and
`F x = yiF x ∈ M°`. -/
theorem yi_focus_all {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hMc : IsCompact M) (hMU : M ⊆ U)
    (hM2 : IsMetricConvexIn hG2 hR U M) (hΩc : IsPreconnected (interior M))
    {φ0 : Ed 2 → Ed d} (hφ0 : ContDiff ℝ 3 φ0) (hp0 : φ0 0 ∈ frontier M) {n : Ed d} (hn : n ≠ 0)
    (hcon : ∀ u, ⟪n, fderiv ℝ φ0 0 u⟫ = 0) (hinj : ∀ v, v ≠ 0 → fderiv ℝ φ0 0 v ≠ 0)
    (hnorm : ∀ v, (∀ u, ⟪v, fderiv ℝ φ0 0 u⟫ = 0) → ∃ c : ℝ, v = c • n)
    (hbd : ∀ u, ⟪n, u⟫ = 0 →
      ⟪(cometricEquiv hG1 (φ0 0)).symm u, u⟫ = ⟪(cometricEquiv hG2 (φ0 0)).symm u, u⟫)
    (hin1 : ∀ x ∈ M, x ≠ φ0 0 → 0 < ⟪n, G1 (φ0 0) (metricInitCovector hG1 hR U (φ0 0) x)⟫)
    (hin2 : ∀ y ∈ M, y ≠ φ0 0 → 0 < ⟪n, G2 (φ0 0) (metricInitCovector hG2 hR U (φ0 0) y)⟫)
    (hII : YiCondII hG1 hG2 hR U M φ0 {0})
    (hfr : YiFocusAvoidsFrontier hG1 hG2 hR U M φ0 n)
    {ν1 ν2 : Ed d} (hν1 : metricHam G1 (φ0 0, ν1) = 1 / 2) (hν2 : metricHam G2 (φ0 0, ν2) = 1 / 2)
    (hcon1 : ∀ u, ⟪ν1, fderiv ℝ φ0 0 u⟫ = 0) (hcon2 : ∀ u, ⟪ν2, fderiv ℝ φ0 0 u⟫ = 0)
    (hν1in : 0 < ⟪n, G1 (φ0 0) ν1⟫) (hν2in : 0 < ⟪n, G2 (φ0 0) ν2⟫)
    (hMray : ∃ τM > 0, ∀ s ∈ Ioc 0 τM,
      (metricFlow hG1 hR s (φ0 0, ν1)).1 ∈ interior M ∧
        (metricFlow hG2 hR s (φ0 0, ν2)).1 ∈ interior M) :
    ∀ x ∈ interior M, IsYiFocusTime hG1 hG2 hR U φ0 n x (yiFocusTime hG1 hG2 hR U φ0 n x) ∧
      (∀ s, IsYiFocusTime hG1 hG2 hR U φ0 n x s → s = yiFocusTime hG1 hG2 hR U φ0 n x) ∧
      yiF hG1 hG2 hR U φ0 n x ∈ interior M := by
  have hp0U : φ0 0 ∈ U := hMU (hMc.isClosed.frontier_subset hp0)
  have hex := yi_focus_exists hG1 hG2 hR hU1 hU2 hMc hMU hM2 hΩc hφ0 hp0 hn hcon hinj hnorm hbd
    hin1 hin2 hII hfr (yi_focus_seed hG1 hG2 hR hU1 hU2 hMU hφ0 hp0U hn hcon hinj hnorm hbd hν1 hν2
      hcon1 hcon2 hν1in hν2in hMray hII)
  intro x hx
  have hxM := interior_subset hx
  have hne : x ≠ φ0 0 := fun h => hp0.2 (h ▸ hx)
  obtain ⟨s, hs, hsM⟩ := hex x hx
  have hspec := matchedCovector_spec hG1 hG2 hn hbd
    (metricHam_initCovector hG1 hR hU1 hp0U (hMU hxM) hne) (hin1 x hxM hne)
  have huniq : ∀ s', IsYiFocusTime hG1 hG2 hR U φ0 n x s' → s' = s := fun s' hs' =>
    yi_focusTime_unique hG1 hG2 hR hU2 hφ0 hp0U hspec.2.1
      (yi_launch_transverse hcon hinj hspec.2.2) hs' hs
  have heq := yiFocusTime_eq_of_unique hG1 hG2 hR hs huniq
  refine ⟨heq ▸ hs, fun s' hs' => heq ▸ huniq s' hs', ?_⟩
  rw [yiF_eq, heq]
  exact hsM

/-- **Yi, Prop 3.4, smoothness: `F = yiF` is differentiable on `M°`** (`C¹` at each interior point;
the focus time is the unique zero of the trace, so `yiFocusTime` is the local `C¹` focus time of
`yi_prop34_focusTime_contDiffAt`). Same hypotheses as `yi_focus_all`. -/
theorem yi_focus_contDiffAt {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hMc : IsCompact M) (hMU : M ⊆ U)
    (hM2 : IsMetricConvexIn hG2 hR U M) (hΩc : IsPreconnected (interior M))
    {φ0 : Ed 2 → Ed d} (hφ0 : ContDiff ℝ 3 φ0) (hp0 : φ0 0 ∈ frontier M) {n : Ed d} (hn : n ≠ 0)
    (hcon : ∀ u, ⟪n, fderiv ℝ φ0 0 u⟫ = 0) (hinj : ∀ v, v ≠ 0 → fderiv ℝ φ0 0 v ≠ 0)
    (hnorm : ∀ v, (∀ u, ⟪v, fderiv ℝ φ0 0 u⟫ = 0) → ∃ c : ℝ, v = c • n)
    (hbd : ∀ u, ⟪n, u⟫ = 0 →
      ⟪(cometricEquiv hG1 (φ0 0)).symm u, u⟫ = ⟪(cometricEquiv hG2 (φ0 0)).symm u, u⟫)
    (hin1 : ∀ x ∈ M, x ≠ φ0 0 → 0 < ⟪n, G1 (φ0 0) (metricInitCovector hG1 hR U (φ0 0) x)⟫)
    (hin2 : ∀ y ∈ M, y ≠ φ0 0 → 0 < ⟪n, G2 (φ0 0) (metricInitCovector hG2 hR U (φ0 0) y)⟫)
    (hII : YiCondII hG1 hG2 hR U M φ0 {0})
    (hfr : YiFocusAvoidsFrontier hG1 hG2 hR U M φ0 n)
    {ν1 ν2 : Ed d} (hν1 : metricHam G1 (φ0 0, ν1) = 1 / 2) (hν2 : metricHam G2 (φ0 0, ν2) = 1 / 2)
    (hcon1 : ∀ u, ⟪ν1, fderiv ℝ φ0 0 u⟫ = 0) (hcon2 : ∀ u, ⟪ν2, fderiv ℝ φ0 0 u⟫ = 0)
    (hν1in : 0 < ⟪n, G1 (φ0 0) ν1⟫) (hν2in : 0 < ⟪n, G2 (φ0 0) ν2⟫)
    (hMray : ∃ τM > 0, ∀ s ∈ Ioc 0 τM,
      (metricFlow hG1 hR s (φ0 0, ν1)).1 ∈ interior M ∧
        (metricFlow hG2 hR s (φ0 0, ν2)).1 ∈ interior M) :
    ∀ x ∈ interior M, ContDiffAt ℝ 1 (yiF hG1 hG2 hR U φ0 n) x := by
  have hall := yi_focus_all hG1 hG2 hR hU1 hU2 hMc hMU hM2 hΩc hφ0 hp0 hn hcon hinj hnorm hbd
    hin1 hin2 hII hfr hν1 hν2 hcon1 hcon2 hν1in hν2in hMray
  set p0 := φ0 0 with hp0_def
  set Θ := yiLaunch G2 hG1 hR U φ0 n with hΘ_def
  have hp0M : p0 ∈ M := hMc.isClosed.frontier_subset hp0
  have hp0U : p0 ∈ U := hMU hp0M
  have hxp : ∀ x ∈ interior M, x ≠ p0 := fun x hx h => hp0.2 (h ▸ hx)
  have hΩo : IsOpen (interior M) := isOpen_interior
  have hPDo : IsOpen (metricPolarDomain hG2 hR p0 U) :=
    isOpen_metricPolarDomain hG2 hR hU2.isOpen hp0U
  have hfl : Continuous (fun q : Phase d × ℝ => metricFlow hG2 hR q.2 q.1) :=
    (metricFlow_contDiff hG2 hR 0).continuous
  -- pointwise facts about the launch
  have hθ1 : ∀ x ∈ U, x ≠ p0 → metricHam G1 (p0, metricInitCovector hG1 hR U p0 x) = 1 / 2 :=
    fun x hx hne => metricHam_initCovector hG1 hR hU1 hp0U hx hne
  have hspec : ∀ x ∈ M, x ≠ p0 → metricHam G2 (p0, Θ x) = 1 / 2 ∧ 0 < ⟪n, G2 p0 (Θ x)⟫ := by
    intro x hx hne
    have h := matchedCovector_spec hG1 hG2 hn hbd (hθ1 x (hMU hx) hne) (hin1 x hx hne)
    exact ⟨h.2.1, h.2.2⟩
  have hmatch : ∀ x, ∀ u, ⟪metricInitCovector hG1 hR U p0 x - Θ x, fderiv ℝ φ0 0 u⟫ = 0 := by
    intro x u
    have h := matchedCovector_tangential (G2 := G2) p0 n (metricInitCovector hG1 hR U p0 x)
      (hcon u)
    rw [← neg_sub, inner_neg_left, neg_eq_zero]; exact h
  have htr : ∀ x ∈ M, x ≠ p0 → ∀ v, v ≠ 0 →
      fderiv ℝ φ0 0 v ∉ Submodule.span ℝ {G2 p0 (Θ x)} :=
    fun x hx hne => yi_launch_transverse hcon hinj (hspec x hx hne).2
  -- the launch is `C³` near interior points
  have hΘc : ∀ x ∈ interior M, ContDiffAt ℝ 3 Θ x := by
    intro x hx
    have hev : ∀ᶠ x' in 𝓝 x, metricHam G1 (p0, metricInitCovector hG1 hR U p0 x') = 1 / 2 := by
      filter_upwards [hΩo.mem_nhds hx] with x' hx'
      exact hθ1 x' (hMU (interior_subset hx')) (hxp x' hx')
    exact (yi_launch_contDiffAt hG1 hG2 hR hU1 hp0U (hMU (interior_subset hx)) (hxp x hx) hn hbd
      hev (hin1 x (interior_subset hx) (hxp x hx))).1
  -- rays from `p₀` that end in `M` stay in `M` (convexity)
  have hrayM : ∀ x ∈ M, x ≠ p0 → ∀ τ, 0 < τ → τ • Θ x ∈ metricPolarDomain hG2 hR p0 U →
      (metricFlow hG2 hR τ (p0, Θ x)).1 ∈ M →
      ∀ s ∈ Ioc 0 τ, (metricFlow hG2 hR s (p0, Θ x)).1 ∈ M := by
    intro x hx hne τ hτ hτθ hτM s hs
    have hu := (hspec x hx hne).1
    have h := hM2 p0 hp0M (τ • Θ x) hτθ (by rwa [metricExp_smul_unit hG2 hR hu hτ]) (s / τ)
      ⟨div_pos hs.1 hτ, (div_le_one hτ).2 hs.2⟩
    rwa [smul_smul, div_mul_cancel₀ _ hτ.ne', metricExp_smul_unit hG2 hR hu hs.1] at h
  -- Yi's condition (ii) gives Prop 3.1's semidefiniteness along rays in `M`
  have hsemi : ∀ x ∈ M, x ≠ p0 → ∀ s, 0 < s → s • Θ x ∈ metricPolarDomain hG2 hR p0 U →
      (metricFlow hG2 hR s (p0, Θ x)).1 ∈ M →
      (∀ v, 0 ≤ yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s v) ∨
        (∀ v, yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s v ≤ 0) := by
    intro x hx hne s hs hsθ hyM
    have hu := (hspec x hx hne).1
    set y := (metricFlow hG2 hR s (p0, Θ x)).1 with hy_def
    obtain ⟨-, hyU, hyp⟩ := ray_mem hG2 hR hU2 hp0U hu hs hsθ ⟨hs, le_rfl⟩
    have hcrit : ∀ v, fderiv ℝ (yiR hG1 hG2 hR U x y) (φ0 0) (fderiv ℝ φ0 0 v) = 0 := by
      intro v
      have key := yiR_critical_along_matchedRay hG1 hG2 hR hU1 hU2 hp0U (hMU hx) hne hu
        (T := range (fderiv ℝ φ0 0)) (by rintro _ ⟨u, rfl⟩; exact hmatch x u) hs hsθ
      rw [metricExp_smul_unit hG2 hR hu hs] at key
      exact key.2 _ ⟨v, rfl⟩
    have hII' := hII 0 (mem_singleton 0) x hx y hyM hne hyp hcrit
    have heq : ∀ v, fderiv ℝ (fderiv ℝ (fun v' => yiR hG1 hG2 hR U x y (shiftChart φ0 0 v'))) 0
        v v = yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s v := by
      intro v
      rw [shiftChart_zero_eq]
      have := fderiv_fderiv_yiR_comp hG1 hG2 hR hU1 hU2 hφ0 hp0U (hMU hx) hyU hne hyp
        hy_def.symm v
      rwa [shiftChart_zero_eq] at this
    rcases hII' with h | h
    · exact Or.inl fun v => heq v ▸ h v
    · exact Or.inr fun v => heq v ▸ h v
  -- Prop 3.1 along a ray that ends in `M`
  have hdich : ∀ x ∈ M, x ≠ p0 → ∀ τ, 0 < τ → τ • Θ x ∈ metricPolarDomain hG2 hR p0 U →
      (metricFlow hG2 hR τ (p0, Θ x)).1 ∈ M →
      (∀ s ∈ Ioo 0 τ, PosDef (yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s)) ∨
        ∃ s₀ ∈ Ioo 0 τ, (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s₀ v = 0) ∧
          (∀ s ∈ Ioo 0 s₀, PosDef (yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s)) ∧
          ∀ s ∈ Ioo s₀ τ, NegDef (yiQ hG1 hG2 hR U φ0 p0 (Θ x) x s) := by
    intro x hx hne τ hτ hτθ hτM
    have hu := (hspec x hx hne).1
    refine yi_prop31_focus_dichotomy hG1 hG2 hR hU2 hφ0 rfl hp0U hu hτ hτθ (htr x hx hne) ?_
    intro s hs
    have hsθ := (ray_mem hG2 hR hU2 hp0U hu hτ hτθ ⟨hs.1, hs.2.le⟩).1
    exact hsemi x hx hne s hs.1 hsθ (hrayM x hx hne τ hτ hτθ hτM s ⟨hs.1, hs.2.le⟩)
  intro x0 hx0
  obtain ⟨hfoc0, huniq0, hF0⟩ := hall x0 hx0
  set s0 := yiFocusTime hG1 hG2 hR U φ0 n x0 with hs0_def
  have hx0M := interior_subset hx0
  have hne0 := hxp x0 hx0
  have hu0 := (hspec x0 hx0M hne0).1
  have hy0i : (metricFlow hG2 hR s0 (p0, Θ x0)).1 ∈ interior M := hF0
  have hcs : Continuous (fun s : ℝ => (s • Θ x0, (metricFlow hG2 hR s (p0, Θ x0)).1)) :=
    (continuous_id.smul continuous_const).prodMk
      (continuous_fst.comp (hfl.comp (continuous_const.prodMk continuous_id)))
  have hnb : (metricPolarDomain hG2 hR p0 U) ×ˢ interior M ∈
      𝓝 (s0 • Θ x0, (metricFlow hG2 hR s0 (p0, Θ x0)).1) :=
    prod_mem_nhds (hPDo.mem_nhds hfoc0.2.1) (hΩo.mem_nhds hy0i)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcs.continuousAt.eventually hnb)
  set s1 := s0 + ε / 2 with hs1_def
  have hs1 : s1 • Θ x0 ∈ metricPolarDomain hG2 hR p0 U ∧
      (metricFlow hG2 hR s1 (p0, Θ x0)).1 ∈ interior M := hball (y := s1) (by
    rw [Real.dist_eq, hs1_def, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  have hs0 := hfoc0.1
  have hs1pos : 0 < s1 := by positivity
  rcases hdich x0 hx0M hne0 s1 hs1pos hs1.1 (interior_subset hs1.2) with hpos |
    ⟨s₀, hs₀, -, hbef, haft⟩
  · exfalso
    have h := hpos s0 ⟨hs0, by linarith⟩ (yiBasis 0) (yiBasis_ne_zero 0)
    rw [hfoc0.2.2 _ (yiBasis_ne_zero 0)] at h
    exact lt_irrefl 0 h
  have hΘ0 := hΘc x0 hx0
  have hc1 : ContinuousAt (fun x => s1 • Θ x) x0 := hΘ0.continuousAt.const_smul s1
  have hc2 : ContinuousAt (fun x => (metricFlow hG2 hR s1 (p0, Θ x)).1) x0 := by
    have hin : ContinuousAt (fun x : Ed d => (((p0, Θ x) : Phase d), s1)) x0 :=
      (continuousAt_const.prodMk hΘ0.continuousAt).prodMk continuousAt_const
    exact ContinuousAt.comp (g := Prod.fst) (f := fun x => metricFlow hG2 hR s1 (p0, Θ x))
      (x := x0) continuous_fst.continuousAt (ContinuousAt.comp
        (g := fun q : Phase d × ℝ => metricFlow hG2 hR q.2 q.1)
        (f := fun x : Ed d => (((p0, Θ x) : Phase d), s1)) (x := x0) hfl.continuousAt hin)
  have hevx := (hc1.prodMk hc2).eventually
    (prod_mem_nhds (hPDo.mem_nhds hs1.1) (hΩo.mem_nhds hs1.2))
  have hsm : 0 < s₀ / 2 := by linarith [hs₀.1]
  have hsmp : s₀ / 2 < (s₀ + s1) / 2 := by linarith [hs₀.1, hs₀.2]
  have hspτ : (s₀ + s1) / 2 < s1 := by linarith [hs₀.2]
  have hop := yi_prop34_focus_open hG1 hG2 hR hU1 hU2 hφ0 rfl hp0U hΘ0 hu0 (hMU hx0M) hne0
    hsm hsmp hspτ hs1.1 (hbef _ ⟨hsm, by linarith [hs₀.1]⟩)
    (haft _ ⟨by linarith [hs₀.2], hspτ⟩) (τ := fun _ => s1) (by
      filter_upwards [hevx, hΩo.mem_nhds hx0] with x hx hxΩ
      exact ⟨hspτ, hdich x (interior_subset hxΩ) (hxp x hxΩ) s1 hs1pos hx.1
        (interior_subset hx.2)⟩)
  -- near `x₀`, `yiFocusTime` is the focus time in `(s₋, s₊)`
  have hloc : ∀ᶠ x in 𝓝 x0, metricHam G2 (p0, Θ x) = 1 / 2 ∧
      (s₀ + s1) / 2 < s1 ∧ s1 • Θ x ∈ metricPolarDomain hG2 hR p0 U ∧
      (∀ v, v ≠ 0 → fderiv ℝ φ0 0 v ∉ Submodule.span ℝ {G2 p0 (Θ x)}) ∧
      yiFocusTime hG1 hG2 hR U φ0 n x ∈ Ioo 0 s1 ∧
      (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U φ0 p0 (Θ x) x (yiFocusTime hG1 hG2 hR U φ0 n x) v = 0) ∧
      yiFocusTime hG1 hG2 hR U φ0 n x < (s₀ + s1) / 2 := by
    filter_upwards [hop, hevx, hΩo.mem_nhds hx0] with x ⟨s, hs, hzero⟩ hx hxΩ
    have hxM := interior_subset hxΩ
    have hne := hxp x hxΩ
    have hu := (hspec x hxM hne).1
    have hspos : 0 < s := hsm.trans hs.1
    have hfs : IsYiFocusTime hG1 hG2 hR U φ0 n x s :=
      ⟨hspos, (ray_mem hG2 hR hU2 hp0U hu hs1pos hx.1 ⟨hspos, by linarith [hs.2]⟩).1, hzero⟩
    have heq : yiFocusTime hG1 hG2 hR U φ0 n x = s := ((hall x hxΩ).2.1 s hfs).symm
    rw [heq]
    exact ⟨hu, hspτ, hx.1, htr x hxM hne, ⟨hspos, by linarith [hs.2]⟩, hzero, hs.2⟩
  have hb : s0 < (s₀ + s1) / 2 := hloc.self_of_nhds.2.2.2.2.2.2
  exact yi_prop34_focusMap_contDiffAt hG1 hG2 hR hU1 hU2 hφ0 rfl hp0U hΘ0 (hMU hx0M) hne0
    (sstar := yiFocusTime hG1 hG2 hR U φ0 n) (τ := fun _ => s1) hb
    (hloc.mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩)

end Focus

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
