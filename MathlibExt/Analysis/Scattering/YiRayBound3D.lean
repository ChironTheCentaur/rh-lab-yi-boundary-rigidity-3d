/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiSigmaCrit3D
public import MathlibExt.Analysis.Scattering.YiFocusFrontier3D

/-!
# The ray bound `τ` of Prop 3.2 over `Σ` (BR3, W3b, ray bound)

PARTIAL. `yiTau G2 hG1 hR U M h y₀ x p`: a time `T > d₂(p, y₀)` up to which the matched ray from
`p` (covector `yiXi .. x p`) stays in the polar domain and in `M`, if there is one, else `0`.
At a Lagrange critical zero `p` of `R(x, y₀, ·)` with `y₀ ∈ M°` there is one
(`yiTau_exists_of_crit`: the matched ray reaches `y₀` at time `d₂(p, y₀)` by
`yi_reach_polar_of_criticalZero`, stays in `M` before by convexity, and in `M°` a little after).
So `YiSigmaDataCrit` and the dichotomy at critical points hold for `τ = yiTau` with no ray-bound
input (`yiSigmaDataCrit_of`, `yiChartDichotomy_at`).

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

variable {d : ℕ}

section Tau

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- The ray property of a time `T` for the matched ray from `p`. -/
def YiRayOK (U M : Set (Ed d)) (h : Ed d → ℝ) (y0 x p : Ed d) (T : ℝ) : Prop :=
  0 < T ∧ metricPolarCalib hG2 hR U p y0 < T ∧
    T • yiXi G2 hG1 hR U h x p ∈ metricPolarDomain hG2 hR p U ∧
    ∀ s ∈ Ioo 0 T, (metricFlow hG2 hR s (p, yiXi G2 hG1 hR U h x p)).1 ∈ M

open Classical in
/-- **The ray bound**: some `T` with `YiRayOK`, or `0` if there is none. -/
noncomputable def yiTau (U M : Set (Ed d)) (h : Ed d → ℝ) (y0 x p : Ed d) : ℝ :=
  if hT : ∃ T, YiRayOK hG1 hG2 hR U M h y0 x p T then Classical.choose hT else 0

lemma yiTau_spec {U M : Set (Ed d)} {h : Ed d → ℝ} {y0 x p : Ed d}
    (hT : ∃ T, YiRayOK hG1 hG2 hR U M h y0 x p T) :
    YiRayOK hG1 hG2 hR U M h y0 x p (yiTau hG1 hG2 hR U M h y0 x p) := by
  simp only [yiTau, hT, ↓reduceDIte]
  exact Classical.choose_spec hT

/-- `s • ξ` lies in the polar domain for `s < yiTau` (star shape; vacuous when `yiTau = 0`). -/
lemma yiTau_dom {U M : Set (Ed d)} {h : Ed d → ℝ} {y0 x p : Ed d} :
    ∀ s ∈ Ioo 0 (yiTau hG1 hG2 hR U M h y0 x p),
      s • yiXi G2 hG1 hR U h x p ∈ metricPolarDomain hG2 hR p U := by
  intro s hs
  by_cases hT : ∃ T, YiRayOK hG1 hG2 hR U M h y0 x p T
  · obtain ⟨hpos, -, hdom, -⟩ := yiTau_spec hG1 hG2 hR hT
    have h' := smul_mem_metricPolarDomain hG2 hR hdom
      (r := s / yiTau hG1 hG2 hR U M h y0 x p) ⟨div_pos hs.1 hpos, (div_le_one hpos).2 hs.2.le⟩
    rwa [smul_smul, div_mul_cancel₀ _ hpos.ne'] at h'
  · have h0 : yiTau hG1 hG2 hR U M h y0 x p = 0 := by simp only [yiTau, hT, ↓reduceDIte]
    rw [h0] at hs
    exact absurd (hs.1.trans hs.2) (lt_irrefl 0)

/-- **Prop 3.1 dichotomy at one point of an immersed chart** (`yiChartDichotomy_of` with the ray
facts at `φ w` only). -/
theorem yiChartDichotomy_at {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {M Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) {x y0 : Ed d} (hSU : Sig ⊆ U) (hx : x ∈ U)
    (hxM : x ∈ M) (hxS : x ∉ Sig) {N ξ : Ed d → Ed d} {τ : Ed d → ℝ}
    (hD : YiSigmaDataCrit hG1 hG2 hR U Sig h N ξ τ x y0)
    {φ : Ed 2 → Ed d} {V : Set (Ed 2)} (hφ : IsImmersedChartOn Sig φ V)
    (hII : YiCondII hG1 hG2 hR U M φ V) {w : Ed 2} (hw : w ∈ V) (hτpos : 0 < τ (φ w))
    (hτdom : τ (φ w) • ξ (φ w) ∈ metricPolarDomain hG2 hR (φ w) U)
    (hrayM : ∀ s ∈ Ioo 0 (τ (φ w)), (metricFlow hG2 hR s (φ w, ξ (φ w))).1 ∈ M) :
    YiChartDichotomy hG1 hG2 hR U φ ξ τ x w := by
  obtain ⟨hrange, -, hmatch', -⟩ := yi_chart_local_crit hG1 hR hd hh hh0 hhL hD.hN hD.hmatch hφ hw
  have hφ' := hφ
  obtain ⟨hφc, -, hφV, hinj⟩ := hφ'
  set p := φ w
  have hpS : p ∈ Sig := hφV ⟨w, hw, rfl⟩
  have hpU := hSU hpS
  have hxp : x ≠ p := fun e => hxS (e ▸ hpS)
  have hunit := hD.hξ1 p hpS
  have hT := hτpos
  have hTθ := hτdom
  have hyr : ∀ s ∈ Ioc 0 (τ p), s • ξ p ∈ metricPolarDomain hG2 hR p U ∧
      (metricFlow hG2 hR s (p, ξ p)).1 ∈ U ∧ (metricFlow hG2 hR s (p, ξ p)).1 ≠ p :=
    fun s hs => ray_mem hG2 hR hU2 hpU hunit hT hTθ hs
  have hmatchR : ∀ u ∈ range (fderiv ℝ φ w),
      ⟪metricInitCovector hG1 hR U p x - ξ p, u⟫ = 0 := by
    rintro _ ⟨v, rfl⟩; exact hmatch' v
  have hcrit : ∀ s ∈ Ioc 0 (τ p), ∀ v, fderiv ℝ (yiR hG1 hG2 hR U x
      (metricFlow hG2 hR s (p, ξ p)).1) p (fderiv ℝ φ w v) = 0 := by
    intro s hs v
    have h' := (yiR_critical_along_matchedRay hG1 hG2 hR hU1 hU2 hpU hx hxp
      hunit hmatchR hs.1 (hyr s hs).1).2 _ ⟨v, rfl⟩
    rwa [metricExp_smul_unit hG2 hR hunit hs.1] at h'
  have hφw := contDiff_shiftChart hφc w
  have hsemi : ∀ s ∈ Ioo 0 (τ p),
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
    intro v hv hmem
    rw [fderiv_shiftChart_zero] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have hk : fderiv ℝ h p (fderiv ℝ φ w v) = 0 := by
      have : fderiv ℝ φ w v ∈ LinearMap.ker (fderiv ℝ h p : Ed d →ₗ[ℝ] ℝ) :=
        hrange ▸ ⟨v, rfl⟩
      simpa using this
    have h0 : ⟪N p, fderiv ℝ φ w v⟫ = 0 := by rw [hD.hN p hpS]; exact hk
    rw [← hc, real_inner_smul_right] at h0
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact h1
      · exact absurd h1 (hD.hin p hpS).ne'
    apply hv
    apply hinj w hw
    rw [map_zero, ← hc, hc0, zero_smul]
  exact yi_prop31_focus_dichotomy hG1 hG2 hR hU2 hφw (shiftChart_zero φ w) hpU hunit hT hTθ
    htr hsemi


/-- **The ray bound exists at a Lagrange critical zero.** If `p ∈ Σ` is a Lagrange critical zero of
`R(x, y₀, ·)` with `y₀ ∈ M°`, the matched ray from `p` reaches `y₀` at time `d₂(p, y₀)`, stays in
`M` before (convexity of `M`), and in the polar domain and `M°` a little after. -/
theorem yiTau_exists_of_crit {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {M Sig : Set (Ed d)}
    (hM2 : IsMetricConvexIn hG2 hR U M) (hcov : IsImmersedChartCovered Sig) {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) (hSU : Sig ⊆ U) {x y0 : Ed d} (hx : x ∈ U)
    (hxS : x ∉ Sig) (hy0i : y0 ∈ interior M) (hMU : M ⊆ U) (hyS : y0 ∉ Sig) {p : Ed d}
    (hpS : p ∈ Sig) (hpM : p ∈ M)
    (hbd : ∀ u, fderiv ℝ h p u = 0 →
      ⟪(cometricEquiv hG1 p).symm u, u⟫ = ⟪(cometricEquiv hG2 p).symm u, u⟫)
    (hin1 : 0 < ⟪yiN h p, G1 p (metricInitCovector hG1 hR U p x)⟫)
    (hin2 : 0 < ⟪yiN h p, G2 p (metricInitCovector hG2 hR U p y0)⟫)
    (hlag : IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h p) :
    ∃ T, YiRayOK hG1 hG2 hR U M h y0 x p T := by
  obtain ⟨φ, V, hφ, -, w0, hw0, hφw0, -⟩ := hcov p hpS
  subst hφw0
  have hpU := hSU hpS
  have hy0U := hMU (interior_subset hy0i)
  have hxp : x ≠ φ w0 := fun e => hxS (e ▸ hpS)
  have hyp : y0 ≠ φ w0 := fun e => hyS (e ▸ hpS)
  set ξ := yiXi G2 hG1 hR U h x (φ w0) with hξ_def
  have hspec := matchedCovector_spec hG1 hG2 (yiN_ne_zero (hhL _ hpS))
    (fun u hu => hbd u (by rw [← inner_yiN]; exact hu))
    (metricHam_metricInitCovector hG1 hR hU1 hpU hx hxp) hin1
  have hu : metricHam G2 (φ w0, ξ) = 1 / 2 := hspec.2.1
  have hmatchS : ∀ q ∈ Sig, ∀ u, fderiv ℝ h q u = 0 →
      ⟪metricInitCovector hG1 hR U q x - yiXi G2 hG1 hR U h x q, u⟫ = 0 := by
    intro q _ u hu'
    have := matchedCovector_tangential (G2 := G2) q (yiN h q) (metricInitCovector hG1 hR U q x)
      (u := u) (by rw [inner_yiN]; exact hu')
    rw [yiXi, ← neg_sub, inner_neg_left, this, neg_zero]
  obtain ⟨-, -, hmatch', hnorm⟩ := yi_chart_local_crit hG1 hR hd hh hh0 hhL
    (fun q _ u => inner_yiN h q u) hmatchS hφ hw0
  have hcz := (yi_chart_criticalZero_iff hG1 hG2 hR hU1 hU2 hd hh hh0 hhL hSU hx hy0U hxS hyS hφ
    hw0).2 hlag
  obtain ⟨hℓ, hℓθ, hreach, -⟩ := yi_reach_polar_of_criticalZero hG1 hG2 hR hU1 hU2 hφ.1 (w := w0)
    hpU hx hy0U hxp hyp hcz hu hmatch' hnorm hspec.2.2 hin2
  set ℓ := metricPolarCalib hG2 hR U (φ w0) y0 with hℓ_def
  have hPDo : IsOpen (metricPolarDomain hG2 hR (φ w0) U) :=
    isOpen_metricPolarDomain hG2 hR hU2.isOpen hpU
  have hfl : Continuous (fun q : Phase d × ℝ => metricFlow hG2 hR q.2 q.1) :=
    (metricFlow_contDiff hG2 hR 0).continuous
  have hcs : Continuous (fun s : ℝ => (s • ξ, (metricFlow hG2 hR s (φ w0, ξ)).1)) :=
    (continuous_id.smul continuous_const).prodMk
      (continuous_fst.comp (hfl.comp (continuous_const.prodMk continuous_id)))
  have hnb : (metricPolarDomain hG2 hR (φ w0) U) ×ˢ interior M ∈
      𝓝 (ℓ • ξ, (metricFlow hG2 hR ℓ (φ w0, ξ)).1) := by
    rw [hreach]; exact prod_mem_nhds (hPDo.mem_nhds hℓθ) (isOpen_interior.mem_nhds hy0i)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcs.continuousAt.eventually hnb)
  refine ⟨ℓ + ε / 2, by positivity, by linarith, (hball (y := ℓ + ε / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)).1, ?_⟩
  intro s hs
  rcases le_or_gt s ℓ with hsl | hsl
  · have hyM : (metricFlow hG2 hR ℓ (φ w0, ξ)).1 ∈ M := by
      rw [hreach]; exact interior_subset hy0i
    have h' := hM2 (φ w0) hpM (ℓ • ξ) hℓθ (by rwa [metricExp_smul_unit hG2 hR hu hℓ]) (s / ℓ)
      ⟨div_pos hs.1 hℓ, (div_le_one hℓ).2 hsl⟩
    rwa [smul_smul, div_mul_cancel₀ _ hℓ.ne', metricExp_smul_unit hG2 hR hu hs.1] at h'
  · exact interior_subset (hball (y := s) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2])).2

/-- **`YiSigmaDataCrit` for `τ = yiTau`**, from Yi's standing hypotheses only: equal induced
boundary metrics, strict convexity (`θ₁_p(x)`, `θ₂_p(y₀)` inward), convexity of `M`. -/
theorem yiSigmaDataCrit_of {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {M Sig : Set (Ed d)}
    (hM2 : IsMetricConvexIn hG2 hR U M) (hcov : IsImmersedChartCovered Sig) {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) (hSU : Sig ⊆ U) (hSM : Sig ⊆ M) (hMU : M ⊆ U)
    {x y0 : Ed d} (hx : x ∈ U) (hxS : x ∉ Sig) (hy0i : y0 ∈ interior M) (hyS : y0 ∉ Sig)
    (hbd : ∀ p ∈ Sig, ∀ u, fderiv ℝ h p u = 0 →
      ⟪(cometricEquiv hG1 p).symm u, u⟫ = ⟪(cometricEquiv hG2 p).symm u, u⟫)
    (hin1 : ∀ p ∈ Sig, 0 < ⟪yiN h p, G1 p (metricInitCovector hG1 hR U p x)⟫)
    (hin2 : ∀ p ∈ Sig, 0 < ⟪yiN h p, G2 p (metricInitCovector hG2 hR U p y0)⟫) :
    YiSigmaDataCrit hG1 hG2 hR U Sig h (yiN h) (yiXi G2 hG1 hR U h x)
      (yiTau hG1 hG2 hR U M h y0 x) x y0 := by
  have hspec : ∀ p ∈ Sig, _ := fun p hp =>
    matchedCovector_spec hG1 hG2 (yiN_ne_zero (hhL p hp))
      (fun u hu => hbd p hp u (by rw [← inner_yiN]; exact hu))
      (metricHam_metricInitCovector hG1 hR hU1 (hSU hp) hx (fun e => hxS (e ▸ hp))) (hin1 p hp)
  refine ⟨fun p _ u => inner_yiN h p u, fun p hp => (hspec p hp).2.1, ?_, fun p hp =>
    (hspec p hp).2.2, hin2, fun p _ => yiTau_dom hG1 hG2 hR, fun p hp hlag => ?_⟩
  · intro p hp u hu
    have := matchedCovector_tangential (G2 := G2) p (yiN h p) (metricInitCovector hG1 hR U p x)
      (u := u) (by rw [inner_yiN]; exact hu)
    rw [yiXi, ← neg_sub, inner_neg_left, this, neg_zero]
  · exact (yiTau_spec hG1 hG2 hR (yiTau_exists_of_crit hG1 hG2 hR hU1 hU2 hd hM2 hcov hh hh0 hhL
      hSU hx hxS hy0i hMU hyS hp (hSM hp) (hbd p hp) (hin1 p hp) (hin2 p hp) hlag)).2.1

/-- **The dichotomy at critical points of every immersed chart for `τ = yiTau`.** -/
theorem yiChartDichotomy_crit_of {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {M Sig : Set (Ed d)}
    (hM2 : IsMetricConvexIn hG2 hR U M) (hcov : IsImmersedChartCovered Sig) {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0)
    (hhL : ∀ p ∈ Sig, fderiv ℝ h p ≠ 0) (hSU : Sig ⊆ U) (hSM : Sig ⊆ M) (hMU : M ⊆ U)
    {x y0 : Ed d} (hx : x ∈ U) (hxM : x ∈ M) (hxS : x ∉ Sig) (hy0i : y0 ∈ interior M)
    (hyS : y0 ∉ Sig)
    (hbd : ∀ p ∈ Sig, ∀ u, fderiv ℝ h p u = 0 →
      ⟪(cometricEquiv hG1 p).symm u, u⟫ = ⟪(cometricEquiv hG2 p).symm u, u⟫)
    (hin1 : ∀ p ∈ Sig, 0 < ⟪yiN h p, G1 p (metricInitCovector hG1 hR U p x)⟫)
    (hin2 : ∀ p ∈ Sig, 0 < ⟪yiN h p, G2 p (metricInitCovector hG2 hR U p y0)⟫)
    {φ : Ed 2 → Ed d} {V : Set (Ed 2)} (hφ : IsImmersedChartOn Sig φ V)
    (hII : YiCondII hG1 hG2 hR U M φ V) :
    ∀ w ∈ V, IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h (φ w) →
      YiChartDichotomy hG1 hG2 hR U φ (yiXi G2 hG1 hR U h x) (yiTau hG1 hG2 hR U M h y0 x) x w := by
  intro w hw hlag
  have hpS : φ w ∈ Sig := hφ.2.2.1 ⟨w, hw, rfl⟩
  obtain ⟨hT, -, hTθ, hray⟩ := yiTau_spec hG1 hG2 hR (yiTau_exists_of_crit hG1 hG2 hR hU1 hU2 hd
    hM2 hcov hh hh0 hhL hSU hx hxS hy0i hMU hyS hpS (hSM hpS) (hbd _ hpS) (hin1 _ hpS)
    (hin2 _ hpS) hlag)
  exact yiChartDichotomy_at hG1 hG2 hR hU1 hU2 hd hh hh0 hhL hSU hx hxM hxS
    (yiSigmaDataCrit_of hG1 hG2 hR hU1 hU2 hd hM2 hcov hh hh0 hhL hSU hSM hMU hx hxS hy0i hyS hbd
      hin1 hin2) hφ hII hw hT hTθ hray

/-- **Prop 3.2 over `Σ` in the form `YiOnMatchedRays` wants**, for one `x`: `ξ p` is a `G2`-unit
covector matched to `θ₁_p(x)` on the tangent cone of `Σ` at `p` (tangent cone `⊆ ker Dh`), and
`y₀ = exp₂_p(s₁ ξ p)`. -/
theorem yi_matchedRay_of_sigma_crit {U : Set (Ed d)} {Sig : Set (Ed d)} {h : Ed d → ℝ}
    (hh : ∀ p ∈ Sig, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ Sig, h p = 0) {x y0 : Ed d}
    {N ξ : Ed d → Ed d} {τ : Ed d → ℝ} (hD : YiSigmaDataCrit hG1 hG2 hR U Sig h N ξ τ x y0)
    {p : Ed d} (hp : p ∈ Sig) (h1 : ∃ s1 ∈ Ioo 0 (τ p), (metricFlow hG2 hR s1 (p, ξ p)).1 = y0) :
    ∃ ξ2 : Ed d, metricHam G2 (p, ξ2) = 1 / 2 ∧
      (∀ w ∈ tangentConeAt ℝ Sig p, ⟪metricInitCovector hG1 hR U p x - ξ2, w⟫ = 0) ∧
      ∃ s : ℝ, 0 < s ∧ s • ξ2 ∈ metricPolarDomain hG2 hR p U ∧
        y0 = metricExp hG2 hR p (s • ξ2) := by
  obtain ⟨s1, hs1, hy⟩ := h1
  refine ⟨ξ p, hD.hξ1 p hp, fun w hw => ?_, s1, hs1.1, hD.hdom p hp s1 hs1, ?_⟩
  · have hk := tangentConeAt_subset_ker hh0 hp
      ((hh p hp).differentiableAt (by norm_num)).hasFDerivAt hw
    exact hD.hmatch p hp w (by simpa using hk)
  · rw [metricExp_smul_unit hG2 hR (hD.hξ1 p hp) hs1.1, hy]

/-- **`YiOnMatchedRays` for Yi's map `F = yiF`** (W3b step (3)). `F` is built from the immersed
chart `φ₀` at `p₀ = φ₀ 0` with conormal `N p₀`; for every interior `x` a focus from `p₀` exists
(W3b step (2), `hfoc`), and the matched covector family `ξ x` agrees at `p₀` with Yi's launch
covector. Then for every interior `x`, `F x` lies on the matched ray from every `p ∈ ∂M`. -/
theorem yi_onMatchedRays_yiF_crit {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {M : Set (Ed d)}
    (hSU : frontier M ⊆ U) (hIU : interior M ⊆ U) (hS : IsPreconnected (frontier M))
    (hcov : IsImmersedChartCovered (frontier M)) {h : Ed d → ℝ}
    (hh : ∀ p ∈ frontier M, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ frontier M, h p = 0)
    (hhL : ∀ p ∈ frontier M, fderiv ℝ h p ≠ 0) {N : Ed d → Ed d} {ξ : Ed d → Ed d → Ed d}
    {τ : Ed d → Ed d → ℝ} {φ0 : Ed 2 → Ed d} {V0 : Set (Ed 2)}
    (hφ0 : IsImmersedChartOn (frontier M) φ0 V0) (h00 : (0 : Ed 2) ∈ V0)
    (hξ0 : ∀ x ∈ interior M, ξ x (φ0 0) = yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)
    (hfoc : ∀ x ∈ interior M, ∃ s, IsYiFocusTime hG1 hG2 hR U φ0 (N (φ0 0)) x s)
    (hFU : ∀ x ∈ interior M, yiF hG1 hG2 hR U φ0 (N (φ0 0)) x ∈ U)
    (hFS : ∀ x ∈ interior M, yiF hG1 hG2 hR U φ0 (N (φ0 0)) x ∉ frontier M)
    (hD : ∀ x ∈ interior M, YiSigmaDataCrit hG1 hG2 hR U (frontier M) h N (ξ x) (τ x) x
      (yiF hG1 hG2 hR U φ0 (N (φ0 0)) x))
    (hdich : ∀ x ∈ interior M, ∀ φ V, IsImmersedChartOn (frontier M) φ V → ∀ w ∈ V,
      IsLagrangeCriticalZero (yiR hG1 hG2 hR U x (yiF hG1 hG2 hR U φ0 (N (φ0 0)) x)) h (φ w) →
      YiChartDichotomy hG1 hG2 hR U φ (ξ x) (τ x) x w)
    (hopen : ∀ x ∈ interior M, ∀ φ V, IsImmersedChartOn (frontier M) φ V → IsPreconnected V →
      ∀ w ∈ V, YiChartFocus hG1 hG2 hR U φ (ξ x) (τ x) x (yiF hG1 hG2 hR U φ0 (N (φ0 0)) x) w →
        ∃ W ∈ 𝓝 w, ∀ w' ∈ W ∩ V,
          YiChartFocus hG1 hG2 hR U φ (ξ x) (τ x) x (yiF hG1 hG2 hR U φ0 (N (φ0 0)) x) w') :
    YiOnMatchedRays hG1 hG2 hR U M (yiF hG1 hG2 hR U φ0 (N (φ0 0))) := by
  intro x hx p hp
  set y0 := yiF hG1 hG2 hR U φ0 (N (φ0 0)) x with hy0_def
  have hxS : x ∉ frontier M := fun h' => h'.2 hx
  have hxU := hIU hx
  -- the seed at `p₀ = φ₀ 0`: the focus from `p₀` is a Lagrange critical zero
  have hseed : IsLagrangeCriticalZero (yiR hG1 hG2 hR U x y0) h (φ0 0) := by
    obtain ⟨hrange, h0, hmatch', -⟩ :=
      yi_chart_local_crit hG1 hR hd hh hh0 hhL (hD x hx).hN (hD x hx).hmatch hφ0 h00
    obtain ⟨hφc, -, hφV, -⟩ := hφ0
    have hpS : φ0 0 ∈ frontier M := hφV ⟨0, h00, rfl⟩
    have hpU := hSU hpS
    have hxp : x ≠ φ0 0 := fun e => hxS (e ▸ hpS)
    have hyS : y0 ∉ frontier M := hFS x hx
    have hyp : y0 ≠ φ0 0 := fun e => hyS (by rw [e]; exact hpS)
    obtain ⟨hs, hsd, hsQ⟩ := yiFocusTime_spec hG1 hG2 hR (hfoc x hx)
    rw [← hξ0 x hx] at hsd hsQ
    have hsh : shiftChart φ0 0 = φ0 := funext fun v => by simp [shiftChart]
    have hcz := yi_prop32_criticalZero_of_focus hG1 hG2 hR hU1 hU2 hφc hpU hxU hxp
      ((hD x hx).hξ1 _ hpS) hmatch' hs hsd (by rw [hsh]; exact hsQ)
    have hyF : (metricFlow hG2 hR (yiFocusTime hG1 hG2 hR U φ0 (N (φ0 0)) x)
        (φ0 0, ξ x (φ0 0))).1 = y0 := by rw [hξ0 x hx, hy0_def, yiF_eq]
    rw [hyF] at hcz
    have hfc : ContDiffAt ℝ 2 (yiR hG1 hG2 hR U x y0) (φ0 0) :=
      ((contDiffAt_polarCalib_base hG2 hR hU2 hpU (hFU x hx) hyp).sub
        (contDiffAt_polarCalib_base hG1 hR hU1 hpU hxU hxp)).of_le (by norm_num)
    exact (isCriticalZero_comp_iff hfc (hh _ hpS) (hφc.contDiffAt.of_le (by norm_num)) h0
      (hhL _ hpS) hrange).1 hcz
  have hall := yi_prop32_on_sigma_crit hG1 hG2 hR hU1 hU2 hd hS hcov hh hh0 hhL hSU hxU (hFU x hx)
    hxS (hFS x hx) (hD x hx) (hdich x hx) (hopen x hx) (hφ0.2.2.1 ⟨0, h00, rfl⟩) hseed
  obtain ⟨ξ2, h1, h2, s, hs, hsd, hy⟩ :=
    yi_matchedRay_of_sigma_crit hG1 hG2 hR hh hh0 (hD x hx) hp (hall p hp).2
  exact ⟨ξ2, h1, h2, s, hs, hsd, hy⟩


/-- **Yi's `y ∈ Σ` case of the closedness step of Prop 3.4.** Foci from `p₀ = φ₀ 0` with
interior focus points do not accumulate on `∂M` over an interior point. -/
theorem yi_focusAvoidsFrontier_crit {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) (hd : d = 3) {M : Set (Ed d)}
    (hSU : frontier M ⊆ U) (hIU : interior M ⊆ U) (hS : IsPreconnected (frontier M))
    (hcov : IsImmersedChartCovered (frontier M)) {h : Ed d → ℝ}
    (hh : ∀ p ∈ frontier M, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ frontier M, h p = 0)
    (hhL : ∀ p ∈ frontier M, fderiv ℝ h p ≠ 0) {N : Ed d → Ed d} {ξ : Ed d → Ed d → Ed d}
    {τ : Ed d → Ed d → ℝ} {φ0 : Ed 2 → Ed d} {V0 : Set (Ed 2)}
    (hφ0 : IsImmersedChartOn (frontier M) φ0 V0) (h00 : (0 : Ed 2) ∈ V0)
    (hN : ∀ p ∈ frontier M, ∀ u, ⟪N p, u⟫ = fderiv ℝ h p u)
    (hξ : ∀ x ∈ interior M, ∀ p ∈ frontier M,
      ξ x p = matchedCovector G2 p (N p) (metricInitCovector hG1 hR U p x))
    (hbd : ∀ p ∈ frontier M, ∀ u, ⟪N p, u⟫ = 0 →
      ⟪(cometricEquiv hG1 p).symm u, u⟫ = ⟪(cometricEquiv hG2 p).symm u, u⟫)
    (hin1 : ∀ p ∈ frontier M, ∀ x ∈ interior M,
      0 < ⟪N p, G1 p (metricInitCovector hG1 hR U p x)⟫)
    (hD : ∀ x ∈ interior M, ∀ s, IsYiFocusTime hG1 hG2 hR U φ0 (N (φ0 0)) x s →
      (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)).1 ∈ interior M →
      YiSigmaDataCrit hG1 hG2 hR U (frontier M) h N (ξ x) (τ x) x
        (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)).1)
    (hdich : ∀ x ∈ interior M, ∀ s, IsYiFocusTime hG1 hG2 hR U φ0 (N (φ0 0)) x s →
      (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)).1 ∈ interior M →
      ∀ φ V, IsImmersedChartOn (frontier M) φ V → ∀ w ∈ V,
        IsLagrangeCriticalZero (yiR hG1 hG2 hR U x
          (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)).1) h (φ w) →
        YiChartDichotomy hG1 hG2 hR U φ (ξ x) (τ x) x w)
    (hopen : ∀ x ∈ interior M, ∀ s, IsYiFocusTime hG1 hG2 hR U φ0 (N (φ0 0)) x s →
      (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)).1 ∈ interior M →
      ∀ φ V, IsImmersedChartOn (frontier M) φ V → IsPreconnected V → ∀ w ∈ V,
        YiChartFocus hG1 hG2 hR U φ (ξ x) (τ x) x
          (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)).1 w →
        ∃ W ∈ 𝓝 w, ∀ w' ∈ W ∩ V, YiChartFocus hG1 hG2 hR U φ (ξ x) (τ x) x
          (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x)).1 w') :
    YiFocusAvoidsFrontier hG1 hG2 hR U M φ0 (N (φ0 0)) := by
  intro S Fm hSM hFm x hx y hy hcl
  have hxU := hIU hx
  have hyU := hSU hy
  have hxS : x ∉ frontier M := fun h' => h'.2 hx
  -- an immersed chart at `y`
  obtain ⟨φ, V, hφ, hVc, w0, hw0, hφw0, -⟩ := hcov y hy
  subst hφw0
  have hxy : x ≠ φ w0 := fun e => hxS (e ▸ hy)
  have hφc : ContDiff ℝ 3 φ := hφ.1
  set ψ := shiftChart φ w0 with hψ_def
  have hψc : ContDiff ℝ 3 ψ := contDiff_shiftChart hφc w0
  have hψ0 : ψ 0 = φ w0 := shiftChart_zero φ w0
  have hDψ : fderiv ℝ ψ 0 = fderiv ℝ φ w0 := fderiv_shiftChart_zero φ w0
  -- the conormal at `y`
  have hn : N (φ w0) ≠ 0 := by
    intro h0
    apply hhL _ hy
    ext u
    rw [← hN _ hy u, h0, inner_zero_left]
    rfl
  have hcon : ∀ u, ⟪N (φ w0), fderiv ℝ ψ 0 u⟫ = 0 := by
    intro u
    rw [hDψ, hN _ hy]
    have hφd : DifferentiableAt ℝ φ w0 := (hφc.differentiable (by norm_num)) w0
    have hhd : DifferentiableAt ℝ h (φ w0) := (hh _ hy).differentiableAt (by norm_num)
    have h0 : ∀ᶠ w' in 𝓝 w0, h (φ w') = 0 := by
      filter_upwards [hφ.2.1.mem_nhds hw0] with w' hw' using hh0 _ (hφ.2.2.1 ⟨w', hw', rfl⟩)
    have hle := range_fderiv_le_ker hφd hhd h0
    have hmem : fderiv ℝ φ w0 u ∈ LinearMap.ker (fderiv ℝ h (φ w0) : Ed d →ₗ[ℝ] ℝ) :=
      hle ⟨u, rfl⟩
    simpa using hmem
  have hinj : ∀ v, v ≠ 0 → fderiv ℝ ψ 0 v ≠ 0 := by
    intro v hv h0
    rw [hDψ] at h0
    exact hv (hφ.2.2.2 w0 hw0 (by rw [h0, map_zero]))
  -- the launch from `y`
  set Θ : Ed d → Ed d := fun x' =>
    matchedCovector G2 (φ w0) (N (φ w0)) (metricInitCovector hG1 hR U (φ w0) x') with hΘ_def
  have hΩo : IsOpen (interior M) := isOpen_interior
  have hunit1 : ∀ᶠ x' in 𝓝 x,
      metricHam G1 (φ w0, metricInitCovector hG1 hR U (φ w0) x') = 1 / 2 := by
    filter_upwards [hΩo.mem_nhds hx] with x' hx'
    exact metricHam_initCovector hG1 hR hU1 hyU (hIU hx') fun e => (e ▸ hy).2 hx'
  obtain ⟨hΘc, hΘev⟩ := yi_launch_contDiffAt hG1 hG2 hR hU1 hyU hxU hxy hn (hbd _ hy) hunit1
    (hin1 _ hy x hx)
  have hunit : ∀ᶠ x' in 𝓝 x, metricHam G2 (φ w0, Θ x') = 1 / 2 :=
    hΘev.mono fun x' hx' => hx'.1
  have htr : ∀ᶠ x' in 𝓝 x, ∀ v, v ≠ 0 →
      fderiv ℝ ψ 0 v ∉ Submodule.span ℝ {G2 (φ w0) (Θ x')} :=
    hΘev.mono fun x' hx' => yi_launch_transverse hcon hinj hx'.2.1
  -- Lemma 3.1 at the launch point `y`: foci from `y` of points near `x` avoid a neighbourhood
  obtain ⟨W, hW, hev⟩ := yi_prop34_focus_avoids_pole_local hG1 hG2 hR hU1 hU2 hψc hψ0 hyU hΘc
    hxU hxy hunit htr
  have hNb : {x' | ∀ s, 0 < s → s • Θ x' ∈ metricPolarDomain hG2 hR (φ w0) U →
      (∃ v, v ≠ 0 ∧ yiQ hG1 hG2 hR U ψ (φ w0) (Θ x') x' s v = 0) →
      (metricFlow hG2 hR s (φ w0, Θ x')).1 ∉ W} ×ˢ W ∈ 𝓝 (x, φ w0) := prod_mem_nhds hev hW
  obtain ⟨_, ⟨hz1, hz2⟩, x', hx'S, rfl⟩ := mem_closure_iff_nhds.1 hcl _ hNb
  -- the focus of `x'` from `p₀` and its point `y'`
  have hx' : x' ∈ interior M := hSM hx'S
  obtain ⟨hy'i, s', hfoc, hFe⟩ := hFm x' hx'S
  set y' := (metricFlow hG2 hR s' (φ0 0, yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x')).1 with hy'_def
  have hy'i' : y' ∈ interior M := hFe ▸ hy'i
  have hDx := hD x' hx' s' hfoc hy'i'
  have hx'U := hIU hx'
  have hy'U := hIU hy'i'
  have hx'S : x' ∉ frontier M := fun h' => h'.2 hx'
  have hy'S : y' ∉ frontier M := fun h' => h'.2 hy'i'
  -- the seed of Prop 3.2 at `p₀`
  have hseed : IsLagrangeCriticalZero (yiR hG1 hG2 hR U x' y') h (φ0 0) := by
    obtain ⟨hrange, h0, hmatch', -⟩ :=
      yi_chart_local_crit hG1 hR hd hh hh0 hhL hDx.hN hDx.hmatch hφ0 h00
    obtain ⟨hφ0c, -, hφ0V, -⟩ := hφ0
    have hpS : φ0 0 ∈ frontier M := hφ0V ⟨0, h00, rfl⟩
    have hpU := hSU hpS
    have hxp : x' ≠ φ0 0 := fun e => hx'S (e ▸ hpS)
    have hyp : y' ≠ φ0 0 := fun e => hy'S (by rw [e]; exact hpS)
    have hξ0 : ξ x' (φ0 0) = yiLaunch G2 hG1 hR U φ0 (N (φ0 0)) x' := hξ x' hx' _ hpS
    have hsd := hfoc.2.1
    have hsQ := hfoc.2.2
    rw [← hξ0] at hsd hsQ
    have hsh : shiftChart φ0 0 = φ0 := shiftChart_zero_eq φ0
    have hcz := yi_prop32_criticalZero_of_focus hG1 hG2 hR hU1 hU2 hφ0c hpU hx'U hxp
      (hDx.hξ1 _ hpS) hmatch' hfoc.1 hsd (by rw [hsh]; exact hsQ)
    have hyF : (metricFlow hG2 hR s' (φ0 0, ξ x' (φ0 0))).1 = y' := by rw [hξ0]
    rw [hyF] at hcz
    have hfc : ContDiffAt ℝ 2 (yiR hG1 hG2 hR U x' y') (φ0 0) :=
      ((contDiffAt_polarCalib_base hG2 hR hU2 hpU hy'U hyp).sub
        (contDiffAt_polarCalib_base hG1 hR hU1 hpU hx'U hxp)).of_le (by norm_num)
    exact (isCriticalZero_comp_iff hfc (hh _ hpS) (hφ0c.contDiffAt.of_le (by norm_num)) h0
      (hhL _ hpS) hrange).1 hcz
  -- Prop 3.2 over `Σ`: `y'` is the focus from `y` for `x'`, in the chart `φ` at `w0`
  have hall := yi_prop32_on_sigma_crit hG1 hG2 hR hU1 hU2 hd hS hcov hh hh0 hhL hSU hx'U hy'U
    hx'S hy'S hDx (hdich x' hx' s' hfoc hy'i') (hopen x' hx' s' hfoc hy'i')
    (hφ0.2.2.1 ⟨0, h00, rfl⟩) hseed
  obtain ⟨s1, hs1, hQ, hreach⟩ := (yiChartFocus_iff_lagrange_crit hG1 hG2 hR hU1 hU2 hd hh hh0 hhL
    hSU hx'U hy'U hx'S hy'S hDx hφ (hdich x' hx' s' hfoc hy'i' φ V hφ) hw0).2 (hall _ hy).1
  have hξy : ξ x' (φ w0) = Θ x' := hξ x' hx' _ hy
  rw [hξy] at hQ hreach
  have hdom : s1 • Θ x' ∈ metricPolarDomain hG2 hR (φ w0) U := hξy ▸ hDx.hdom _ hy s1 hs1
  obtain ⟨v, hv⟩ := exists_ne (0 : Ed 2)
  refine hz1 s1 hs1.1 hdom ⟨v, hv, hQ v hv⟩ ?_
  rw [hreach]
  convert hz2 using 1


end Tau

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
