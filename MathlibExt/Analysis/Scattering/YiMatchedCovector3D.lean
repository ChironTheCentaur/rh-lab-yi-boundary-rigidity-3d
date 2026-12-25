/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusWiring3D

/-!
# Yi's matched covector, explicitly, and its smoothness (BR3, wiring rung W1)

At a boundary point `p` with conormal `n` (the induced metrics agree on `{⟨n, ·⟩ = 0}`), the
matched covector of a `G1`-unit inward covector `ξ` is the `G2`-unit inward covector with the
same tangential part, `ξ + c(ξ) • n` with `c(ξ) = −b/a + √((1 − Q)/a)`, `a = ⟨n, G2 n⟩`,
`b = ⟨n, G2 ξ⟩`, `Q = ⟨ξ, G2 ξ⟩ − b²/a` (`exists_matched_covector`, `YiFocusIndependence3D`).

* `matchedCovector`, `matchedCovector_spec`: the formula is `G2`-unit and inward, and `Q < 1`.
* `contDiffAt_matchedCovector`: smooth in `ξ` where `Q < 1`.
* `contDiffAt_initCovector_target`: the `G1`-initial covector `θ₁_p(x)` at `p` toward `x` is
  `C^n` in the target `x`.
* `yi_launch_contDiffAt`: Yi's launch family `Θ x = matched(θ₁_p(x))` of Prop 3.4 is `C³` at
  `x₀`, `G2`-unit, inward and tangentially matched for `x` near `x₀`. This discharges the named
  inputs `hΘ` and `hunit` of `yi_prop34_closed_at` and `yi_prop34_focusTime_contDiffAt` for Yi's
  data.

This is a machine check of a step of Yi's proof under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

section Matched

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)

/-- The discriminant quantity `Q(ξ) = ⟨ξ, G2 ξ⟩ − ⟨n, G2 ξ⟩² / ⟨n, G2 n⟩`. -/
noncomputable def matchedQ (G2 : Ed d → Ed d →L[ℝ] Ed d) (p n ξ : Ed d) : ℝ :=
  ⟪ξ, G2 p ξ⟫ - ⟪n, G2 p ξ⟫ ^ 2 / ⟪n, G2 p n⟫

/-- The coefficient `c(ξ) = −b/a + √((1 − Q)/a)`. -/
noncomputable def matchedCoeff (G2 : Ed d → Ed d →L[ℝ] Ed d) (p n ξ : Ed d) : ℝ :=
  -(⟪n, G2 p ξ⟫ / ⟪n, G2 p n⟫) + Real.sqrt ((1 - matchedQ G2 p n ξ) / ⟪n, G2 p n⟫)

/-- **Yi's matched covector**, `ξ + c(ξ) • n`. -/
noncomputable def matchedCovector (G2 : Ed d → Ed d →L[ℝ] Ed d) (p n ξ : Ed d) : Ed d :=
  ξ + matchedCoeff G2 p n ξ • n

/-- **The explicit matched covector works.** Under the hypotheses of `exists_matched_covector`,
`Q(ξ) < 1` and `ξ + c(ξ) • n` is a `G2`-unit inward covector. -/
theorem matchedCovector_spec {p n ξ1 : Ed d} (hn : n ≠ 0)
    (hbd : ∀ u, ⟪n, u⟫ = 0 →
      ⟪(cometricEquiv hG1 p).symm u, u⟫ = ⟪(cometricEquiv hG2 p).symm u, u⟫)
    (hξ : metricHam G1 (p, ξ1) = 1 / 2) (hin : 0 < ⟪n, G1 p ξ1⟫) :
    matchedQ G2 p n ξ1 < 1 ∧ metricHam G2 (p, matchedCovector G2 p n ξ1) = 1 / 2 ∧
      0 < ⟪n, G2 p (matchedCovector G2 p n ξ1)⟫ := by
  set a := ⟪n, G2 p n⟫ with ha_def
  have ha : 0 < a := hG2.pos p n hn
  set b := ⟪n, G2 p ξ1⟫ with hb_def
  set e := ⟪ξ1, G2 p ξ1⟫ with he_def
  set η := ξ1 - (b / a) • n with hη_def
  set u0 := G2 p η with hu0_def
  have hsym2 : ⟪ξ1, G2 p n⟫ = b := by rw [← hG2.symm, real_inner_comm]
  have hnu0 : ⟪n, u0⟫ = 0 := by
    simp only [u0, η, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
    rw [← hb_def, ← ha_def]; field_simp; ring
  have hg2 : (cometricEquiv hG2 p).symm u0 = η := by
    rw [hu0_def, ← coe_cometricEquiv hG2 p]; exact (cometricEquiv hG2 p).symm_apply_apply η
  set Q := ⟪η, u0⟫ with hQ_def
  have hQe : Q = e - b ^ 2 / a := by
    simp only [Q, u0, η, map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hsym2]
    rw [← he_def, ← hb_def, ← ha_def]; field_simp; ring
  have hQm : matchedQ G2 p n ξ1 = Q := by rw [matchedQ, hQe]
  have hξu0 : ⟪ξ1, u0⟫ = Q := by
    have h1 : ⟪ξ1, u0⟫ = ⟪η, u0⟫ + (b / a) * ⟪n, u0⟫ := by
      simp only [η, inner_sub_left, real_inner_smul_left]; ring
    rw [h1, hnu0]; simp [Q]
  have hg1 : ⟪(cometricEquiv hG1 p).symm u0, u0⟫ = Q := by rw [hbd u0 hnu0, hg2]
  have hQ1 : Q < 1 := by
    by_cases hu : u0 ∈ Submodule.span ℝ {G1 p ξ1}
    · obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hu
      have hk0 : k = 0 := by
        have : ⟪n, u0⟫ = k * ⟪n, G1 p ξ1⟫ := by rw [← hk, real_inner_smul_right]
        rw [hnu0] at this
        rcases mul_eq_zero.1 this.symm with h | h
        · exact h
        · exact absurd h hin.ne'
      have : u0 = 0 := by rw [← hk, hk0, zero_smul]
      have : Q = 0 := by simp [Q, this]
      linarith
    · have := lead_pos hG1 hξ hu
      rw [hg1, hξu0] at this
      nlinarith
  have hdisc : 0 < (1 - Q) / a := div_pos (by linarith) ha
  set r := Real.sqrt ((1 - Q) / a) with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 hdisc
  have hr2 : r ^ 2 = (1 - Q) / a := Real.sq_sqrt hdisc.le
  have hc : matchedCoeff G2 p n ξ1 = -(b / a) + r := by rw [matchedCoeff, hQm]
  refine ⟨hQm ▸ hQ1, ?_, ?_⟩
  · rw [matchedCovector, hc]
    have hexp : metricHam G2 (p, ξ1 + (-(b / a) + r) • n) =
        1 / 2 * (e + 2 * (-(b / a) + r) * b + (-(b / a) + r) ^ 2 * a) := by
      simp only [metricHam, map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hsym2]
      rw [← he_def, ← hb_def, ← ha_def]; ring
    rw [hexp]
    have : (-(b / a) + r) ^ 2 * a = b ^ 2 / a - 2 * b * r + r ^ 2 * a := by
      field_simp; ring
    rw [this, hr2, hQe] at *
    field_simp; ring
  · rw [matchedCovector, hc]
    simp only [map_add, map_smul, inner_add_right, real_inner_smul_right]
    rw [← hb_def, ← ha_def]
    have : b + (-(b / a) + r) * a = r * a := by field_simp; ring
    rw [this]; exact mul_pos hr ha

/-- The matched covector has the tangential part of `ξ`: `⟨matched ξ − ξ, u⟩ = 0` on `n⊥`. -/
lemma matchedCovector_tangential (p n ξ : Ed d) {u : Ed d} (hu : ⟪n, u⟫ = 0) :
    ⟪matchedCovector G2 p n ξ - ξ, u⟫ = 0 := by
  simp [matchedCovector, real_inner_smul_left, hu]

include hG2 in
/-- **The matched covector is smooth in `ξ`** where `Q(ξ) < 1`. -/
theorem contDiffAt_matchedCovector {p n ξ0 : Ed d} (hn : n ≠ 0) (hQ : matchedQ G2 p n ξ0 < 1)
    (k : ℕ) : ContDiffAt ℝ k (matchedCovector G2 p n) ξ0 := by
  have ha : 0 < ⟪n, G2 p n⟫ := hG2.pos p n hn
  have hb : ContDiff ℝ k (fun ξ : Ed d => ⟪n, G2 p ξ⟫) :=
    contDiff_const.inner ℝ ((G2 p).contDiff)
  have hQc : ContDiff ℝ k (fun ξ : Ed d => matchedQ G2 p n ξ) := by
    unfold matchedQ
    exact (contDiff_id.inner ℝ ((G2 p).contDiff)).sub ((hb.pow 2).div_const _)
  have hsq : ContDiffAt ℝ k (fun ξ : Ed d => Real.sqrt ((1 - matchedQ G2 p n ξ) / ⟪n, G2 p n⟫))
      ξ0 := by
    refine ContDiffAt.sqrt ((contDiffAt_const.sub hQc.contDiffAt).div_const _) ?_
    exact (div_pos (by linarith) ha).ne'
  have hc : ContDiffAt ℝ k (fun ξ : Ed d => matchedCoeff G2 p n ξ) ξ0 :=
    ((hb.div_const _).neg.contDiffAt).add hsq
  exact contDiffAt_id.add (hc.smul contDiffAt_const)

end Matched

section Launch

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- **The initial covector at `p` toward `x` is `C^k` in the target `x`.** -/
theorem contDiffAt_initCovector_target {U : Set (Ed d)} (hU : IsMetricSimpleOn hG1 hR U)
    {p x0 : Ed d} (hp : p ∈ U) (hx : x0 ∈ U) (hne : x0 ≠ p) (k : ℕ) :
    ContDiffAt ℝ k (fun x => metricInitCovector hG1 hR U p x) x0 := by
  obtain ⟨ξ, hξ, hξe⟩ := (hU.bijOn p hp).surjOn ⟨hx, hne⟩
  have hr := contDiffAt_metricPolarCalib_joint hG1 hR hU hp hξ (k + 1) (by omega)
  rw [hξe] at hr
  have hsw : ContDiffAt ℝ (k + 1)
      (Function.uncurry fun (x' : Ed d) (p' : Ed d) => metricPolarCalib hG1 hR U p' x')
      (x0, (fun _ : Ed d => p) x0) :=
    ContDiffAt.comp (g := fun q : Ed d × Ed d => metricPolarCalib hG1 hR U q.1 q.2)
      (f := fun z : Ed d × Ed d => (z.2, z.1)) (x0, p) hr
      (contDiffAt_snd.prodMk contDiffAt_fst)
  have hD : ContDiffAt ℝ k
      (fun x' => fderiv ℝ (fun p' => metricPolarCalib hG1 hR U p' x') p) x0 :=
    ContDiffAt.fderiv hsw contDiffAt_const (by norm_cast)
  have hev : (fun x => metricInitCovector hG1 hR U p x) =ᶠ[𝓝 x0]
      fun x' => -dualCoord d (fderiv ℝ (fun p' => metricPolarCalib hG1 hR U p' x') p) := by
    have hnhds : U ∩ {p}ᶜ ∈ 𝓝 x0 :=
      inter_mem (hU.isOpen.mem_nhds hx) (isOpen_compl_singleton.mem_nhds hne)
    filter_upwards [hnhds] with x' hx'
    rw [(hasFDerivAt_metricPolarCalib_base hG1 hR hU hp hx'.1 hx'.2).fderiv,
      dualCoord_innerSL, neg_neg]
  exact (((dualCoord d).contDiff.contDiffAt.comp x0 hD).neg).congr_of_eventuallyEq hev

/-- **Yi's launch family for Prop 3.4 is admissible.** At a boundary point `p ∈ U` with conormal
`n` (induced metrics agree on `n⊥`), let `θ₁_p(x)` be `G1`-unit and inward at `x₀`. Then
`Θ x = matched(θ₁_p(x))` is `C³` at `x₀`, and for `x` near `x₀` it is `G2`-unit, inward, and has
the tangential part of `θ₁_p(x)`. -/
theorem yi_launch_contDiffAt {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U) {p n x0 : Ed d}
    (hp : p ∈ U) (hx : x0 ∈ U) (hne : x0 ≠ p) (hn : n ≠ 0)
    (hbd : ∀ u, ⟪n, u⟫ = 0 →
      ⟪(cometricEquiv hG1 p).symm u, u⟫ = ⟪(cometricEquiv hG2 p).symm u, u⟫)
    (hunit1 : ∀ᶠ x in 𝓝 x0, metricHam G1 (p, metricInitCovector hG1 hR U p x) = 1 / 2)
    (hin1 : 0 < ⟪n, G1 p (metricInitCovector hG1 hR U p x0)⟫) :
    ContDiffAt ℝ 3 (fun x => matchedCovector G2 p n (metricInitCovector hG1 hR U p x)) x0 ∧
      ∀ᶠ x in 𝓝 x0,
        metricHam G2 (p, matchedCovector G2 p n (metricInitCovector hG1 hR U p x)) = 1 / 2 ∧
        0 < ⟪n, G2 p (matchedCovector G2 p n (metricInitCovector hG1 hR U p x))⟫ ∧
        ∀ u, ⟪n, u⟫ = 0 → ⟪matchedCovector G2 p n (metricInitCovector hG1 hR U p x) -
          metricInitCovector hG1 hR U p x, u⟫ = 0 := by
  have hθ := contDiffAt_initCovector_target hG1 hR hU1 hp hx hne 3
  have hin : ∀ᶠ x in 𝓝 x0, 0 < ⟪n, G1 p (metricInitCovector hG1 hR U p x)⟫ := by
    have hc : ContinuousAt (fun x => ⟪n, G1 p (metricInitCovector hG1 hR U p x)⟫) x0 :=
      continuousAt_const.inner ((G1 p).continuous.continuousAt.comp hθ.continuousAt)
    exact hc.eventually (lt_mem_nhds hin1)
  have hspec : ∀ᶠ x in 𝓝 x0, matchedQ G2 p n (metricInitCovector hG1 hR U p x) < 1 ∧
      metricHam G2 (p, matchedCovector G2 p n (metricInitCovector hG1 hR U p x)) = 1 / 2 ∧
      0 < ⟪n, G2 p (matchedCovector G2 p n (metricInitCovector hG1 hR U p x))⟫ := by
    filter_upwards [hunit1, hin] with x h1 h2
    exact matchedCovector_spec hG1 hG2 hn hbd h1 h2
  refine ⟨?_, ?_⟩
  · have hQ := hspec.self_of_nhds.1
    exact ContDiffAt.comp (g := matchedCovector G2 p n) x0
      (contDiffAt_matchedCovector hG2 hn hQ 3) hθ
  · filter_upwards [hspec] with x hx
    exact ⟨hx.2.1, hx.2.2, fun u hu => matchedCovector_tangential _ _ _ hu⟩

end Launch

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
