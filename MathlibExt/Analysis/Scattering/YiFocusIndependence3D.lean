/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiNearBoundaryFocus3D

/-!
# Yi's Proposition 3.2: the matched covector (BR3, rung T2e-a)

PARTIAL. Setting (Yi, arXiv 2612.02842, §3): two cometrics `G1`, `G2`, a boundary point `p`
with Euclidean normal `n` (so `T_pΣ = {u : ⟨n, u⟩ = 0}`), and equal induced boundary metrics
at `p`: `|u|²_{g1} = |u|²_{g2}` for `u ∈ T_pΣ`.

In Yi's proof of Prop 3.2 the ray of `G2` matched to a unit inward covector `ξ1` of `G1` is the
one whose covector `ξ2` has the same tangential part (`ξ2 - ξ1 ∈ span n`), is unit for `G2` and
points inward. Here:

* `exists_matched_covector`: such a `ξ2 = ξ1 + c • n` exists;
* `matched_covector_unique`: the coefficient `c` is unique.

Not yet done (Yi's Prop 3.2 proper): openness of the focus set and smoothness of the focus time
(implicit function theorem on the trace), `dZ = 0`, the rank-one exclusion (constant rank
theorem, not in Mathlib), and the open-closed argument on `Σ`.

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

/-- **The matched covector exists.** If the induced metrics agree on `{⟨n, ·⟩ = 0}` and `ξ1` is a
unit inward covector of `G1`, then some `ξ1 + c • n` is a unit inward covector of `G2`. -/
theorem exists_matched_covector {p n ξ1 : Ed d} (hn : n ≠ 0)
    (hbd : ∀ u, ⟪n, u⟫ = 0 →
      ⟪(cometricEquiv hG1 p).symm u, u⟫ = ⟪(cometricEquiv hG2 p).symm u, u⟫)
    (hξ : metricHam G1 (p, ξ1) = 1 / 2) (hin : 0 < ⟪n, G1 p ξ1⟫) :
    ∃ c : ℝ, metricHam G2 (p, ξ1 + c • n) = 1 / 2 ∧ 0 < ⟪n, G2 p (ξ1 + c • n)⟫ := by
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
  refine ⟨-(b / a) + r, ?_, ?_⟩
  · have hexp : metricHam G2 (p, ξ1 + (-(b / a) + r) • n) =
        1 / 2 * (e + 2 * (-(b / a) + r) * b + (-(b / a) + r) ^ 2 * a) := by
      simp only [metricHam, map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hsym2]
      rw [← he_def, ← hb_def, ← ha_def]; ring
    rw [hexp]
    have : (-(b / a) + r) ^ 2 * a = b ^ 2 / a - 2 * b * r + r ^ 2 * a := by
      field_simp; ring
    rw [this, hr2, hQe] at *
    field_simp; ring
  · simp only [map_add, map_smul, inner_add_right, real_inner_smul_right]
    rw [← hb_def, ← ha_def]
    have : b + (-(b / a) + r) * a = r * a := by field_simp; ring
    rw [this]; exact mul_pos hr ha

include hG2 in
/-- **The matched covector is unique.** Two inward unit covectors of `G2` of the form `ξ + c • n`
have the same `c`. -/
theorem matched_covector_unique {p n ξ : Ed d} {c c' : ℝ}
    (h1 : metricHam G2 (p, ξ + c • n) = 1 / 2) (hi : 0 < ⟪n, G2 p (ξ + c • n)⟫)
    (h1' : metricHam G2 (p, ξ + c' • n) = 1 / 2) (hi' : 0 < ⟪n, G2 p (ξ + c' • n)⟫) :
    c = c' := by
  have hsym : ⟪ξ, G2 p n⟫ = ⟪n, G2 p ξ⟫ := by rw [← hG2.symm, real_inner_comm]
  simp only [metricHam, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hsym] at h1 h1' hi hi'
  have key : (c - c') *
      ((⟪n, G2 p ξ⟫ + c * ⟪n, G2 p n⟫) + (⟪n, G2 p ξ⟫ + c' * ⟪n, G2 p n⟫)) = 0 := by
    nlinarith
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · linarith

end Matched

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
