/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiTangentCritical3D
public import MathlibExt.Analysis.Scattering.YiMatchedCovector3D

/-!
# Yi's map `F` from one boundary point (BR3, wiring rung W3b, step 1)

PARTIAL. Yi, arXiv 2612.02842, §3.2-§3.4, defines the candidate isometry `F : M₁° → M₂°` by
fixing a boundary point `p₀` and sending an interior `x` to the focus point, from `p₀`, of the
`G2`-geodesic launched with the covector matched to `θ₁_{p₀}(x)`. This file fixes that definition
so that the later steps (existence of the focus for every `x`, matching over all of `Σ`, the
collar) all speak about the same `F`.

Data: a `C³` chart `φ₀ : Ed 2 → Ed d` with `φ₀ 0 = p₀` (so `p₀ = φ₀ 0` by definition here) and a
conormal `n` at `p₀` (the induced boundary metrics agree on `n⊥`).

* `yiLaunch`: `Θ x = matched(θ₁_{p₀}(x))` (`matchedCovector`, `YiMatchedCovector3D`).
* `IsYiFocusTime`: `s > 0`, `s • Θ x` in the `G2`-polar domain at `p₀`, and Yi's boundary Hessian
  `yiQ s` (in the chart `φ₀`) vanishes on every `v ≠ 0`.
* `yiFocusTime`: a focus time when one exists (`Classical.choose`), else `0`.
* `yiF`: `F x = y_x(s* x) = (metricFlow s* (p₀, Θ x)).1`.
* `yiFocusTime_spec`, `yiF_eq_of_focus`: when a focus time exists the chosen one is a focus time,
  and `F x` is the endpoint of the ray at it.

This is part of a machine check of Yi's Theorem 1 under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

section FocusPoint

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)
  {R : ℝ} (hR : 0 < R)

variable (G2) in
/-- **Yi's launch family from `p₀ = φ₀ 0`**: `Θ x = matched(θ₁_{p₀}(x))`, the `G2`-unit inward
covector at `p₀` with the tangential part of the `G1`-initial covector toward `x`. -/
noncomputable def yiLaunch (U : Set (Ed d)) (φ0 : Ed 2 → Ed d) (n x : Ed d) : Ed d :=
  matchedCovector G2 (φ0 0) n (metricInitCovector hG1 hR U (φ0 0) x)

/-- **`s` is a focus time of `x` from `p₀ = φ₀ 0`**: `s > 0`, the ray `s • Θ x` lies in the
`G2`-polar domain at `p₀`, and Yi's boundary Hessian of `R(x, y_x(s), ·)` in the chart `φ₀`
vanishes. -/
def IsYiFocusTime (U : Set (Ed d)) (φ0 : Ed 2 → Ed d) (n x : Ed d) (s : ℝ) : Prop :=
  0 < s ∧ s • yiLaunch G2 hG1 hR U φ0 n x ∈ metricPolarDomain hG2 hR (φ0 0) U ∧
    ∀ v, v ≠ 0 → yiQ hG1 hG2 hR U φ0 (φ0 0) (yiLaunch G2 hG1 hR U φ0 n x) x s v = 0

open Classical in
/-- **Yi's focus time** `s* x`: a focus time of `x` from `p₀` if one exists, else `0`. -/
noncomputable def yiFocusTime (U : Set (Ed d)) (φ0 : Ed 2 → Ed d) (n x : Ed d) : ℝ :=
  if h : ∃ s, IsYiFocusTime hG1 hG2 hR U φ0 n x s then Classical.choose h else 0

/-- **Yi's map `F`** from `p₀ = φ₀ 0`: `F x = y_x(s* x)`, the point at the focus time on the
`G2`-geodesic from `(p₀, Θ x)`. -/
noncomputable def yiF (U : Set (Ed d)) (φ0 : Ed 2 → Ed d) (n x : Ed d) : Ed d :=
  (metricFlow hG2 hR (yiFocusTime hG1 hG2 hR U φ0 n x) (φ0 0, yiLaunch G2 hG1 hR U φ0 n x)).1

lemma yiFocusTime_spec {U : Set (Ed d)} {φ0 : Ed 2 → Ed d} {n x : Ed d}
    (h : ∃ s, IsYiFocusTime hG1 hG2 hR U φ0 n x s) :
    IsYiFocusTime hG1 hG2 hR U φ0 n x (yiFocusTime hG1 hG2 hR U φ0 n x) := by
  classical
  simp only [yiFocusTime, h, ↓reduceDIte]
  exact Classical.choose_spec h

lemma yiFocusTime_eq_zero {U : Set (Ed d)} {φ0 : Ed 2 → Ed d} {n x : Ed d}
    (h : ¬ ∃ s, IsYiFocusTime hG1 hG2 hR U φ0 n x s) :
    yiFocusTime hG1 hG2 hR U φ0 n x = 0 := by
  classical
  simp only [yiFocusTime, h, ↓reduceDIte]

/-- If `s* x` is the only focus time of `x`, `yiFocusTime` picks it. -/
lemma yiFocusTime_eq_of_unique {U : Set (Ed d)} {φ0 : Ed 2 → Ed d} {n x : Ed d} {s : ℝ}
    (hs : IsYiFocusTime hG1 hG2 hR U φ0 n x s)
    (huniq : ∀ s', IsYiFocusTime hG1 hG2 hR U φ0 n x s' → s' = s) :
    yiFocusTime hG1 hG2 hR U φ0 n x = s :=
  huniq _ (yiFocusTime_spec hG1 hG2 hR ⟨s, hs⟩)

lemma yiF_eq {U : Set (Ed d)} {φ0 : Ed 2 → Ed d} {n x : Ed d} :
    yiF hG1 hG2 hR U φ0 n x = (metricFlow hG2 hR (yiFocusTime hG1 hG2 hR U φ0 n x)
      (φ0 0, yiLaunch G2 hG1 hR U φ0 n x)).1 := rfl

/-- **`F x` is the ray's endpoint at the unique focus time.** -/
lemma yiF_eq_of_focus {U : Set (Ed d)} {φ0 : Ed 2 → Ed d} {n x : Ed d} {s : ℝ}
    (hs : IsYiFocusTime hG1 hG2 hR U φ0 n x s)
    (huniq : ∀ s', IsYiFocusTime hG1 hG2 hR U φ0 n x s' → s' = s) :
    yiF hG1 hG2 hR U φ0 n x = (metricFlow hG2 hR s (φ0 0, yiLaunch G2 hG1 hR U φ0 n x)).1 := by
  rw [yiF_eq, yiFocusTime_eq_of_unique hG1 hG2 hR hs huniq]

/-- At a focus time, `F x = exp₂_{p₀}(s* Θ x)`, the form used by `YiOnMatchedRays`. -/
lemma yiF_eq_metricExp {U : Set (Ed d)} {φ0 : Ed 2 → Ed d} {n x : Ed d}
    (hθ : metricHam G2 (φ0 0, yiLaunch G2 hG1 hR U φ0 n x) = 1 / 2)
    (h : ∃ s, IsYiFocusTime hG1 hG2 hR U φ0 n x s) :
    yiF hG1 hG2 hR U φ0 n x = metricExp hG2 hR (φ0 0)
      (yiFocusTime hG1 hG2 hR U φ0 n x • yiLaunch G2 hG1 hR U φ0 n x) := by
  have hs := (yiFocusTime_spec hG1 hG2 hR h).1
  rw [yiF_eq, metricExp_smul hG2 hR _ _ hs, metricNorm_eq_one hθ, metricDir_eq_self hθ, mul_one]

end FocusPoint

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
