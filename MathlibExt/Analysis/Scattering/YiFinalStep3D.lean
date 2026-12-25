/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusMap3D
public import MathlibExt.Analysis.Calculus.CosphereTranslate

/-!
# The last step of Yi's proof of Theorem 1: equations (9) and (10) (BR3, rung T2g)

PARTIAL. Yi, arXiv 2612.02842, §3.4, proof of (ii) ⇒ (i), from the focus map `F` to an isometry.

* `yi_eq9_on_chart`: if `p ↦ R(x, F x, p)` has zero derivative along a preconnected open chart
  domain of the boundary, it is constant there: `d₂(F x, p) = d₁(x, p) + c(x)` (Yi's (9), chart
  form; all of `Σ` needs the chart cover, rung W2).
* `yi_eq10_isometry`: differentiating (9) in `x` (first variation: the gradient of `d_i(·, p)` is
  the endpoint covector `ηᵢ(·, p)`), and using that as `p` ranges over the boundary the covectors
  `ηᵢ` fill the unit cospheres (Yi's Lemma 2.1, a named input here), gives Yi's (10)
  `(dF)* S*₂ = S*₁ + dc`; then `dc = 0` and `|(dF)* α|_{g₁*} = |α|_{g₂*}`: `dF` is a linear
  isometry (central symmetry argument, `CosphereTranslate`).
* `yi_c_const`, `yi_c_eq_zero`: `c` is constant on the connected interior, and the collar
  estimate of Prop 3.3 (`t/2 < s* < 2t`, `c(x_p(t)) = s* − t`) forces `c = 0`.

Not done here: the extension of `F` to the boundary, the distance identity via Lemma 2.2 (max
formula), injectivity and surjectivity of `F`.

This is a machine check of a step of Yi's proof under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Calculus.CosphereTranslate

variable {d : ℕ}

section Gauge

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)

include hG in
/-- The dual metric norm `α ↦ |α|_{g*}` at `z` is a gauge. -/
lemma isGauge_metricNorm (z : Ed d) : IsGauge (metricNorm G z) where
  smul t v ht := metricNorm_smul z v ht
  neg v := by simp [metricNorm, map_neg, inner_neg_left, inner_neg_right]
  pos v hv := metricNorm_pos hG hv

include hG in
/-- The unit cosphere at `z` is bounded. -/
lemma exists_bound_metricNorm_eq_one (z : Ed d) :
    ∃ K, ∀ α, metricNorm G z α = 1 → ‖α‖ ≤ K := by
  obtain ⟨C, hC⟩ := isCoerciveOn_metricHam hG ‖z‖
  refine ⟨C, fun α hα => hC (z, α) (by simp) ?_⟩
  have h2 := metricNorm_sq hG z α
  rw [hα] at h2
  simp only [metricHam]
  rw [← h2]; norm_num

end Gauge

section Final

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)

/-- **Yi's (9), chart form.** If the boundary derivative of `R(x, y, φ ·)` vanishes on a
preconnected open chart domain `V`, then `R(x, y, φ ·)` is constant on `V`: there is `c` with
`d₂(y, φ w) = d₁(x, φ w) + c` for all `w ∈ V`. -/
theorem yi_eq9_on_chart {m : ℕ} {R : ℝ} (hR : 0 < R) {U : Set (Ed d)} {φ : Ed m → Ed d}
    {x y : Ed d} {V : Set (Ed m)} (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hdiff : DifferentiableOn ℝ (fun w => yiR hG1 hG2 hR U x y (φ w)) V)
    (hcrit : ∀ w ∈ V, fderiv ℝ (fun w' => yiR hG1 hG2 hR U x y (φ w')) w = 0) :
    ∃ c : ℝ, ∀ w ∈ V,
      metricPolarCalib hG2 hR U (φ w) y = metricPolarCalib hG1 hR U (φ w) x + c := by
  obtain ⟨c, hc⟩ := hVo.exists_is_const_of_fderiv_eq_zero hVc hdiff hcrit
  refine ⟨c, fun w hw => ?_⟩
  have := hc w hw
  simp only [yiR] at this
  linarith

include hG1 hG2 in
/-- **Yi's (10) and its consequences: `dc = 0` and `dF` is a linear isometry.** Fix an interior
point `x`. Suppose `F` and `c` are differentiable at `x` with derivatives `F'`, `c'`; for each
launch point `p ∈ P` the distances satisfy Yi's (9) near `x`,
`d₂(F x', p) = d₁(x', p) + c x'`, and the distance functions have gradients `η₁ p` at `x` and
`η₂ p` at `F x` (first variation: the endpoint covectors); and as `p` ranges over `P` these fill
the unit cospheres at `x` and `F x` (Yi's Lemma 2.1). Then `c' = 0` and
`|(F')* α|_{g₁*} = |α|_{g₂*}` for every covector `α` at `F x`. -/
theorem yi_eq10_isometry {r1 r2 : Ed d → Ed d → ℝ} {P : Set (Ed d)} {F : Ed d → Ed d}
    {c : Ed d → ℝ} {x : Ed d} {F' : Ed d →L[ℝ] Ed d} {c' : Ed d →L[ℝ] ℝ}
    (hF : HasFDerivAt F F' x) (hc : HasFDerivAt c c' x)
    (h9 : ∀ p ∈ P, ∀ᶠ x' in 𝓝 x, r2 p (F x') = r1 p x' + c x')
    {η1 η2 : Ed d → Ed d}
    (hη1 : ∀ p ∈ P, HasFDerivAt (r1 p) (innerSL ℝ (η1 p)) x)
    (hη2 : ∀ p ∈ P, HasFDerivAt (r2 p) (innerSL ℝ (η2 p)) (F x))
    (hcov1 : η1 '' P = {α | metricNorm G1 x α = 1})
    (hcov2 : η2 '' P = {α | metricNorm G2 (F x) α = 1})
    (hne : {α : Ed d | metricNorm G1 x α = 1}.Nonempty) :
    c' = 0 ∧ ∀ α, metricNorm G1 x (ContinuousLinearMap.adjoint F' α) = metricNorm G2 (F x) α := by
  set A := ContinuousLinearMap.adjoint F'
  set g := (InnerProductSpace.toDual ℝ (Ed d)).symm c' with hgdef
  have hg : ∀ u, ⟪g, u⟫ = c' u := fun u => by
    rw [hgdef, InnerProductSpace.toDual_symm_apply]
  -- differentiate (9): `A (η₂ p) = η₁ p + g`
  have hkey : ∀ p ∈ P, A (η2 p) = η1 p + g := by
    intro p hp
    have hL : HasFDerivAt (fun x' => r2 p (F x')) ((innerSL ℝ (η2 p)).comp F') x :=
      (hη2 p hp).comp x hF
    have hR' : HasFDerivAt (fun x' => r1 p x' + c x') (innerSL ℝ (η1 p) + c') x :=
      (hη1 p hp).add hc
    have heq := hL.unique (hR'.congr_of_eventuallyEq (h9 p hp))
    refine ext_inner_right ℝ fun u => ?_
    have := congrArg (fun T : Ed d →L[ℝ] ℝ => T u) heq
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      add_apply] at this
    rw [ContinuousLinearMap.adjoint_inner_left, this, inner_add_left, hg]
  have hA : A '' {α | metricNorm G2 (F x) α = 1} =
      (fun β => β + g) '' {β | metricNorm G1 x β = 1} := by
    rw [← hcov1, ← hcov2, image_image, image_image]
    exact image_congr fun p hp => hkey p hp
  obtain ⟨K, hK⟩ := exists_bound_metricNorm_eq_one hG1 x
  obtain ⟨hg0, hiso⟩ := cosphere_eq_isometry (isGauge_metricNorm hG1 x)
    (isGauge_metricNorm hG2 (F x)) A hA hne hK
  refine ⟨?_, hiso⟩
  ext u
  rw [← hg, hg0, inner_zero_left]; rfl

/-- **`c` is constant on the connected interior** once `dc = 0` there. -/
theorem yi_c_const {Ω : Set (Ed d)} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω) {c : Ed d → ℝ}
    (hcd : DifferentiableOn ℝ c Ω) (hc0 : ∀ x ∈ Ω, fderiv ℝ c x = 0) :
    ∃ a, ∀ x ∈ Ω, c x = a :=
  hΩo.exists_is_const_of_fderiv_eq_zero hΩc hcd hc0

/-- **`c = 0` from the collar (Yi, end of §3.4).** If `c` is constant `a` on `Ω`, and for every
small `t > 0` some `x_p(t) ∈ Ω` has `c(x_p(t)) = s* − t` with `t/2 < s* < 2t` (Prop 3.3 with (9)
at the footpoint `p`), then `a = 0`. -/
theorem yi_c_eq_zero {Ω : Set (Ed d)} {c : Ed d → ℝ} {a : ℝ} (hca : ∀ x ∈ Ω, c x = a) {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hcollar : ∀ t ∈ Ioo 0 t₀, ∃ x ∈ Ω, ∃ s, t / 2 < s ∧ s < 2 * t ∧ c x = s - t) : a = 0 := by
  have hbd : ∀ t ∈ Ioo 0 t₀, |a| ≤ t := by
    intro t ht
    obtain ⟨x, hx, s, hs1, hs2, hcx⟩ := hcollar t ht
    rw [← hca x hx, hcx, abs_le]
    constructor <;> linarith [ht.1]
  by_contra ha
  have hpos : 0 < |a| := abs_pos.2 ha
  have := hbd (min (|a| / 2) (t₀ / 2)) ⟨by positivity, by
    have := min_le_right (|a| / 2) (t₀ / 2); linarith⟩
  have := min_le_left (|a| / 2) (t₀ / 2)
  linarith

end Final

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
