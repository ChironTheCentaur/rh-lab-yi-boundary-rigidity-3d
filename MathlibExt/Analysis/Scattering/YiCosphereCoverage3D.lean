/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiSigmaGlobal3D

/-!
# Yi's Lemma 2.1: the boundary covers the unit cosphere (BR3, rung T2h)

Yi, arXiv 2612.02842, Lemma 2.1 (the part used in (10)): for an interior point `x` of `M`, the
gradients at `x` of the distance functions `d(·, p)` fill the unit cosphere `S*_x` as `p` ranges
over the boundary `Σ = ∂M`.

* `metricArrCovector U p x`: the unit covector with which the geodesic of `U` from `p` arrives at
  `x` (`η(x, p)` in Yi).
* `hasFDerivAt_metricPolarCalib_arr`: `D_x r_p = ⟨η(x, p), ·⟩` (first variation).
* `metricNorm_metricArrCovector`: `|η(x, p)|_{g*} = 1`.
* `exists_bound_metricPolarCalib`: `r_x` is bounded on a compact `M ⊆ U` (continuity off the
  pole, and `r_x → 0` at the pole).
* `exists_frontier_arrCovector`: for a unit covector `α` at `x ∈ interior M`, the backward geodesic
  from `(x, −α)` leaves `M` (it cannot stay: `r_x` along it equals the time, and `r_x` is bounded on
  `M`); at its first exit `p ∈ frontier M` the arrival covector is `η(x, p) = α`.
* `yi_lemma21_cosphere`: `η(x, ·) '' frontier M = S*_x`, the input `hcov` of `yi_eq10_isometry`.

The proof needs only that `U` is simple and `M ⊆ U` is compact; strict convexity of `Σ` is not used
for coverage (Yi uses it for transversality, which (10) does not need).

This is part of a machine check of Yi's Theorem 1 under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

section Coverage

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **The arrival covector** `η(x, p)`: the unit covector at `x` of the geodesic of `U` from `p`
to `x`. -/
noncomputable def metricArrCovector (U : Set (Ed d)) (p x : Ed d) : Ed d :=
  metricEndCovector hG hR p (invFunOn (metricExp hG hR p) (metricPolarDomain hG hR p U) x)

lemma metricArrCovector_spec {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {p x : Ed d}
    (hp : p ∈ U) (hx : x ∈ U) (hne : x ≠ p) :
    invFunOn (metricExp hG hR p) (metricPolarDomain hG hR p U) x ∈ metricPolarDomain hG hR p U ∧
      metricExp hG hR p (invFunOn (metricExp hG hR p) (metricPolarDomain hG hR p U) x) = x := by
  have hs : ∃ ζ ∈ metricPolarDomain hG hR p U, metricExp hG hR p ζ = x :=
    (hU.bijOn p hp).surjOn ⟨hx, hne⟩
  exact ⟨invFunOn_mem hs, invFunOn_eq hs⟩

/-- **First variation at the endpoint:** `D_x r_p = ⟨η(x, p), ·⟩`. -/
theorem hasFDerivAt_metricPolarCalib_arr {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {p x : Ed d} (hp : p ∈ U) (hx : x ∈ U) (hne : x ≠ p) :
    HasFDerivAt (metricPolarCalib hG hR U p) (innerSL ℝ (metricArrCovector hG hR U p x)) x := by
  obtain ⟨hmem, heq⟩ := metricArrCovector_spec hG hR hU hp hx hne
  have h := hasFDerivAt_metricPolarCalib hG hR hU hp hmem
  rw [heq] at h
  exact h

/-- The arrival covector is a unit covector. -/
theorem metricNorm_metricArrCovector {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {p x : Ed d} (hp : p ∈ U) (hx : x ∈ U) (hne : x ≠ p) :
    metricNorm G x (metricArrCovector hG hR U p x) = 1 := by
  obtain ⟨hmem, heq⟩ := metricArrCovector_spec hG hR hU hp hx hne
  have h := metricHam_endCovector hG hR (p := p) hmem.1
  rw [heq] at h
  exact metricNorm_eq_one h

include hG in
lemma metricHam_of_metricNorm_eq_one {x α : Ed d} (hα : metricNorm G x α = 1) :
    metricHam G (x, α) = 1 / 2 := by
  have h2 := metricNorm_sq hG x α
  rw [hα] at h2
  simp only [metricHam]
  rw [← h2]; norm_num

/-- `r_x` is continuous at every point of `U \ {x}`. -/
lemma continuousAt_metricPolarCalib {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {x z : Ed d} (hx : x ∈ U) (hz : z ∈ U) (hne : z ≠ x) :
    ContinuousAt (metricPolarCalib hG hR U x) z :=
  (hasFDerivAt_metricPolarCalib_arr hG hR hU hx hz hne).continuousAt

/-- **`r_x` is bounded on a compact `M ⊆ U`.** -/
theorem exists_bound_metricPolarCalib {U M : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    (hMc : IsCompact M) (hMU : M ⊆ U) {x : Ed d} (hx : x ∈ U) :
    ∃ B, ∀ z ∈ M, z ≠ x → metricPolarCalib hG hR U x z ≤ B := by
  set g := update (metricPolarCalib hG hR U x) x 0
  have hcont : ContinuousOn g M := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hzx : z = x
    · subst hzx
      exact continuousAt_update_same.2 (tendsto_metricPolarCalib_pole hG hR hU hx)
    · exact (continuousAt_update_of_ne hzx).2
        (continuousAt_metricPolarCalib hG hR hU hx (hMU hz) hzx)
  obtain ⟨B, hB⟩ := hMc.bddAbove_image hcont
  refine ⟨B, fun z hz hzx => ?_⟩
  have := hB ⟨z, hz, rfl⟩
  simpa [g, update_of_ne hzx] using this

/-- **No geodesic from `x` stays in a compact `M ⊆ U` for all time.** -/
theorem exists_flow_not_mem {U M : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    (hMc : IsCompact M) (hMU : M ⊆ U) {x θ : Ed d} (hx : x ∈ M)
    (hθ : metricHam G (x, θ) = 1 / 2) :
    ∃ t, 0 < t ∧ (metricFlow hG hR t (x, θ)).1 ∉ M := by
  obtain ⟨B, hB⟩ := exists_bound_metricPolarCalib hG hR hU hMc hMU (hMU hx)
  by_contra hall
  push Not at hall
  set T := max B 0 + 1 with hT
  have hTpos : 0 < T := by positivity
  have hθ0 : θ ≠ 0 := ne_zero_of_metricHam hθ
  have hN : metricNorm G x θ = 1 := metricNorm_eq_one hθ
  have hD : metricDir G x θ = θ := metricDir_eq_self hθ
  have hexp : ∀ s, 0 < s → metricExp hG hR x (s • θ) = (metricFlow hG hR s (x, θ)).1 := by
    intro s hs
    rw [metricExp_smul hG hR x θ hs, hN, hD, mul_one]
  have hdom : T • θ ∈ metricPolarDomain hG hR x U := by
    refine ⟨smul_ne_zero hTpos.ne' hθ0, fun s hs => ?_⟩
    rw [smul_smul, hexp _ (mul_pos hs.1 hTpos)]
    exact hMU (hall _ (mul_pos hs.1 hTpos))
  have hr := metricPolarCalib_metricExp hG hR hU (hMU hx) hdom
  rw [metricNorm_smul x θ hTpos.le, hN, mul_one] at hr
  have hne : metricExp hG hR x (T • θ) ≠ x := ((hU.bijOn x (hMU hx)).mapsTo hdom).2
  have hmem : metricExp hG hR x (T • θ) ∈ M := by
    rw [hexp T hTpos]; exact hall T hTpos
  have := hB _ hmem hne
  rw [hr] at this
  have := le_max_left B 0
  linarith

/-- **Lemma 2.1, coverage at one covector.** For `x ∈ interior M` and a unit covector `α` at `x`,
some `p ∈ frontier M` has arrival covector `η(x, p) = α`. -/
theorem exists_frontier_arrCovector {U M : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    (hMc : IsCompact M) (hMU : M ⊆ U) {x α : Ed d} (hx : x ∈ interior M)
    (hα : metricNorm G x α = 1) :
    ∃ p ∈ frontier M, p ≠ x ∧ metricArrCovector hG hR U p x = α := by
  have hxM : x ∈ M := interior_subset hx
  have hxU : x ∈ U := hMU hxM
  set θ := -α with hθdef
  have hθ : metricHam G (x, θ) = 1 / 2 := by
    have h := metricHam_of_metricNorm_eq_one hG hα
    simpa [metricHam, hθdef, map_neg, inner_neg_left, inner_neg_right] using h
  set γ : ℝ → Ed d := fun t => (metricFlow hG hR t (x, θ)).1 with hγdef
  have hγc : Continuous γ :=
    (contDiff_metricFlow_fst hG hR 0).continuous.comp (continuous_const.prodMk continuous_id)
  set S := {t : ℝ | 0 < t ∧ γ t ∉ M} with hSdef
  obtain ⟨t₁, ht₁, ht₁M⟩ := exists_flow_not_mem hG hR hU hMc hMU hxM hθ
  have hSne : S.Nonempty := ⟨t₁, ht₁, ht₁M⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.le⟩
  set τ := sInf S with hτdef
  -- a neighbourhood of `0` stays in `M`
  have hγ0 : γ 0 = x := by simp [hγdef, metricFlow_zero]
  obtain ⟨ε, hε, hεM⟩ : ∃ ε > 0, ∀ t, |t| < ε → γ t ∈ M := by
    have hpre : γ ⁻¹' interior M ∈ 𝓝 (0 : ℝ) :=
      hγc.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact isOpen_interior.mem_nhds hx)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
    exact ⟨ε, hε, fun t ht => interior_subset (hball (by simpa [Real.dist_eq] using ht))⟩
  have hτε : ε ≤ τ := le_csInf hSne fun t ht => by
    by_contra h
    push Not at h
    exact ht.2 (hεM t (by rw [abs_of_pos ht.1]; exact h))
  have hτpos : 0 < τ := lt_of_lt_of_le hε hτε
  have hbefore : ∀ t, 0 < t → t < τ → γ t ∈ M := fun t ht htτ => by
    by_contra h
    exact (not_le.2 htτ) (csInf_le hSbdd ⟨ht, h⟩)
  -- `γ τ ∈ M`: limit from the left
  have hτM : γ τ ∈ M := by
    have hcl : τ ∈ closure (Ioo 0 τ) := by rw [closure_Ioo hτpos.ne]; exact ⟨hτpos.le, le_rfl⟩
    have h1 : γ τ ∈ closure (γ '' Ioo 0 τ) := mem_closure_image hγc.continuousAt hcl
    have h2 : γ '' Ioo 0 τ ⊆ M := by rintro _ ⟨t, ht, rfl⟩; exact hbefore t ht.1 ht.2
    exact hMc.isClosed.closure_subset (closure_mono h2 h1)
  -- `γ τ ∉ interior M`: limit of exit times
  have hτnot : γ τ ∉ interior M := by
    have h1 : τ ∈ closure S := csInf_mem_closure hSne hSbdd
    have h2 : γ τ ∈ closure (γ '' S) := mem_closure_image hγc.continuousAt h1
    have h3 : γ '' S ⊆ Mᶜ := by rintro _ ⟨t, ht, rfl⟩; exact ht.2
    have h4 : γ τ ∈ closure Mᶜ := closure_mono h3 h2
    rwa [closure_compl, mem_compl_iff] at h4
  have hfr : γ τ ∈ frontier M := ⟨subset_closure hτM, hτnot⟩
  -- the geodesic segment `x → γ τ` in polar coordinates
  have hθ0 : θ ≠ 0 := ne_zero_of_metricHam hθ
  have hN : metricNorm G x θ = 1 := metricNorm_eq_one hθ
  have hD : metricDir G x θ = θ := metricDir_eq_self hθ
  have hexp : ∀ s, 0 < s → metricExp hG hR x (s • θ) = γ s := by
    intro s hs
    rw [metricExp_smul hG hR x θ hs, hN, hD, mul_one]
  have hdom : τ • θ ∈ metricPolarDomain hG hR x U := by
    refine ⟨smul_ne_zero hτpos.ne' hθ0, fun s hs => ?_⟩
    rw [smul_smul, hexp _ (mul_pos hs.1 hτpos)]
    rcases hs.2.lt_or_eq with h | h
    · exact hMU (hbefore _ (mul_pos hs.1 hτpos) (by nlinarith [hs.1]))
    · rw [h, one_mul]; exact hMU hτM
  obtain ⟨ζ', hζ', hE, -, hC⟩ := exists_reverse_polarDomain hG hR hxU hdom
  rw [hexp τ hτpos] at hζ' hE hC
  have hpU : γ τ ∈ U := hMU hτM
  have hpx : γ τ ≠ x := fun h => hτnot (h ▸ hx)
  refine ⟨γ τ, hfr, hpx, ?_⟩
  rw [metricArrCovector, ← hE, (hU.bijOn _ hpU).injOn.leftInvOn_invFunOn hζ', hC,
    metricDir_smul hG x θ hτpos, hD, hθdef, neg_neg]

/-- **Yi's Lemma 2.1 (cosphere coverage).** For `x ∈ interior M`, `M ⊆ U` compact and `U` simple,
the arrival covectors `η(x, p)`, `p ∈ ∂M`, are exactly the unit cosphere at `x`. -/
theorem yi_lemma21_cosphere {U M : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    (hMc : IsCompact M) (hMU : M ⊆ U) {x : Ed d} (hx : x ∈ interior M) :
    (fun p => metricArrCovector hG hR U p x) '' frontier M = {α | metricNorm G x α = 1} := by
  ext α
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpM : p ∈ M := hMc.isClosed.frontier_subset hp
    have hxp : x ≠ p := fun h => hp.2 (h ▸ hx)
    exact metricNorm_metricArrCovector hG hR hU (hMU hpM) (hMU (interior_subset hx)) hxp
  · intro hα
    obtain ⟨p, hp, -, hpα⟩ := exists_frontier_arrCovector hG hR hU hMc hMU hx hα
    exact ⟨p, hp, hpα⟩

include hG in
/-- The unit cosphere is nonempty (input `hne` of `yi_eq10_isometry`), for `d ≠ 0`. -/
theorem cosphere_nonempty [NeZero d] (x : Ed d) : {α : Ed d | metricNorm G x α = 1}.Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : Ed d)
  refine ⟨metricDir G x v, ?_⟩
  exact metricNorm_eq_one (metricHam_metricDir hG hv)

end Coverage

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
