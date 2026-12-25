/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Rank-one exclusion on a surface (Yi's Proposition 3.2, step d, abstract form)

In Yi's proof of Proposition 3.2 (arXiv 2612.02842, eq. (7)) the focus map `Y` of a launch point
`p ∈ Σ` has differential `dY_p = v(p) ⊗ dφ_p`, where `φ = s* − d₁(x, ·)` is one fixed scalar
function and `v(p)` is the arrival velocity at the focus. The focus point and the arrival velocity
together determine the launch point (backward uniqueness of geodesics). Yi concludes `dY = 0`
with the constant rank theorem. Here the same conclusion is proved for a two-dimensional `Σ`
(the case `n = 3`) with the inverse function theorem only:

* `fderiv_eq_zero_of_rankOne`: if `dY = v ⊗ dφ` on an open set `V` of a 2-dimensional real inner
  product space, `φ` is `C¹`, and `p ↦ (Y p, v p)` is injective on `V`, then `dφ = 0` on `V`.
* `hasFDerivAt_zero_of_rankOne`: hence `dY = 0` on `V`.

Proof: if `dφ_{p₁} ≠ 0`, straighten `w ↦ (φ w, ⟪k, w⟫)` (`k` spanning `ker dφ_{p₁}`) by the inverse
function theorem. In the new coordinates `(σ, τ)` the map `G = Y ∘ Ψ` has `∂_τ G = 0` and
`∂_σ G = v ∘ Ψ`; so along `σ = σ₀` both `Y` and `v` are constant, contradicting injectivity.
No continuity of `v` is needed.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Calculus.RankOneLevelCurve

open Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A nonzero functional on a 2-dimensional space has a nonzero kernel vector spanning its
kernel. -/
lemma exists_ker_spanning (hE : Module.finrank ℝ E = 2) {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∃ k : E, k ≠ 0 ∧ ℓ k = 0 ∧ ∀ w, ℓ w = 0 → ∃ c : ℝ, c • k = w := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hrange : Module.finrank ℝ (LinearMap.range (ℓ : E →ₗ[ℝ] ℝ)) = 1 := by
    have hle : Module.finrank ℝ (LinearMap.range (ℓ : E →ₗ[ℝ] ℝ)) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range (ℓ : E →ₗ[ℝ] ℝ))
    have hne : LinearMap.range (ℓ : E →ₗ[ℝ] ℝ) ≠ ⊥ := by
      intro h
      apply hℓ
      ext w
      have : (ℓ : E →ₗ[ℝ] ℝ) w ∈ LinearMap.range (ℓ : E →ₗ[ℝ] ℝ) := LinearMap.mem_range_self _ w
      rw [h, Submodule.mem_bot] at this
      simpa using this
    have hpos : Module.finrank ℝ (LinearMap.range (ℓ : E →ₗ[ℝ] ℝ)) ≠ 0 :=
      fun h => hne (Submodule.finrank_eq_zero.1 h)
    omega
  have hker : Module.finrank ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker (ℓ : E →ₗ[ℝ] ℝ)
    omega
  obtain ⟨k, hk0, hk⟩ := finrank_eq_one_iff'.1 hker
  refine ⟨k, fun h => hk0 (Subtype.ext h), k.2, fun w hw => ?_⟩
  obtain ⟨c, hc⟩ := hk ⟨w, hw⟩
  exact ⟨c, by simpa using congrArg Subtype.val hc⟩

/-- **Rank-one exclusion (abstract form of Yi's Prop 3.2, step d).** On an open set `V` of a
2-dimensional space, if `dY = v ⊗ dφ`, `φ` is `C¹` and `p ↦ (Y p, v p)` is injective, then
`dφ = 0` throughout `V`. -/
theorem fderiv_eq_zero_of_rankOne (hE : Module.finrank ℝ E = 2) {V : Set E} (hV : IsOpen V)
    {φ : E → ℝ} {Y v : E → F} (hφ : ∀ p ∈ V, ContDiffAt ℝ 1 φ p)
    (hY : ∀ p ∈ V, HasFDerivAt Y ((fderiv ℝ φ p).smulRight (v p)) p)
    (hinj : ∀ p ∈ V, ∀ p' ∈ V, Y p = Y p' → v p = v p' → p = p') :
    ∀ p ∈ V, fderiv ℝ φ p = 0 := by
  intro p1 hp1
  by_contra hℓ
  set ℓ := fderiv ℝ φ p1 with hℓ_def
  obtain ⟨k, hk0, hℓk, hspan⟩ := exists_ker_spanning hE hℓ
  -- the straightening map and its derivative
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set Φ : E → ℝ × ℝ := fun w => (φ w, innerSL ℝ k w) with hΦ_def
  set A : E →L[ℝ] ℝ × ℝ := ℓ.prod (innerSL ℝ k) with hA_def
  have hAinj : Function.Injective (A : E →ₗ[ℝ] ℝ × ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : ℓ w = 0 := congrArg Prod.fst hw
    have h2 : ⟪k, w⟫ = 0 := by
      have := congrArg Prod.snd hw
      simpa [A] using this
    obtain ⟨c, rfl⟩ := hspan w h1
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
    have hk2 : ‖k‖ ^ 2 ≠ 0 := by positivity
    have : c = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h hk2
    simp [this]
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ) := by
    rw [hE, Module.finrank_prod, Module.finrank_self]
  have hAsurj : Function.Surjective (A : E →ₗ[ℝ] ℝ × ℝ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hAinj
  set Aeq : E ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective (A : E →ₗ[ℝ] ℝ × ℝ) ⟨hAinj, hAsurj⟩).toContinuousLinearEquiv
    with hAeq_def
  have hAeq : (Aeq : E →L[ℝ] ℝ × ℝ) = A := by
    ext w <;> rfl
  have hφ1 : ContDiffAt ℝ 1 φ p1 := hφ p1 hp1
  have hΦc : ContDiffAt ℝ 1 Φ p1 := hφ1.prodMk (innerSL ℝ k).contDiff.contDiffAt
  have hΦd : HasFDerivAt Φ (Aeq : E →L[ℝ] ℝ × ℝ) p1 := by
    rw [hAeq]
    exact (hφ1.differentiableAt one_ne_zero).hasFDerivAt.prodMk
      ((innerSL ℝ k).hasFDerivAt)
  set Ψ := hΦc.localInverse hΦd one_ne_zero with hΨ_def
  set q0 := Φ p1 with hq0_def
  have hΨq0 : Ψ q0 = p1 := hΦc.localInverse_apply_image hΦd one_ne_zero
  have hΨc : ContDiffAt ℝ 1 Ψ q0 := hΦc.to_localInverse hΦd one_ne_zero
  have hstrict := hΦc.hasStrictFDerivAt hΦd one_ne_zero
  have hright : ∀ᶠ q in 𝓝 q0, Φ (Ψ q) = q := hstrict.eventually_right_inverse
  have hΨdiff : ∀ᶠ q in 𝓝 q0, DifferentiableAt ℝ Ψ q :=
    (hΨc.eventually (by simp)).mono fun q hq => hq.differentiableAt one_ne_zero
  have hΨV : ∀ᶠ q in 𝓝 q0, Ψ q ∈ V :=
    hΨc.continuousAt.preimage_mem_nhds (by rw [hΨq0]; exact hV.mem_nhds hp1)
  -- the derivative of `G = Y ∘ Ψ`
  have hGd : ∀ᶠ q in 𝓝 q0,
      HasFDerivAt (Y ∘ Ψ) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (v (Ψ q))) q := by
    have hright' : ∀ᶠ q in 𝓝 q0, ∀ᶠ q' in 𝓝 q, Φ (Ψ q') = q' := hright.eventually_nhds
    filter_upwards [hright', hΨdiff, hΨV] with q hq hqd hqV
    have hYq := hY (Ψ q) hqV
    have hchain := hYq.comp q hqd.hasFDerivAt
    -- `φ ∘ Ψ = fst` near `q`
    have hφΨ : HasFDerivAt (φ ∘ Ψ) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      have h1 : HasFDerivAt (fun q' : ℝ × ℝ => q'.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
        hasFDerivAt_fst
      exact h1.congr_of_eventuallyEq (hq.mono fun q' hq' => by
        simpa [Φ] using congrArg Prod.fst hq')
    have hφΨ' : HasFDerivAt (φ ∘ Ψ) ((fderiv ℝ φ (Ψ q)).comp (fderiv ℝ Ψ q)) q :=
      ((hφ _ hqV).differentiableAt one_ne_zero).hasFDerivAt.comp q hqd.hasFDerivAt
    have heq := hφΨ.unique hφΨ'
    convert hchain using 1
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
    congr 1
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) heq
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hGd
  -- along the vertical segment through `q0`, `G` is constant
  set σ0 := q0.1
  set τ0 := q0.2
  have hmem : ∀ σ τ, |σ - σ0| < r → |τ - τ0| < r → (σ, τ) ∈ ball q0 r := by
    intro σ τ hσ hτ
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using hσ) (by simpa [Real.dist_eq] using hτ)
  have hconst : ∀ σ τ, |σ - σ0| < r → |τ - τ0| < r → (Y ∘ Ψ) (σ, τ) = (Y ∘ Ψ) (σ, τ0) := by
    intro σ τ hσ hτ
    set s := Ioo (τ0 - r) (τ0 + r)
    have hs : Convex ℝ s := convex_Ioo _ _
    have hder : ∀ t ∈ s, HasDerivWithinAt (fun t => (Y ∘ Ψ) (σ, t)) 0 s t := by
      intro t ht
      have ht' : |t - τ0| < r := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
      have h := hball (σ, t) (hmem σ t hσ ht')
      have hline : HasDerivAt (fun t : ℝ => ((σ, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
        (hasDerivAt_const t σ).prodMk (hasDerivAt_id t)
      have := h.comp_hasDerivAt t hline
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', zero_smul]
        at this
      exact this.hasDerivWithinAt
    have hb := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hder (fun _ _ => le_of_eq norm_zero)
      (show τ0 ∈ s by constructor <;> linarith)
      (show τ ∈ s by rw [abs_lt] at hτ; constructor <;> linarith [hτ.1, hτ.2])
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hb
    exact hb
  -- hence the `σ`-derivative, which is `v ∘ Ψ`, is the same at every height
  have hv : ∀ τ, |τ - τ0| < r → v (Ψ (σ0, τ)) = v (Ψ q0) := by
    intro τ hτ
    have hderσ : ∀ τ', |τ' - τ0| < r →
        HasDerivAt (fun σ => (Y ∘ Ψ) (σ, τ')) (v (Ψ (σ0, τ'))) σ0 := by
      intro τ' hτ'
      have h := hball (σ0, τ') (hmem σ0 τ' (by simp [hr]) hτ')
      have hline : HasDerivAt (fun σ : ℝ => ((σ, τ') : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) σ0 :=
        (hasDerivAt_id σ0).prodMk (hasDerivAt_const σ0 τ')
      have := h.comp_hasDerivAt σ0 hline
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', one_smul]
        at this
      exact this
    have h1 := hderσ τ hτ
    have h2 := hderσ τ0 (by simp [hr])
    have heq : (fun σ => (Y ∘ Ψ) (σ, τ)) =ᶠ[𝓝 σ0] (fun σ => (Y ∘ Ψ) (σ, τ0)) := by
      have : ∀ᶠ σ in 𝓝 σ0, |σ - σ0| < r := by
        have := Metric.ball_mem_nhds σ0 hr
        filter_upwards [this] with σ hσ
        simpa [Real.dist_eq] using hσ
      filter_upwards [this] with σ hσ using hconst σ τ hσ hτ
    have h1' := h1.congr_of_eventuallyEq heq.symm
    have := h1'.unique h2
    simpa [q0, σ0, τ0] using this
  -- all points `Ψ (σ0, τ)` have the same `(Y, v)`, so they coincide: contradiction
  have hr2 : |(τ0 + r / 2) - τ0| < r := by
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
  have hq1 : ((σ0, τ0 + r / 2) : ℝ × ℝ) ∈ ball q0 r := hmem σ0 _ (by simp [hr]) hr2
  have hq0b : q0 ∈ ball q0 r := mem_ball_self hr
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff_ball.1 (hright.and hΨV)
  set ρ := min r r'
  have hρ : 0 < ρ := lt_min hr hr'
  have hmem' : ((σ0, τ0 + ρ / 2) : ℝ × ℝ) ∈ ball q0 r' := by
    rw [mem_ball, Prod.dist_eq]
    refine max_lt (by simp [hr', σ0]) ?_
    rw [Real.dist_eq, show τ0 + ρ / 2 - q0.2 = ρ / 2 by simp [τ0],
      abs_of_pos (by linarith)]
    linarith [min_le_right r r']
  have hρr : |(τ0 + ρ / 2) - τ0| < r := by
    rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith [min_le_left r r']
  obtain ⟨hinv1, hV1⟩ := hball' _ hmem'
  have hY1 : Y (Ψ (σ0, τ0 + ρ / 2)) = Y (Ψ q0) := by
    have := hconst σ0 (τ0 + ρ / 2) (by simp [hr]) hρr
    simpa [σ0, τ0] using this
  have hv1 := hv (τ0 + ρ / 2) hρr
  have hpt := hinj _ hV1 _ (by rw [hΨq0]; exact hp1) hY1 hv1
  have := congrArg Φ hpt
  rw [hinv1] at this
  have h2 := congrArg Prod.snd this
  rw [hΨq0] at h2
  simp only [τ0] at h2
  have : (ρ / 2 : ℝ) = 0 := by
    have : q0.2 + ρ / 2 = (Φ p1).2 := h2
    simp only [q0] at this ⊢
    linarith
  linarith

/-- **`dY = 0`.** Under the hypotheses of `fderiv_eq_zero_of_rankOne`, `Y` has zero derivative on
`V`. -/
theorem hasFDerivAt_zero_of_rankOne (hE : Module.finrank ℝ E = 2) {V : Set E} (hV : IsOpen V)
    {φ : E → ℝ} {Y v : E → F} (hφ : ∀ p ∈ V, ContDiffAt ℝ 1 φ p)
    (hY : ∀ p ∈ V, HasFDerivAt Y ((fderiv ℝ φ p).smulRight (v p)) p)
    (hinj : ∀ p ∈ V, ∀ p' ∈ V, Y p = Y p' → v p = v p' → p = p') :
    ∀ p ∈ V, HasFDerivAt Y (0 : E →L[ℝ] F) p := by
  intro p hp
  have h := hY p hp
  rw [fderiv_eq_zero_of_rankOne hE hV hφ hY hinj p hp] at h
  simpa using h

section FocusDifferential

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Yi's identity (7).** Let `y (s, p)` be a family of rays, `Y p = y (s* p, p)` and
`Z p = y (ℓ p, p)` with `s* p₀ = ℓ p₀ = s₀`. If `Z` has zero differential at `p₀` then
`dY_{p₀} = ∂_s y (s₀, p₀) ⊗ d(s* − ℓ)_{p₀}`. -/
theorem hasFDerivAt_focus_of_hasFDerivAt_zero {y : ℝ × P → F} {D : ℝ × P →L[ℝ] F}
    {sstar ℓ : P → ℝ} {a b : P →L[ℝ] ℝ} {p0 : P} {s0 : ℝ}
    (hy : HasFDerivAt y D (s0, p0)) (ha : HasFDerivAt sstar a p0) (hb : HasFDerivAt ℓ b p0)
    (hs : sstar p0 = s0) (hl : ℓ p0 = s0)
    (hZ : HasFDerivAt (fun p => y (ℓ p, p)) (0 : P →L[ℝ] F) p0) :
    HasFDerivAt (fun p => y (sstar p, p)) ((a - b).smulRight (D (1, 0))) p0 := by
  have hY : HasFDerivAt (fun p => y (sstar p, p)) (D.comp (a.prod (ContinuousLinearMap.id ℝ P)))
      p0 := by
    have h := ha.prodMk (hasFDerivAt_id p0)
    have hy' : HasFDerivAt y D (sstar p0, id p0) := by simpa [hs] using hy
    have := HasFDerivAt.comp (g := y) (f := fun p => (sstar p, id p)) p0 hy' h
    exact this
  have hZ' : HasFDerivAt (fun p => y (ℓ p, p)) (D.comp (b.prod (ContinuousLinearMap.id ℝ P)))
      p0 := by
    have h := hb.prodMk (hasFDerivAt_id p0)
    have hy' : HasFDerivAt y D (ℓ p0, id p0) := by simpa [hl] using hy
    have := HasFDerivAt.comp (g := y) (f := fun p => (ℓ p, id p)) p0 hy' h
    exact this
  have h0 := hZ'.unique hZ
  convert hY using 1
  refine ContinuousLinearMap.ext fun w => ?_
  have hw := congrArg (fun L : P →L[ℝ] F => L w) h0
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply] at hw
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  have hsplit : ((a w, w) : ℝ × P) = (a w - b w) • ((1 : ℝ), (0 : P)) + (b w, w) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, hw]
  simp

end FocusDifferential

end MathlibExt.Analysis.Calculus.RankOneLevelCurve
