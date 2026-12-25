/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricExpDiffeo3D

/-!
# The geodesic flow of a pulled-back flat metric

Let `Φ : ℝᵈ → ℝᵈ` be a `C²` bijection with inverse `Ψ` and invertible derivative `DΦ(x)` (inverse
`Dinv x`), and let `G(x) = DΦ(x)⁻¹ DΦ(x)⁻ᵀ` be the cometric of the pulled-back flat metric
`g = Φ^* δ = DΦᵀ DΦ`. Its geodesics are the straight lines of the flat metric carried back by `Ψ`:

* `metricFlow_conj`: for `H(p, θ) = 1/2` (`‖DΦ(p)⁻ᵀ θ‖ = 1`), with `η = DΦ(p)⁻ᵀ θ`,
  `metricFlow G t (p, θ) = (Ψ(Φ p + t η), DΦ(Ψ(Φ p + t η))ᵀ η)`
  as long as the curve stays in `closedBall 0 R`;
* `metricExp_conj`: `metricExp G p ξ = Ψ(Φ p + DΦ(p)⁻ᵀ ξ)` under the same proviso;
* `metricNorm_conj`: `N_G(p, ξ) = ‖DΦ(p)⁻ᵀ ξ‖`.

The momentum equation is read off from the identity `H(x, DΦ(x)ᵀ η) = ½ ‖η‖²` (valid for all `x`)
and the symmetry of `D²Φ`; no derivative of `x ↦ DΦ(x)⁻¹` is needed.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open ContinuousLinearMap (adjoint)
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

/-- The adjoint as a bounded real-linear map on operators. -/
lemma isBoundedLinearMap_adjoint_Ed :
    IsBoundedLinearMap ℝ (fun B : Ed d →L[ℝ] Ed d => adjoint B) := by
  refine ⟨⟨fun B C => map_add _ B C, fun c B => ?_⟩, ⟨1, one_pos, fun B => by simp⟩⟩
  rw [LinearIsometryEquiv.map_smulₛₗ]
  simp

/-- The adjoint, as a continuous real-linear map. -/
noncomputable def adjointCLM_Ed : (Ed d →L[ℝ] Ed d) →L[ℝ] (Ed d →L[ℝ] Ed d) :=
  (isBoundedLinearMap_adjoint_Ed (d := d)).toContinuousLinearMap

lemma adjointCLM_Ed_apply (B : Ed d →L[ℝ] Ed d) : adjointCLM_Ed B = adjoint B := rfl

section Conj

variable {Φ Ψ : Ed d → Ed d} (hΦ : ContDiff ℝ 2 Φ) {Dinv : Ed d → Ed d →L[ℝ] Ed d}
  (hL : ∀ x, Dinv x ∘L fderiv ℝ Φ x = ContinuousLinearMap.id ℝ (Ed d))
  (hRi : ∀ x, fderiv ℝ Φ x ∘L Dinv x = ContinuousLinearMap.id ℝ (Ed d))
  (hΨc : Continuous Ψ) (hΦΨ : ∀ y, Φ (Ψ y) = y) (hΨΦ : ∀ x, Ψ (Φ x) = x)
  {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
  (hGe : ∀ x, G x = Dinv x ∘L adjoint (Dinv x))

include hRi in
lemma adj_Dinv_adj_D (x η : Ed d) : adjoint (Dinv x) (adjoint (fderiv ℝ Φ x) η) = η := by
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, hRi,
    ContinuousLinearMap.adjoint_id]
  rfl

include hL in
lemma adj_D_adj_Dinv (x ξ : Ed d) : adjoint (fderiv ℝ Φ x) (adjoint (Dinv x) ξ) = ξ := by
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, hL,
    ContinuousLinearMap.adjoint_id]
  rfl

include hRi hGe in
lemma G_adj_D (x η : Ed d) : G x (adjoint (fderiv ℝ Φ x) η) = Dinv x η := by
  rw [hGe, ContinuousLinearMap.comp_apply, adj_Dinv_adj_D hRi]

include hGe in
lemma inner_G_conj (x ξ : Ed d) : ⟪ξ, G x ξ⟫ = ‖adjoint (Dinv x) ξ‖ ^ 2 := by
  rw [hGe, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]

include hGe in
/-- `N_G(p, ξ) = ‖DΦ(p)⁻ᵀ ξ‖`. -/
lemma metricNorm_conj (x ξ : Ed d) : metricNorm G x ξ = ‖adjoint (Dinv x) ξ‖ := by
  rw [metricNorm, inner_G_conj hGe, Real.sqrt_sq (norm_nonneg _)]

include hRi hGe in
lemma metricHam_conj (x η : Ed d) :
    metricHam G (x, adjoint (fderiv ℝ Φ x) η) = 1 / 2 * ‖η‖ ^ 2 := by
  simp only [metricHam]
  rw [inner_G_conj hGe, adj_Dinv_adj_D hRi]

include hΦ hL hRi hΨc hΦΨ in
/-- `DΨ(y) = DΦ(Ψ y)⁻¹`. -/
lemma hasFDerivAt_inv_conj (y : Ed d) : HasFDerivAt Ψ (Dinv (Ψ y)) y := by
  set e := ContinuousLinearEquiv.equivOfInverse' (fderiv ℝ Φ (Ψ y)) (Dinv (Ψ y)) (hRi _) (hL _)
  have hf : HasFDerivAt Φ (e : Ed d →L[ℝ] Ed d) (Ψ y) :=
    ((hΦ.differentiable (by norm_num)) (Ψ y)).hasFDerivAt
  have h := HasFDerivAt.of_local_left_inverse hΨc.continuousAt hf (Eventually.of_forall hΦΨ)
  exact h

include hΦ hRi hG hGe in
/-- **Position gradient of `H` on the lifted covectors**: by differentiating
`H(x, DΦ(x)ᵀ η) = ½ ‖η‖²`, `⟨∂_x H, a⟩ = -⟨η, D²Φ(x)(a, DΦ(x)⁻¹ η)⟩`. -/
lemma inner_posGrad_conj (x η a : Ed d) :
    ⟪posGrad (metricHam G) (x, adjoint (fderiv ℝ Φ x) η), a⟫ =
      -⟪η, fderiv ℝ (fderiv ℝ Φ) x a (Dinv x η)⟫ := by
  set q : Phase d := (x, adjoint (fderiv ℝ Φ x) η)
  have hD2 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) x) x :=
    ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have hβ : HasFDerivAt (fun x' => adjointCLM_Ed (fderiv ℝ Φ x') η)
      ((adjointCLM_Ed.comp (fderiv ℝ (fderiv ℝ Φ) x)).flip η) x := by
    have h := (adjointCLM_Ed.hasFDerivAt.comp x hD2).clm_apply (hasFDerivAt_const η x)
    convert h using 1
    all_goals first | rfl | rw [ContinuousLinearMap.comp_zero, zero_add]
  have hlift : HasFDerivAt (fun x' => (x', adjoint (fderiv ℝ Φ x') η))
      ((ContinuousLinearMap.id ℝ (Ed d)).prod
        ((adjointCLM_Ed.comp (fderiv ℝ (fderiv ℝ Φ) x)).flip η)) x :=
    (hasFDerivAt_id x).prodMk hβ
  have hH : HasFDerivAt (metricHam G) (fderiv ℝ (metricHam G) q) q :=
    ((contDiff_metricHam hG.smooth).differentiable (by simp) q).hasFDerivAt
  have hcomp := hH.comp x hlift
  have hconst : (metricHam G ∘ fun x' => (x', adjoint (fderiv ℝ Φ x') η)) =
      fun _ => 1 / 2 * ‖η‖ ^ 2 := by
    funext x'
    exact metricHam_conj hRi hGe x' η
  rw [hconst] at hcomp
  have h0 := congrArg (fun L : Ed d →L[ℝ] ℝ => L a) ((hasFDerivAt_const _ x).unique hcomp)
  simp only [zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, adjointCLM_Ed_apply] at h0
  have hsplit : fderiv ℝ (metricHam G) q
      (a, adjoint (fderiv ℝ (fderiv ℝ Φ) x a) η) =
      fderiv ℝ (metricHam G) q (a, 0) +
        fderiv ℝ (metricHam G) q (0, adjoint (fderiv ℝ (fderiv ℝ Φ) x a) η) := by
    rw [← map_add]; simp
  rw [hsplit, ← inner_posGrad, ← inner_momGrad, momGrad_metricHam hG] at h0
  have hm : ⟪G q.1 q.2, adjoint (fderiv ℝ (fderiv ℝ Φ) x a) η⟫ =
      ⟪η, fderiv ℝ (fderiv ℝ Φ) x a (Dinv x η)⟫ := by
    simp only [q]
    rw [G_adj_D hRi hGe, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  rw [hm] at h0
  linarith

include hΦ hL hRi hΨc hΦΨ hΨΦ hG hGe in
/-- **The geodesic flow of `Φ^* δ` is the conjugated straight-line flow**, as long as the curve
stays in `closedBall 0 R`. -/
theorem metricFlow_conj {R : ℝ} (hR : 0 < R) {p θ : Ed d} (hθ : ‖adjoint (Dinv p) θ‖ = 1)
    {T : ℝ} (hline : ∀ s ∈ Icc 0 T, ‖Ψ (Φ p + s • adjoint (Dinv p) θ)‖ ≤ R) :
    ∀ s ∈ Icc 0 T, metricFlow hG hR s (p, θ) =
      (Ψ (Φ p + s • adjoint (Dinv p) θ),
        adjoint (fderiv ℝ Φ (Ψ (Φ p + s • adjoint (Dinv p) θ))) (adjoint (Dinv p) θ)) := by
  set η := adjoint (Dinv p) θ with hη
  set γ : ℝ → Phase d := fun s => (Ψ (Φ p + s • η), adjoint (fderiv ℝ Φ (Ψ (Φ p + s • η))) η)
  have hθ' : θ = adjoint (fderiv ℝ Φ p) η := (adj_D_adj_Dinv hL p θ).symm
  have hq : metricHam G (p, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [hθ', metricHam_conj hRi hGe, hθ]; norm_num
  have h0 : γ 0 = (p, θ) := by simp only [γ, zero_smul, add_zero, hΨΦ, ← hθ']
  clear_value η
  intro s hs
  refine (hamFlow_eq_of_hamilton _ hR _ hq (γ := γ) h0 (fun t ht => ⟨hline t ht, ?_⟩) s hs).symm
  -- position
  set x : ℝ → Ed d := fun t => Ψ (Φ p + t • η)
  have hy : HasDerivAt (fun t : ℝ => Φ p + t • η) η t := by
    simpa using ((hasDerivAt_id t).smul_const η).const_add (Φ p)
  have hx : HasDerivAt x (Dinv (x t) η) t :=
    (hasFDerivAt_inv_conj hΦ hL hRi hΨc hΦΨ (Φ p + t • η)).comp_hasDerivAt t hy
  -- momentum
  have hD2 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (x t)) (x t) :=
    ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (x t)).hasFDerivAt
  have hξ : HasDerivAt (fun t' => adjointCLM_Ed (fderiv ℝ Φ (x t')) η)
      (adjointCLM_Ed (fderiv ℝ (fderiv ℝ Φ) (x t) (Dinv (x t) η)) η) t := by
    have h := ((adjointCLM_Ed.hasFDerivAt.comp (x t) hD2).comp_hasDerivAt t hx).clm_apply
      (hasDerivAt_const t η)
    convert h using 1
    all_goals first | rfl | (rw [map_zero, add_zero]; rfl)
  have hsym : IsSymmSndFDerivAt ℝ Φ (x t) :=
    hΦ.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hfield : hamField (metricHam G) (γ t) =
      (Dinv (x t) η, adjoint (fderiv ℝ (fderiv ℝ Φ) (x t) (Dinv (x t) η)) η) := by
    simp only [hamField, γ, momGrad_metricHam hG]
    refine Prod.ext (G_adj_D hRi hGe _ _) (ext_inner_right ℝ fun a => ?_)
    rw [inner_neg_left, inner_posGrad_conj hΦ hRi hG hGe, neg_neg,
      ContinuousLinearMap.adjoint_inner_left, real_inner_comm, hsym]
    exact real_inner_comm _ _
  rw [hfield]
  exact hx.prodMk hξ

include hΦ hL hRi hΨc hΦΨ hΨΦ hG hGe in
/-- **The exponential map of `Φ^* δ`**: `exp_p ξ = Ψ(Φ p + DΦ(p)⁻ᵀ ξ)` when the conjugated segment
stays in `closedBall 0 R`. -/
theorem metricExp_conj {R : ℝ} (hR : 0 < R) {p ξ : Ed d} (hξ : ξ ≠ 0)
    (hline : ∀ s ∈ Icc (0 : ℝ) 1, ‖Ψ (Φ p + s • adjoint (Dinv p) ξ)‖ ≤ R) :
    metricExp hG hR p ξ = Ψ (Φ p + adjoint (Dinv p) ξ) := by
  have hN := metricNorm_pos hG (p := p) hξ
  set N := metricNorm G p ξ with hNdef
  have hNe : N = ‖adjoint (Dinv p) ξ‖ := metricNorm_conj hGe p ξ
  have hdir : adjoint (Dinv p) (metricDir G p ξ) = N⁻¹ • adjoint (Dinv p) ξ := by
    rw [metricDir, map_smul]
  have hunit : ‖adjoint (Dinv p) (metricDir G p ξ)‖ = 1 := by
    rw [hdir, norm_smul, norm_inv, Real.norm_of_nonneg hN.le, ← hNe, inv_mul_cancel₀ hN.ne']
  have hsc : ∀ s, s • adjoint (Dinv p) (metricDir G p ξ) = (s / N) • adjoint (Dinv p) ξ := by
    intro s; rw [hdir, smul_smul, div_eq_mul_inv]
  have hf := metricFlow_conj hΦ hL hRi hΨc hΦΨ hΨΦ hG hGe hR hunit (T := N) (fun s hs => by
    rw [hsc]
    exact hline _ ⟨div_nonneg hs.1 hN.le, (div_le_one hN).2 hs.2⟩) N ⟨hN.le, le_rfl⟩
  rw [metricExp, hf, hsc, div_self hN.ne', one_smul]

end Conj

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
