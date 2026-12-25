/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFirstVariation3D
public import MathlibExt.Analysis.Calculus.EikonalHessian

/-!
# Yi's Lemma 3.2 for the distance function of a simple metric (BR3, rung 1b)

For a simple smooth cometric `G = g⁻¹` on an open `U`, the polar radius `r_p(x) = N(exp_p⁻¹ x)`
(which is the `g`-distance on a cube-convex closed cube, `riemDist_eq_metricPolarCalib`) is
jointly smooth in the base point and the point, off the diagonal:

* `contDiffAt_metricPolarCalib_joint`: `(p, x) ↦ r_p(x)` is `C^n` at every `(p, exp_p ξ)`
  (inverse function theorem for `(p, ξ) ↦ (p, exp_p ξ)`, plus openness of the joint domain).

For a smooth curve `q(a)` of base points (in Yi: a curve in the boundary through `p = q 0`), put
`F(z, a) = r_{q(a)}(z)`. Along the unit geodesic `c(t) = x(t)` from `(p, θ)`:

* `hasDerivAt_hessian_metricPolarCalib` (Yi, Lemma 3.2): `t ↦ ∂²_a F(c t, 0)` has derivative
  `-|∇_z ∂_a F|²_G`, so it is non-increasing, strictly where `∇_z ∂_a F ≠ 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

section Joint

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

include hG in
lemma contDiff_inner_cometric_joint :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Ed d × Ed d => ⟪q.2, G q.1 q.2⟫) :=
  contDiff_snd.inner ℝ ((hG.smooth.comp contDiff_fst).clm_apply contDiff_snd)

include hG in
lemma contDiffAt_metricNorm_joint {q : Ed d × Ed d} (hq : q.2 ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (fun q : Ed d × Ed d => metricNorm G q.1 q.2) q :=
  ((contDiff_inner_cometric_joint hG).contDiffAt.of_le (by exact_mod_cast le_top)).sqrt
    (hG.pos q.1 q.2 hq).ne'

include hG in
lemma contDiffAt_metricDir_joint {q : Ed d × Ed d} (hq : q.2 ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (fun q : Ed d × Ed d => metricDir G q.1 q.2) q :=
  ((contDiffAt_metricNorm_joint hG hq n).inv (metricNorm_pos hG hq).ne').smul contDiffAt_snd

/-- `(p, ξ) ↦ exp_p ξ` is `C^n` away from `ξ = 0`. -/
lemma contDiffAt_metricExp_joint {q : Ed d × Ed d} (hq : q.2 ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (fun q : Ed d × Ed d => metricExp hG hR q.1 q.2) q := by
  have hin : ContDiffAt ℝ n
      (fun q : Ed d × Ed d => ((q.1, metricDir G q.1 q.2), metricNorm G q.1 q.2)) q :=
    (contDiffAt_fst.prodMk (contDiffAt_metricDir_joint hG hq n)).prodMk
      (contDiffAt_metricNorm_joint hG hq n)
  exact (contDiff_metricFlow_fst hG hR n).contDiffAt.comp q hin

/-- The joint punctured domain `{(p, ξ) : p ∈ U, ξ ∈ D_p}`. -/
def metricJointDomain (U : Set (Ed d)) : Set (Ed d × Ed d) :=
  {q | q.1 ∈ U ∧ q.2 ∈ metricPolarDomain hG hR q.1 U}

lemma isOpen_metricJointDomain {U : Set (Ed d)} (hUo : IsOpen U) :
    IsOpen (metricJointDomain hG hR U) := by
  set X := {q : Ed d × Ed d // q.2 ≠ 0}
  set F : X × ℝ → Ed d := fun z =>
    (metricFlow hG hR (z.2 * metricNorm G z.1.1.1 z.1.1.2) (z.1.1.1, metricDir G z.1.1.1 z.1.1.2)).1
  have hdir : Continuous fun x : X => metricDir G x.1.1 x.1.2 :=
    continuous_iff_continuousAt.2 fun x =>
      (contDiffAt_metricDir_joint hG x.2 0).continuousAt.comp continuous_subtype_val.continuousAt
  have hrad : Continuous fun x : X => metricNorm G x.1.1 x.1.2 :=
    continuous_iff_continuousAt.2 fun x =>
      (contDiffAt_metricNorm_joint hG x.2 0).continuousAt.comp continuous_subtype_val.continuousAt
  have hF : Continuous F := by
    have hin : Continuous fun z : X × ℝ =>
        (((z.1.1.1, metricDir G z.1.1.1 z.1.1.2) : Phase d),
          z.2 * metricNorm G z.1.1.1 z.1.1.2) :=
      (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk
        (hdir.comp continuous_fst)).prodMk (continuous_snd.mul (hrad.comp continuous_fst))
    exact (contDiff_metricFlow_fst hG hR 0).continuous.comp hin
  have hA := isOpen_setOf_forall_Icc hF hUo 0 1
  have heq : metricJointDomain hG hR U =
      Subtype.val '' {x : X | ∀ l ∈ Icc (0 : ℝ) 1, F (x, l) ∈ U} := by
    ext ⟨p, v⟩
    constructor
    · rintro ⟨hp, hv, hs⟩
      refine ⟨⟨(p, v), hv⟩, fun l hl => ?_, rfl⟩
      rcases hl.1.lt_or_eq with h | h
      · have := hs l ⟨h, hl.2⟩
        rwa [metricExp_smul hG hR p v h] at this
      · simp only [F, ← h, zero_mul, metricFlow_zero]; exact hp
    · rintro ⟨⟨⟨p', v'⟩, hv⟩, hx, hxe⟩
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨rfl, rfl⟩ := hxe
      refine ⟨?_, hv, fun s hs => ?_⟩
      · have := hx 0 ⟨le_rfl, zero_le_one⟩
        simpa [F, metricFlow_zero] using this
      · rw [metricExp_smul hG hR _ _ hs.1]
        exact hx s ⟨hs.1.le, hs.2⟩
  rw [heq]
  exact (isOpen_ne_fun continuous_snd continuous_const).isOpenMap_subtype_val _ hA

/-- The map `Ψ(p, ξ) = (p, exp_p ξ)`. -/
noncomputable def metricExpPair (q : Ed d × Ed d) : Ed d × Ed d :=
  (q.1, metricExp hG hR q.1 q.2)

lemma hasFDerivAt_metricExpPair {q : Ed d × Ed d} (hq : q.2 ≠ 0) :
    HasFDerivAt (metricExpPair hG hR)
      ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod
        (fderiv ℝ (fun q : Ed d × Ed d => metricExp hG hR q.1 q.2) q)) q :=
  hasFDerivAt_fst.prodMk
    ((contDiffAt_metricExp_joint hG hR hq 1).differentiableAt one_ne_zero).hasFDerivAt

/-- The derivative of `Ψ` at `(p, ξ)` is invertible when `D exp_p(ξ)` is onto. -/
lemma exists_equiv_hasFDerivAt_metricExpPair {p ξ : Ed d} (hξ : ξ ≠ 0)
    (hsurj : Surjective (fderiv ℝ (metricExp hG hR p) ξ)) :
    ∃ e : (Ed d × Ed d) ≃L[ℝ] (Ed d × Ed d),
      HasFDerivAt (metricExpPair hG hR) (e : (Ed d × Ed d) →L[ℝ] (Ed d × Ed d)) (p, ξ) := by
  have hL := hasFDerivAt_metricExpPair hG hR (q := (p, ξ)) hξ
  set E' := fderiv ℝ (fun q : Ed d × Ed d => metricExp hG hR q.1 q.2) (p, ξ)
  set L := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod E'
  have hE : HasFDerivAt (fun q : Ed d × Ed d => metricExp hG hR q.1 q.2) E' (p, ξ) :=
    ((contDiffAt_metricExp_joint hG hR (q := (p, ξ)) hξ 1).differentiableAt
      one_ne_zero).hasFDerivAt
  have hcomp : HasFDerivAt (fun v => metricExp hG hR p v)
      (E'.comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d))) ξ :=
    hE.comp ξ (hasFDerivAt_prodMk_right p ξ)
  have hB : fderiv ℝ (metricExp hG hR p) ξ = E'.comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)) :=
    hcomp.fderiv
  have hBinj : Injective (fderiv ℝ (metricExp hG hR p) ξ) :=
    (LinearMap.injective_iff_surjective
      (f := ((fderiv ℝ (metricExp hG hR p) ξ : Ed d →L[ℝ] Ed d) : Ed d →ₗ[ℝ] Ed d))).2 hsurj
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
    have h1 : w.1 = 0 := by simpa [L] using congrArg Prod.fst hw
    have h2 : E' w = 0 := by simpa [L] using congrArg Prod.snd hw
    have hw' : w = (0, w.2) := by ext <;> simp [h1]
    have h3 : fderiv ℝ (metricExp hG hR p) ξ w.2 = 0 := by
      rw [hB]
      calc E' (ContinuousLinearMap.inr ℝ (Ed d) (Ed d) w.2) = E' (0, w.2) := rfl
        _ = E' w := congrArg E' hw'.symm
        _ = 0 := h2
    have h4 : w.2 = 0 := hBinj (by rw [h3, map_zero])
    rw [hw', h4]; rfl
  have hsurjL : Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : (Ed d × Ed d) →ₗ[ℝ] (Ed d × Ed d)))).1 hinj
  refine ⟨(LinearEquiv.ofBijective (L : (Ed d × Ed d) →ₗ[ℝ] (Ed d × Ed d))
    ⟨hinj, hsurjL⟩).toContinuousLinearEquiv, ?_⟩
  have he : (((LinearEquiv.ofBijective (L : (Ed d × Ed d) →ₗ[ℝ] (Ed d × Ed d))
      ⟨hinj, hsurjL⟩).toContinuousLinearEquiv : (Ed d × Ed d) ≃L[ℝ] (Ed d × Ed d)) :
      (Ed d × Ed d) →L[ℝ] (Ed d × Ed d)) = L := by
    exact ContinuousLinearMap.ext fun w => rfl
  rw [he]; exact hL

/-- **Joint smoothness of the polar radius.** On a simple `U`, `(p', x') ↦ r_{p'}(x')` is `C^n`
at `(p, exp_p ξ)` for every `ξ` in the punctured domain `D_p`. -/
theorem contDiffAt_metricPolarCalib_joint {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {p ξ : Ed d} (hp : p ∈ U) (hξ : ξ ∈ metricPolarDomain hG hR p U) (n : ℕ) (hn : n ≠ 0) :
    ContDiffAt ℝ n (fun y : Ed d × Ed d => metricPolarCalib hG hR U y.1 y.2)
      (p, metricExp hG hR p ξ) := by
  have hq : (p, ξ).2 ≠ 0 := hξ.1
  have hΨc : ContDiffAt ℝ n (metricExpPair hG hR) (p, ξ) :=
    contDiffAt_fst.prodMk (contDiffAt_metricExp_joint hG hR hq n)
  obtain ⟨e, he⟩ := exists_equiv_hasFDerivAt_metricExpPair hG hR hξ.1 (hU.surj p hp ξ hξ)
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have hs := hΨc.hasStrictFDerivAt he hn'
  set ψ := hΨc.localInverse he hn'
  have hψc : ContDiffAt ℝ n ψ (metricExpPair hG hR (p, ξ)) := hΨc.to_localInverse he hn'
  have hψq : ψ (metricExpPair hG hR (p, ξ)) = (p, ξ) := hΨc.localInverse_apply_image he hn'
  have hright : ∀ᶠ y in 𝓝 (metricExpPair hG hR (p, ξ)), metricExpPair hG hR (ψ y) = y :=
    hs.eventually_right_inverse
  have hmem : ∀ᶠ y in 𝓝 (metricExpPair hG hR (p, ξ)), ψ y ∈ metricJointDomain hG hR U := by
    refine hψc.continuousAt.preimage_mem_nhds ?_
    rw [hψq]
    exact (isOpen_metricJointDomain hG hR hU.isOpen).mem_nhds ⟨hp, hξ⟩
  have heq : (fun y : Ed d × Ed d => metricPolarCalib hG hR U y.1 y.2)
      =ᶠ[𝓝 (metricExpPair hG hR (p, ξ))]
        (fun y : Ed d × Ed d => metricNorm G y.1 y.2) ∘ ψ := by
    filter_upwards [hright, hmem] with y hy hm
    have h1 : (ψ y).1 = y.1 := by have := congrArg Prod.fst hy; exact this
    have h2 : metricExp hG hR (ψ y).1 (ψ y).2 = y.2 := by
      have := congrArg Prod.snd hy; exact this
    simp only [comp_apply]
    rw [metricPolarCalib, ← h2, ← h1, (hU.bijOn _ hm.1).injOn.leftInvOn_invFunOn hm.2]
  have hfin : ContDiffAt ℝ n ((fun y : Ed d × Ed d => metricNorm G y.1 y.2) ∘ ψ)
      (metricExpPair hG hR (p, ξ)) := by
    refine ContDiffAt.comp _ ?_ hψc
    rw [hψq]; exact contDiffAt_metricNorm_joint hG hq n
  exact hfin.congr_of_eventuallyEq heq

end Joint

/-! ## Yi's Lemma 3.2 for the polar radius -/

section Hessian

open EikonalHessian

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- `F(z, a) = r_{q(a)}(z)`: the polar radius from the moving base point `q(a)`. -/
noncomputable def polarFamily (U : Set (Ed d)) (q : ℝ → Ed d) (w : Ed d × ℝ) : ℝ :=
  metricPolarCalib hG hR U (q w.2) w.1

/-- `F` is `C³` at every `(z, a)` with `z, q a ∈ U`, `z ≠ q a`. -/
theorem contDiffAt_polarFamily {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {q : ℝ → Ed d}
    (hq : ContDiff ℝ 3 q) {z : Ed d} {a : ℝ} (hqa : q a ∈ U) (hz : z ∈ U) (hne : z ≠ q a) :
    ContDiffAt ℝ 3 (polarFamily hG hR U q) (z, a) := by
  obtain ⟨ξ, hξ, hξe⟩ := (hU.bijOn (q a) hqa).surjOn ⟨hz, hne⟩
  have h := contDiffAt_metricPolarCalib_joint hG hR hU hqa hξ 3 (by norm_num)
  rw [hξe] at h
  have hin : ContDiffAt ℝ 3 (fun w : Ed d × ℝ => (q w.2, w.1)) (z, a) :=
    (hq.contDiffAt.comp _ contDiffAt_snd).prodMk contDiffAt_fst
  exact ContDiffAt.comp (g := fun y : Ed d × Ed d => metricPolarCalib hG hR U y.1 y.2)
    (f := fun w : Ed d × ℝ => (q w.2, w.1)) (z, a) h hin

/-- The `z`-gradient of `F` is the endpoint covector of the geodesic from `q b`. -/
theorem gz_polarFamily {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {q : ℝ → Ed d}
    (hq : ContDiff ℝ 3 q) {b : ℝ} (hqb : q b ∈ U) {ζ : Ed d}
    (hζ : ζ ∈ metricPolarDomain hG hR (q b) U) :
    gz (polarFamily hG hR U q) (metricExp hG hR (q b) ζ, b) =
      metricEndCovector hG hR (q b) ζ := by
  set z := metricExp hG hR (q b) ζ
  have hzU := (hU.bijOn (q b) hqb).mapsTo hζ
  have hF := (contDiffAt_polarFamily hG hR hU hq hqb hzU.1 hzU.2).differentiableAt
    (by norm_num)
  have h1 := HasFDerivAt.comp (g := polarFamily hG hR U q) (f := fun z' : Ed d => (z', b)) z
    hF.hasFDerivAt (hasFDerivAt_prodMk_left z b)
  have h2 := hasFDerivAt_metricPolarCalib hG hR hU hqb hζ
  have h3 : dz (polarFamily hG hR U q) (z, b) =
      innerSL ℝ (metricEndCovector hG hR (q b) ζ) := h1.unique h2
  rw [gz, h3]
  apply (InnerProductSpace.toDual ℝ (Ed d)).symm_apply_eq.2
  ext w
  rfl

/-- **Eikonal equation** for `F` in `z`: `⟪∇_z F, G ∇_z F⟫ = 1` off the diagonal. -/
theorem eikonal_polarFamily {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {q : ℝ → Ed d}
    (hq : ContDiff ℝ 3 q) {z : Ed d} {b : ℝ} (hqb : q b ∈ U) (hz : z ∈ U) (hne : z ≠ q b) :
    ⟪gz (polarFamily hG hR U q) (z, b), G z (gz (polarFamily hG hR U q) (z, b))⟫ = 1 := by
  obtain ⟨ζ, hζ, rfl⟩ := (hU.bijOn (q b) hqb).surjOn ⟨hz, hne⟩
  rw [gz_polarFamily hG hR hU hq hqb hζ]
  have h := metricHam_endCovector hG hR (p := q b) hζ.1
  simp only [metricHam] at h
  linarith

include hG in
lemma isSymmetric_cometric (z : Ed d) : ((G z : Ed d →L[ℝ] Ed d) : Ed d →ₗ[ℝ] Ed d).IsSymmetric :=
  fun u w => hG.symm z u w

/-- **Yi, Lemma 3.2, for the distance function.** Let `q` be a `C³` curve of base points with
`q 0 = p ∈ U`, and `x(s)` the unit geodesic from `(p, θ)`, defined in `U` up to time `t`. Then
`s ↦ ∂²_a r_{q(a)}(x(s))|_{a=0}` has derivative `-|∇_z ∂_a F|²_G ≤ 0` at `t`. -/
theorem hasDerivAt_hessian_metricPolarCalib {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {q : ℝ → Ed d} (hq : ContDiff ℝ 3 q) {p θ : Ed d} (hp : p ∈ U) (hq0 : q 0 = p)
    (hθ : metricHam G (p, θ) = 1 / 2) {t : ℝ} (ht : 0 < t)
    (htθ : t • θ ∈ metricPolarDomain hG hR p U) :
    HasDerivAt (fun s => da (da (polarFamily hG hR U q)) ((metricFlow hG hR s (p, θ)).1, 0))
      (-⟪gz (da (polarFamily hG hR U q)) ((metricFlow hG hR t (p, θ)).1, 0),
        G (metricFlow hG hR t (p, θ)).1
          (gz (da (polarFamily hG hR U q)) ((metricFlow hG hR t (p, θ)).1, 0))⟫) t := by
  set F := polarFamily hG hR U q
  set c : ℝ → Ed d := fun s => (metricFlow hG hR s (p, θ)).1
  have hN := metricNorm_eq_one hθ
  have hD := metricDir_eq_self hθ
  have hct : metricExp hG hR p (t • θ) = c t := by
    simp only [c]; rw [metricExp_smul hG hR p θ ht, hN, hD, mul_one]
  have hend : metricEndCovector hG hR p (t • θ) = (metricFlow hG hR t (p, θ)).2 := by
    rw [metricEndCovector, metricNorm_smul p θ ht.le, metricDir_smul hG p θ ht, hN, hD, mul_one]
  have hcU := (hU.bijOn p hp).mapsTo htθ
  rw [hct] at hcU
  -- `q b ∈ U` and `q b ≠ c t` for `b` near `0`
  have hqc : Continuous q := hq.continuous
  have hev : ∀ᶠ b in 𝓝 (0 : ℝ), q b ∈ U ∧ q b ≠ c t := by
    have h1 : ∀ᶠ b in 𝓝 (0 : ℝ), q b ∈ U :=
      hqc.continuousAt.preimage_mem_nhds (by rw [hq0]; exact hU.isOpen.mem_nhds hp)
    have h2 : ∀ᶠ b in 𝓝 (0 : ℝ), q b ≠ c t :=
      hqc.continuousAt.eventually_ne (by rw [hq0]; exact fun h => hcU.2 h.symm)
    exact h1.and h2
  have hq0U : q 0 ∈ U := by rw [hq0]; exact hp
  have hF3 : ContDiffAt ℝ 3 F (c t, 0) :=
    contDiffAt_polarFamily hG hR hU hq hq0U hcU.1 (by rw [hq0]; exact hcU.2)
  have hgz : gz F (c t, 0) = (metricFlow hG hR t (p, θ)).2 := by
    have h := gz_polarFamily hG hR hU hq hq0U (ζ := t • θ) (by rw [hq0]; exact htθ)
    simp only [hq0] at h
    rw [hct, hend] at h
    exact h
  have hball : ‖c t‖ ≤ R := by simpa using hU.subset_ball hcU.1
  have hband : metricHam G (p, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hθ]; norm_num
  have hc : HasDerivAt c (G (c t) (gz F (c t, 0))) t := by
    rw [hgz]; exact metricFlow_velocity hG hR hband hball
  have heik : ∀ᶠ b in 𝓝 (0 : ℝ), ⟪gz F (c t, b), G (c t) (gz F (c t, b))⟫ = 1 :=
    hev.mono fun b hb => eikonal_polarFamily hG hR hU hq hb.1 hcU.1 (Ne.symm hb.2)
  exact hasDerivAt_hessian_along G (isSymmetric_cometric hG) hF3 hc heik

end Hessian

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
