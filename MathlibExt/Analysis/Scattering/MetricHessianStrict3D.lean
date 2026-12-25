/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricDistanceHessian3D

/-!
# Strictness in Yi's Lemma 3.2 (BR3, rung T2b)

For a simple smooth cometric `G = g⁻¹` on an open `U`, a `C³` curve `q` of base points with
`q 0 = p`, and the unit geodesic `c(s)` from `(p, θ)`, `hasDerivAt_hessian_metricPolarCalib` says
that `s ↦ ∂²_a r_{q(a)}(c s)|_{a=0}` has derivative `-|∇_z ∂_a F|²_G` at `t`. Here:

* `gz_da_polarFamily_ne_zero`: if `u = q'(0)` is not a multiple of the initial velocity `G p θ`,
  then `∇_z ∂_a F (c t, 0) ≠ 0` (Yi, Lemma 2.1, in the form used by Lemma 3.2: the endpoint
  covector at `z` moves when the base point moves off the geodesic).
* `hasDerivAt_hessian_metricPolarCalib_neg`: so the derivative is `< 0`.

The proof is the reversal identity `q b = x_{ρ b}(z, -η b)`, with `η b = ∇_z r_{q b}(z)` and
`ρ b = r_{q b}(z)`: if `η' 0 = 0`, differentiating gives `q' 0 = ρ' 0 • (-G p θ)`.
The radial case is a real exception: moving `q` along the geodesic does not move `η`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open EikonalHessian

variable {d : ℕ}

section Strict

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Reversal identity.** For `q b ∈ U`, `z ∈ U`, `z ≠ q b`, the base point `q b` is recovered by
running the geodesic from `z` with covector `-∇_z F (z, b)` for time `F (z, b)`. -/
lemma reverse_polarFamily {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {q : ℝ → Ed d}
    (hq : ContDiff ℝ 3 q) {z : Ed d} {b : ℝ} (hqb : q b ∈ U) (hz : z ∈ U) (hne : z ≠ q b) :
    (metricFlow hG hR (polarFamily hG hR U q (z, b))
      (z, -gz (polarFamily hG hR U q) (z, b))).1 = q b := by
  obtain ⟨ζ, hζ, hζe⟩ := (hU.bijOn (q b) hqb).surjOn ⟨hz, hne⟩
  have hgz := gz_polarFamily hG hR hU hq hqb hζ
  rw [hζe] at hgz
  have hρ : polarFamily hG hR U q (z, b) = metricNorm G (q b) ζ := by
    simp only [polarFamily]
    rw [← hζe]
    exact metricPolarCalib_metricExp hG hR hU hqb hζ
  rw [hgz, hρ]
  set N := metricNorm G (q b) ζ
  have hpair : (z, -metricEndCovector hG hR (q b) ζ) =
      velFlip (metricFlow hG hR N (q b, metricDir G (q b) ζ)) := by
    rw [← hζe]; rfl
  rw [hpair, metricFlow_reverse, sub_self, metricFlow_zero]
  rfl

/-- **Strictness (Yi, Lemma 2.1 as used in Lemma 3.2).** If `q'(0)` is not a multiple of the
initial velocity `G p θ` of the geodesic `c`, then `∇_z ∂_a F (c t, 0) ≠ 0`. -/
theorem gz_da_polarFamily_ne_zero {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {q : ℝ → Ed d} (hq : ContDiff ℝ 3 q) {p θ : Ed d} (hp : p ∈ U) (hq0 : q 0 = p)
    (hθ : metricHam G (p, θ) = 1 / 2) {t : ℝ} (ht : 0 < t)
    (htθ : t • θ ∈ metricPolarDomain hG hR p U)
    (hu : deriv q 0 ∉ Submodule.span ℝ {G p θ}) :
    gz (da (polarFamily hG hR U q)) ((metricFlow hG hR t (p, θ)).1, 0) ≠ 0 := by
  intro h0
  set F := polarFamily hG hR U q
  set z := (metricFlow hG hR t (p, θ)).1
  have hN := metricNorm_eq_one hθ
  have hD := metricDir_eq_self hθ
  have hct : metricExp hG hR p (t • θ) = z := by
    simp only [z]; rw [metricExp_smul hG hR p θ ht, hN, hD, mul_one]
  have hend : metricEndCovector hG hR p (t • θ) = (metricFlow hG hR t (p, θ)).2 := by
    rw [metricEndCovector, metricNorm_smul p θ ht.le, metricDir_smul hG p θ ht, hN, hD, mul_one]
  have hzU := (hU.bijOn p hp).mapsTo htθ
  rw [hct] at hzU
  have hqc : Continuous q := hq.continuous
  have hev : ∀ᶠ b in 𝓝 (0 : ℝ), q b ∈ U ∧ q b ≠ z := by
    have h1 : ∀ᶠ b in 𝓝 (0 : ℝ), q b ∈ U :=
      hqc.continuousAt.preimage_mem_nhds (by rw [hq0]; exact hU.isOpen.mem_nhds hp)
    have h2 : ∀ᶠ b in 𝓝 (0 : ℝ), q b ≠ z :=
      hqc.continuousAt.eventually_ne (by rw [hq0]; exact fun h => hzU.2 h.symm)
    exact h1.and h2
  have hq0U : q 0 ∈ U := by rw [hq0]; exact hp
  have hF3 : ContDiffAt ℝ 3 F (z, 0) :=
    contDiffAt_polarFamily hG hR hU hq hq0U hzU.1 (by rw [hq0]; exact hzU.2)
  -- values at `b = 0`
  have hgz0 : gz F (z, 0) = (metricFlow hG hR t (p, θ)).2 := by
    have h := gz_polarFamily hG hR hU hq hq0U (ζ := t • θ) (by rw [hq0]; exact htθ)
    simp only [hq0] at h
    rw [hct, hend] at h
    exact h
  have hρ0 : F (z, 0) = t := by
    simp only [F, polarFamily, hq0]
    rw [← hct, metricPolarCalib_metricExp hG hR hU hp htθ, metricNorm_smul p θ ht.le, hN,
      mul_one]
  -- the two curves `η b = ∇_z F (z, b)` and `ρ b = F (z, b)`
  have hη : HasDerivAt (fun b => gz F (z, b)) 0 0 := by
    have := hasDerivAt_gz (hF3.of_le (by norm_num))
    rwa [h0] at this
  have hFd : DifferentiableAt ℝ F (z, 0) := hF3.differentiableAt (by norm_num)
  have hρ : HasDerivAt (fun b => F (z, b)) (deriv (fun b => F (z, b)) 0) 0 := by
    have hl : HasDerivAt (fun b' : ℝ => ((z, b') : Ed d × ℝ)) ((0 : Ed d), (1 : ℝ)) 0 :=
      (hasDerivAt_const 0 z).prodMk (hasDerivAt_id 0)
    exact (HasFDerivAt.comp_hasDerivAt (l := F) (f := fun b' : ℝ => ((z, b') : Ed d × ℝ)) 0
      hFd.hasFDerivAt hl).differentiableAt.hasDerivAt
  set ρ' := deriv (fun b => F (z, b)) 0
  -- the reversed flow map `X (τ, ζ) = x_τ(z, ζ)`
  set X : ℝ × Ed d → Ed d := fun w => (metricFlow hG hR w.1 (z, w.2)).1
  have hXd : Differentiable ℝ X := by
    have h := (metricFlow_contDiff hG hR (d := d) 1).differentiable (by norm_num)
    have hin : Differentiable ℝ (fun w : ℝ × Ed d => (((z, w.2) : Phase d), w.1)) := by fun_prop
    exact (differentiable_fst.comp (h.comp hin))
  set w0 : ℝ × Ed d := (t, -(metricFlow hG hR t (p, θ)).2)
  have hcurve : HasDerivAt (fun b => ((F (z, b), -gz F (z, b)) : ℝ × Ed d)) (ρ', -0) 0 :=
    hρ.prodMk hη.neg
  have hcurve0 : ((F (z, 0), -gz F (z, 0)) : ℝ × Ed d) = w0 := by rw [hρ0, hgz0]
  have hcomp : HasDerivAt (fun b => X (F (z, b), -gz F (z, b))) (fderiv ℝ X w0 (ρ', -0)) 0 := by
    have hX := (hXd ((F (z, 0), -gz F (z, 0)))).hasFDerivAt
    have h := hX.comp_hasDerivAt (f := fun b => ((F (z, b), -gz F (z, b)) : ℝ × Ed d)) 0 hcurve
    rwa [hcurve0] at h
  -- `X (ρ b, -η b) = q b` near `0`
  have heq : (fun b => X (F (z, b), -gz F (z, b))) =ᶠ[𝓝 0] q :=
    hev.mono fun b hb => reverse_polarFamily hG hR hU hq hb.1 hzU.1 (Ne.symm hb.2)
  have hqd : deriv q 0 = fderiv ℝ X w0 (ρ', -0) :=
    (hcomp.congr_of_eventuallyEq heq.symm).deriv
  -- the `τ`-derivative of `X` at `w0` is the velocity `-G p θ`
  have hflip : metricFlow hG hR t (z, -(metricFlow hG hR t (p, θ)).2) = (p, -θ) := by
    have h := metricFlow_reverse hG hR t t (p, θ)
    rw [sub_self, metricFlow_zero] at h
    exact h
  have hband : metricHam G (z, -(metricFlow hG hR t (p, θ)).2) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    have h1 : metricHam G (z, -(metricFlow hG hR t (p, θ)).2) =
        metricHam G (metricFlow hG hR t (p, θ)) :=
      metricHam_velFlip G (metricFlow hG hR t (p, θ))
    rw [h1, metricFlow_ham, hθ]; norm_num
  have hball : ‖(metricFlow hG hR t (z, -(metricFlow hG hR t (p, θ)).2)).1‖ ≤ R := by
    rw [hflip]; simpa using hU.subset_ball hp
  have hvel := metricFlow_velocity hG hR hband hball
  rw [hflip] at hvel
  have hτ : HasDerivAt (fun τ => X (τ, -(metricFlow hG hR t (p, θ)).2))
      (fderiv ℝ X w0 (1, 0)) t := by
    have hl : HasDerivAt (fun τ : ℝ => ((τ, -(metricFlow hG hR t (p, θ)).2) : ℝ × Ed d))
        ((1 : ℝ), (0 : Ed d)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
    exact (hXd w0).hasFDerivAt.comp_hasDerivAt t hl
  have hX10 : fderiv ℝ X w0 (1, 0) = G p (-θ) := hτ.unique hvel
  have hsplit : ((ρ', -0) : ℝ × Ed d) = ρ' • ((1 : ℝ), (0 : Ed d)) := by
    ext <;> simp
  rw [hsplit, map_smul, hX10, map_neg] at hqd
  apply hu
  rw [hqd]
  exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))

/-- **Yi, Lemma 3.2, strict form.** Under the hypotheses of
`hasDerivAt_hessian_metricPolarCalib`, if `q'(0)` is not a multiple of `G p θ`, then
`s ↦ ∂²_a r_{q(a)}(c s)|_{a=0}` has a negative derivative at `t`. -/
theorem hasDerivAt_hessian_metricPolarCalib_neg {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {q : ℝ → Ed d} (hq : ContDiff ℝ 3 q) {p θ : Ed d} (hp : p ∈ U) (hq0 : q 0 = p)
    (hθ : metricHam G (p, θ) = 1 / 2) {t : ℝ} (ht : 0 < t)
    (htθ : t • θ ∈ metricPolarDomain hG hR p U)
    (hu : deriv q 0 ∉ Submodule.span ℝ {G p θ}) :
    ∃ D < 0, HasDerivAt
      (fun s => da (da (polarFamily hG hR U q)) ((metricFlow hG hR s (p, θ)).1, 0)) D t := by
  refine ⟨_, ?_, hasDerivAt_hessian_metricPolarCalib hG hR hU hq hp hq0 hθ ht htθ⟩
  exact hessian_deriv_neg (fun v hv => hG.pos _ v hv)
    (gz_da_polarFamily_ne_zero hG hR hU hq hp hq0 hθ ht htθ hu)

end Strict

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
