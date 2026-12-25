/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricDistanceHessian3D
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Yi's Lemma 3.1: the boundary Hessian of the distance at short range (BR3, rung 1c)

This file builds the chart near the diagonal: `Ψ(y, ξ) = (y, exp_y ξ)` is a local
diffeomorphism at `(p, 0)`, and off the diagonal the polar radius is `r_y(x) = N(y, ψ₂(y, x))` for
its local inverse `ψ`. Through it, `exists_bound_hessian_sub_metricPolarCalib` proves Yi's
Lemma 3.1:
`∂²_a r_{q(a)}(x(s))|_{a=0} = (|u|²_g − ⟨θ, u⟩²) / s + O(1)` as `s ↓ 0`, `u = q'(0)`, `g = G⁻¹`.
For a boundary geodesic `q` this is Yi's `Hess_{Σ,p} d(γ(s), ·)[u, u]`; `⟨θ, u⟩ = ξ(u)` for the
tangential part `ξ` of `θ`. The `O(1)` is for one fixed `(p, θ, q)`; Yi's local uniformity in
`(p, θ)` is not claimed here.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

section Diagonal

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

lemma contDiff_lowFlow_fst_joint (n : ℕ) :
    ContDiff ℝ n (fun q : Ed d × Ed d => (lowFlow hG hR 1 q).1) := by
  have h := hamFlow_contDiff (contDiff_lowHam hG) hR (isCoerciveOn_lowHam hG R) n
  exact contDiff_fst.comp (h.comp (contDiff_id.prodMk contDiff_const))

/-- **Uniform low-energy representation.** For `ρ < R` there is `δ > 0` with
`exp_y ξ = x_low(1; y, ξ)` whenever `‖y‖ < ρ` and `N(y, ξ) < δ`. -/
lemma exists_metricExp_eq_lowFlow {ρ : ℝ} (hρ : ρ < R) :
    ∃ δ > 0, ∀ y ξ : Ed d, ‖y‖ < ρ → metricNorm G y ξ < δ →
      metricExp hG hR y ξ = (lowFlow hG hR 1 (y, ξ)).1 := by
  obtain ⟨M, hM0, hM⟩ := exists_metricFlow_speed_bound hG hR
  set δ := min (1 / 2 : ℝ) ((R - ρ) / (M + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  refine ⟨δ, hδ, fun y ξ hy hξN => ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ; rw [metricExp_zero, lowFlow_zero_momentum]
  refine metricExp_eq_lowFlow hG hR hξ (hξN.le.trans (min_le_left _ _)) fun s hs => ?_
  have h := hM (y, metricDir G y ξ) s hs.1
  have hsδ : s ≤ δ := hs.2.trans hξN.le
  have hδ2 : δ * (M + 1) ≤ R - ρ := by
    have := min_le_right (1 / 2 : ℝ) ((R - ρ) / (M + 1))
    rwa [le_div_iff₀ (by linarith)] at this
  calc ‖(metricFlow hG hR s (y, metricDir G y ξ)).1‖
      = ‖((metricFlow hG hR s (y, metricDir G y ξ)).1 - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ ‖(metricFlow hG hR s (y, metricDir G y ξ)).1 - y‖ + ‖y‖ := norm_add_le _ _
    _ ≤ M * s + ‖y‖ := by gcongr
    _ ≤ R := by nlinarith

include hG in
lemma continuous_metricNorm_joint :
    Continuous (fun q : Ed d × Ed d => metricNorm G q.1 q.2) :=
  Real.continuous_sqrt.comp (contDiff_inner_cometric_joint hG).continuous

/-- `(y, ξ) ↦ exp_y ξ` is `C^n` at `(p, 0)`, `‖p‖ < R`. -/
lemma contDiffAt_metricExp_joint_zero {p : Ed d} (hp : ‖p‖ < R) (n : ℕ) :
    ContDiffAt ℝ n (fun q : Ed d × Ed d => metricExp hG hR q.1 q.2) (p, 0) := by
  obtain ⟨δ, hδ, hE⟩ := exists_metricExp_eq_lowFlow hG hR (ρ := (‖p‖ + R) / 2) (by linarith)
  refine (contDiff_lowFlow_fst_joint hG hR n).contDiffAt.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ q : Ed d × Ed d in 𝓝 (p, 0), ‖q.1‖ < (‖p‖ + R) / 2 :=
    (continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
      (by simp only [comp_apply]; linarith)
  have h2 : ∀ᶠ q : Ed d × Ed d in 𝓝 (p, 0), metricNorm G q.1 q.2 < δ :=
    (continuous_metricNorm_joint hG).continuousAt.eventually_lt continuousAt_const
      (by simpa using hδ)
  filter_upwards [h1, h2] with q hq1 hq2
  exact hE q.1 q.2 hq1 hq2

/-- **`DΨ(p, 0)` is invertible**: `DΨ(p, 0)(u, w) = (u, u + G p w)`. -/
lemma exists_equiv_hasFDerivAt_metricExpPair_zero {p : Ed d} (hp : ‖p‖ < R) :
    ∃ e : (Ed d × Ed d) ≃L[ℝ] (Ed d × Ed d),
      HasFDerivAt (metricExpPair hG hR) (e : (Ed d × Ed d) →L[ℝ] (Ed d × Ed d)) (p, 0) ∧
      ∀ u w, e (u, w) = (u, u + G p w) := by
  set E' := fderiv ℝ (fun q : Ed d × Ed d => metricExp hG hR q.1 q.2) (p, 0)
  have hE : HasFDerivAt (fun q : Ed d × Ed d => metricExp hG hR q.1 q.2) E' (p, 0) :=
    ((contDiffAt_metricExp_joint_zero hG hR hp 1).differentiableAt one_ne_zero).hasFDerivAt
  have hL : HasFDerivAt (metricExpPair hG hR)
      ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod E') (p, 0) := hasFDerivAt_fst.prodMk hE
  have hcomp := HasFDerivAt.comp (g := fun q : Ed d × Ed d => metricExp hG hR q.1 q.2)
    (f := fun v : Ed d => (p, v)) (0 : Ed d) hE (hasFDerivAt_prodMk_right p 0)
  have hB : G p = E'.comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)) := by
    rw [← fderiv_metricExp_zero hG hR hp]; exact hcomp.fderiv
  have hcomp2 := HasFDerivAt.comp (g := fun q : Ed d × Ed d => metricExp hG hR q.1 q.2)
    (f := fun y : Ed d => (y, (0 : Ed d))) p hE (hasFDerivAt_prodMk_left p 0)
  have hid : (fun q : Ed d × Ed d => metricExp hG hR q.1 q.2) ∘ (fun y : Ed d => (y, (0 : Ed d)))
      = id := by funext y; simp [metricExp_zero]
  have hA : E'.comp (ContinuousLinearMap.inl ℝ (Ed d) (Ed d)) =
      ContinuousLinearMap.id ℝ (Ed d) := by
    have h2 := hcomp2.fderiv
    rw [hid, fderiv_id] at h2
    exact h2.symm
  have hval : ∀ u w, E' (u, w) = u + G p w := by
    intro u w
    have h1 : E' (u, w) = E' (u, 0) + E' (0, w) := by rw [← map_add]; simp
    have h2 : E' (u, 0) = u := by
      have := congrArg (fun T : Ed d →L[ℝ] Ed d => T u) hA; simpa using this
    have h3 : E' (0, w) = G p w := by
      have := congrArg (fun T : Ed d →L[ℝ] Ed d => T w) hB; simpa using this.symm
    rw [h1, h2, h3]
  set L := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod E'
  have hLv : ∀ u w, L (u, w) = (u, u + G p w) := fun u w => by simp [L, hval]
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun ⟨u, w⟩ hw => ?_
    rw [hLv] at hw
    simp only [Prod.mk_eq_zero] at hw
    obtain ⟨rfl, h2⟩ := hw
    rw [zero_add] at h2
    have : w = 0 := injective_cometric hG p (by rw [h2, map_zero])
    rw [this]; rfl
  have hsurjL : Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : (Ed d × Ed d) →ₗ[ℝ] (Ed d × Ed d)))).1 hinj
  set e := (LinearEquiv.ofBijective (L : (Ed d × Ed d) →ₗ[ℝ] (Ed d × Ed d))
    ⟨hinj, hsurjL⟩).toContinuousLinearEquiv
  have he : (e : (Ed d × Ed d) →L[ℝ] (Ed d × Ed d)) = L := ContinuousLinearMap.ext fun w => rfl
  refine ⟨e, by rw [he]; exact hL, fun u w => ?_⟩
  change L (u, w) = _
  exact hLv u w

/-- **Chart at the diagonal.** On a simple `U ∋ p`, the local inverse `ψ` of `Ψ` at `(p, 0)` is
`C^n` at `(p, p)` with derivative `e⁻¹`, `e(u, w) = (u, u + G p w)`; near `(p, p)` it keeps the base
point, inverts `exp`, and off the diagonal gives the polar radius: `r_y(x) = N(y, ψ₂(y, x))`. -/
theorem exists_diagChart {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {p : Ed d} (hp : p ∈ U)
    (n : ℕ) (hn : n ≠ 0) :
    ∃ ψ : Ed d × Ed d → Ed d × Ed d, ContDiffAt ℝ n ψ (p, p) ∧ ψ (p, p) = (p, 0) ∧
      (∃ e : (Ed d × Ed d) ≃L[ℝ] (Ed d × Ed d),
        HasFDerivAt ψ (e.symm : (Ed d × Ed d) →L[ℝ] (Ed d × Ed d)) (p, p) ∧
        ∀ u w, e (u, w) = (u, u + G p w)) ∧
      (∀ᶠ y in 𝓝 (p, p), (ψ y).1 = y.1 ∧ metricExp hG hR (ψ y).1 (ψ y).2 = y.2 ∧
        (y.2 ≠ y.1 → metricPolarCalib hG hR U y.1 y.2 = metricNorm G y.1 (ψ y).2)) ∧
      ∀ᶠ x in 𝓝 (p, 0), ψ (metricExpPair hG hR x) = x := by
  have hpR := norm_lt_of_mem_open_subset hR hU.isOpen hU.subset_ball hp
  have hΨc : ContDiffAt ℝ n (metricExpPair hG hR) (p, 0) :=
    contDiffAt_fst.prodMk (contDiffAt_metricExp_joint_zero hG hR hpR n)
  obtain ⟨e, he, hev⟩ := exists_equiv_hasFDerivAt_metricExpPair_zero hG hR hpR
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have hs := hΨc.hasStrictFDerivAt he hn'
  have hΨ0 : metricExpPair hG hR (p, 0) = (p, p) := by simp [metricExpPair, metricExp_zero]
  set ψ := hΨc.localInverse he hn'
  have hψc : ContDiffAt ℝ n ψ (p, p) := hΨ0 ▸ hΨc.to_localInverse he hn'
  have hψq : ψ (p, p) = (p, 0) := hΨ0 ▸ hΨc.localInverse_apply_image he hn'
  have hψd : HasFDerivAt ψ (e.symm : (Ed d × Ed d) →L[ℝ] (Ed d × Ed d)) (p, p) :=
    hΨ0 ▸ hs.to_localInverse.hasFDerivAt
  have hright : ∀ᶠ y in 𝓝 (p, p), metricExpPair hG hR (ψ y) = y :=
    hΨ0 ▸ hs.eventually_right_inverse
  -- the tube on which the low-energy segment stays in `U`
  set ρ := (‖p‖ + R) / 2
  obtain ⟨δ, hδ, hE⟩ := exists_metricExp_eq_lowFlow hG hR (ρ := ρ) (by simp only [ρ]; linarith)
  set T : Set (Ed d × Ed d) := {q | ‖q.1‖ < ρ} ∩ {q | metricNorm G q.1 q.2 < δ} ∩
    {q | ∀ l ∈ Icc (0 : ℝ) 1, (lowFlow hG hR 1 (q.1, l • q.2)).1 ∈ U}
  have hT : IsOpen T := by
    refine ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_metricNorm_joint hG) continuous_const)).inter ?_
    have hc : Continuous fun z : (Ed d × Ed d) × ℝ => (lowFlow hG hR 1 (z.1.1, z.2 • z.1.2)).1 :=
      (contDiff_lowFlow_fst_joint hG hR 0).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.smul (continuous_snd.comp continuous_fst)))
    exact isOpen_setOf_forall_Icc hc hU.isOpen 0 1
  have hpT : (p, (0 : Ed d)) ∈ T := by
    refine ⟨⟨by simp only [mem_ofPred_eq, ρ]; linarith, by simpa using hδ⟩, fun l _ => ?_⟩
    simp only [smul_zero, lowFlow_zero_momentum]; exact hp
  have hmem : ∀ᶠ y in 𝓝 (p, p), ψ y ∈ T :=
    hψc.continuousAt.preimage_mem_nhds (by rw [hψq]; exact hT.mem_nhds hpT)
  have hleft : ∀ᶠ x in 𝓝 (p, 0), ψ (metricExpPair hG hR x) = x := hs.eventually_left_inverse
  refine ⟨ψ, hψc, hψq, ⟨e, hψd, hev⟩, ?_, hleft⟩
  filter_upwards [hright, hmem] with y hy hT'
  have h1 : (ψ y).1 = y.1 := by have := congrArg Prod.fst hy; exact this
  have h2 : metricExp hG hR (ψ y).1 (ψ y).2 = y.2 := by have := congrArg Prod.snd hy; exact this
  refine ⟨h1, h2, fun hne => ?_⟩
  obtain ⟨⟨hρ', hN'⟩, hseg⟩ := hT'
  set ξ := (ψ y).2
  have hξ : ξ ≠ 0 := by
    rintro h0
    apply hne
    rw [← h2, ← h1, h0, metricExp_zero]
  have hy1U : (ψ y).1 ∈ U := by
    have := hseg 0 ⟨le_rfl, zero_le_one⟩
    simpa [lowFlow_zero_momentum] using this
  have hD : ξ ∈ metricPolarDomain hG hR (ψ y).1 U := by
    refine ⟨hξ, fun s hs => ?_⟩
    have hNs : metricNorm G (ψ y).1 (s • ξ) < δ := by
      rw [metricNorm_smul _ _ hs.1.le]
      have hN0 : 0 ≤ metricNorm G (ψ y).1 ξ := Real.sqrt_nonneg _
      calc s * metricNorm G (ψ y).1 ξ ≤ 1 * metricNorm G (ψ y).1 ξ := by gcongr; exact hs.2
        _ < δ := by rw [one_mul]; exact hN'
    rw [hE _ _ hρ' hNs]
    exact hseg s ⟨hs.1.le, hs.2⟩
  rw [← h1, ← h2, metricPolarCalib, (hU.bijOn _ hy1U).injOn.leftInvOn_invFunOn hD]

end Diagonal

/-! ## Parameter derivatives as one-variable derivatives -/

section DaDeriv

open EikonalHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma da_eq_deriv {F : E × ℝ → ℝ} {z : E} {b : ℝ} (hF : DifferentiableAt ℝ F (z, b)) :
    da F (z, b) = deriv (fun b' => F (z, b')) b := by
  have hl : HasDerivAt (fun b' : ℝ => ((z, b') : E × ℝ)) ((0 : E), (1 : ℝ)) b :=
    (hasDerivAt_const b z).prodMk (hasDerivAt_id b)
  have h := HasFDerivAt.comp_hasDerivAt (l := F) (f := fun b' : ℝ => ((z, b') : E × ℝ)) b
    hF.hasFDerivAt hl
  exact h.deriv.symm

lemma da_da_eq_deriv {F : E × ℝ → ℝ} {z : E} {a : ℝ} (hF : ContDiffAt ℝ 2 F (z, a)) :
    da (da F) (z, a) = deriv (deriv fun b => F (z, b)) a := by
  have hev : ∀ᶠ b in 𝓝 a, DifferentiableAt ℝ F (z, b) := by
    have h1 := hF.eventually (by simp)
    have hc : Continuous fun b : ℝ => ((z, b) : E × ℝ) := by fun_prop
    exact (hc.continuousAt.eventually h1).mono fun b hb => hb.differentiableAt (by norm_num)
  have hFa : DifferentiableAt ℝ (da F) (z, a) :=
    (contDiffAt_da (n := 1) hF).differentiableAt one_ne_zero
  rw [da_eq_deriv hFa]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hev] with b hb using da_eq_deriv hb

/-- If `e = ½ f²` near `a` and `f` is `C²` at `a`, then `e'' = f'² + f f''` at `a`. -/
lemma deriv2_half_sq {e f : ℝ → ℝ} {a : ℝ} (hf : ContDiffAt ℝ 2 f a)
    (he : e =ᶠ[𝓝 a] fun b => 1 / 2 * f b ^ 2) :
    deriv (deriv e) a = deriv f a ^ 2 + f a * deriv (deriv f) a := by
  have hev : ∀ᶠ b in 𝓝 a, DifferentiableAt ℝ f b :=
    (hf.eventually (by simp)).mono fun b hb => hb.differentiableAt (by norm_num)
  have hde : deriv e =ᶠ[𝓝 a] fun b => f b * deriv f b := by
    filter_upwards [he.eventuallyEq_nhds, hev] with b hb hfb
    rw [hb.deriv_eq]
    have h : HasDerivAt (fun b => 1 / 2 * f b ^ 2)
        (1 / 2 * ((2 : ℕ) * f b ^ (2 - 1) * deriv f b)) b :=
      (hfb.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    rw [h.deriv]; push_cast; ring
  have hf1 : DifferentiableAt ℝ (deriv f) a := by
    have h1 : ContDiffAt ℝ 1 (deriv f) a := hf.derivWithin (by norm_num)
    exact h1.differentiableAt one_ne_zero
  rw [hde.deriv_eq]
  have h : HasDerivAt (fun b => f b * deriv f b)
      (deriv f a * deriv f a + f a * deriv (deriv f) a) a :=
    (hf.differentiableAt (by norm_num)).hasDerivAt.mul hf1.hasDerivAt
  rw [h.deriv]; ring

/-- Second derivative of `½⟪φ, M φ⟫` at a zero of `φ`: `⟪φ', M φ'⟫`. -/
lemma deriv2_half_quad_of_eq_zero {φ : ℝ → Ed d} {M : ℝ → Ed d →L[ℝ] Ed d} {a : ℝ}
    (hφ : ContDiffAt ℝ 2 φ a) (hM : ContDiffAt ℝ 2 M a) (h0 : φ a = 0) :
    deriv (deriv fun b => 1 / 2 * ⟪φ b, M b (φ b)⟫) a = ⟪deriv φ a, M a (deriv φ a)⟫ := by
  have hφe : ∀ᶠ b in 𝓝 a, DifferentiableAt ℝ φ b :=
    (hφ.eventually (by simp)).mono fun b hb => hb.differentiableAt (by norm_num)
  have hMe : ∀ᶠ b in 𝓝 a, DifferentiableAt ℝ M b :=
    (hM.eventually (by simp)).mono fun b hb => hb.differentiableAt (by norm_num)
  have hQ : ∀ b, DifferentiableAt ℝ φ b → DifferentiableAt ℝ M b →
      HasDerivAt (fun b => 1 / 2 * ⟪φ b, M b (φ b)⟫)
        (1 / 2 * (⟪deriv φ b, M b (φ b)⟫ + ⟪φ b, deriv M b (φ b) + M b (deriv φ b)⟫)) b := by
    intro b h1 h2
    refine HasDerivAt.congr_deriv
      ((h1.hasDerivAt.inner ℝ (h2.hasDerivAt.clm_apply h1.hasDerivAt)).const_mul (1 / 2 : ℝ)) ?_
    ring
  have hde : deriv (fun b => 1 / 2 * ⟪φ b, M b (φ b)⟫) =ᶠ[𝓝 a]
      fun b => 1 / 2 * (⟪deriv φ b, M b (φ b)⟫ + ⟪φ b, deriv M b (φ b) + M b (deriv φ b)⟫) := by
    filter_upwards [hφe, hMe] with b h1 h2 using (hQ b h1 h2).deriv
  rw [hde.deriv_eq]
  have hφ1 : DifferentiableAt ℝ (deriv φ) a :=
    (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hM1 : DifferentiableAt ℝ (deriv M) a :=
    (hM.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dφ := (hφ.differentiableAt (by norm_num)).hasDerivAt
  have dM := (hM.differentiableAt (by norm_num)).hasDerivAt
  have t1 := hφ1.hasDerivAt.inner ℝ (dM.clm_apply dφ)
  have t2 := dφ.inner ℝ ((hM1.hasDerivAt.clm_apply dφ).add (dM.clm_apply hφ1.hasDerivAt))
  have h : HasDerivAt (fun b => 1 / 2 * (⟪deriv φ b, M b (φ b)⟫ +
      ⟪φ b, deriv M b (φ b) + M b (deriv φ b)⟫)) _ a := (t1.add t2).const_mul (1 / 2 : ℝ)
  rw [h.deriv]
  simp only [h0, map_zero, inner_zero_left, inner_zero_right, add_zero, zero_add, Pi.add_apply]
  ring

end DaDeriv

/-! ## One-variable helpers -/

section Helpers

/-- First derivative of `½⟪φ, M φ⟫`. -/
lemma hasDerivAt_half_quad {φ : ℝ → Ed d} {M : ℝ → Ed d →L[ℝ] Ed d} {b : ℝ}
    (h1 : DifferentiableAt ℝ φ b) (h2 : DifferentiableAt ℝ M b) :
    HasDerivAt (fun b => 1 / 2 * ⟪φ b, M b (φ b)⟫)
      (1 / 2 * (⟪deriv φ b, M b (φ b)⟫ + ⟪φ b, deriv M b (φ b) + M b (deriv φ b)⟫)) b := by
  refine HasDerivAt.congr_deriv
    ((h1.hasDerivAt.inner ℝ (h2.hasDerivAt.clm_apply h1.hasDerivAt)).const_mul (1 / 2 : ℝ)) ?_
  ring

/-- The slice `b ↦ Φ (s, b)` has derivative `DΦ(s, b)(0, 1)`. -/
lemma hasDerivAt_slice_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × ℝ → E} {s b : ℝ} (hΦ : DifferentiableAt ℝ Φ (s, b)) :
    HasDerivAt (fun b' => Φ (s, b')) (fderiv ℝ Φ (s, b) (0, 1)) b := by
  have hl : HasDerivAt (fun b' : ℝ => ((s, b') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) b :=
    (hasDerivAt_const b s).prodMk (hasDerivAt_id b)
  exact HasFDerivAt.comp_hasDerivAt (l := Φ) (f := fun b' : ℝ => ((s, b') : ℝ × ℝ)) b
    hΦ.hasFDerivAt hl

/-- A function differentiable at `0` is Lipschitz at `0`: `|f s - f 0| ≤ K |s|` near `0`. -/
lemma exists_lip_at_zero {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) :
    ∃ K > 0, ∃ ε > 0, ∀ s : ℝ, |s| < ε → |f s - f 0| ≤ K * |s| := by
  obtain ⟨K, hK, hW⟩ := hf.hasDerivAt.isBigO_sub.exists_pos
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hW.bound
  refine ⟨K, hK, ε, hε, fun s hs => ?_⟩
  have := hb (y := s) (by simpa [Real.dist_eq] using hs)
  simpa [Real.norm_eq_abs] using this

end Helpers

/-! ## Yi's Lemma 3.1 -/

section Asymptotics

open EikonalHessian

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

set_option maxHeartbeats 1000000 in
-- one long assembly proof; it times out at the default 200000
/-- **Yi, Lemma 3.1, for the distance function.** Let `q` be a `C³` curve of base points with
`q 0 = p ∈ U`, `u = q'(0)`, and `x(s)` the unit geodesic from `(p, θ)`. Then for small `s > 0`
`∂²_a r_{q(a)}(x(s))|_{a=0} = (|u|²_g − ⟨θ, u⟩²) / s + O(1)`, with `g = G⁻¹`. -/
theorem exists_bound_hessian_sub_metricPolarCalib {U : Set (Ed d)}
    (hU : IsMetricSimpleOn hG hR U) {q : ℝ → Ed d} (hq : ContDiff ℝ 3 q) {p θ : Ed d}
    (hp : p ∈ U) (hq0 : q 0 = p) (hθ : metricHam G (p, θ) = 1 / 2) :
    ∃ ε > 0, ∃ C : ℝ, ∀ s ∈ Ioo (0 : ℝ) ε,
      |da (da (polarFamily hG hR U q)) ((metricFlow hG hR s (p, θ)).1, 0) -
        (⟪(cometricEquiv hG p).symm (deriv q 0), deriv q 0⟫ - ⟪θ, deriv q 0⟫ ^ 2) / s| ≤ C := by
  set u := deriv q 0 with hu
  set c : ℝ → Ed d := fun s => (metricFlow hG hR s (p, θ)).1 with hcdef
  obtain ⟨ψ, hψc, hψp, ⟨e, hψd, hev⟩, hchart, hleft⟩ := exists_diagChart hG hR hU hp 3 (by norm_num)
  -- the geodesic and the base curve
  have hcC : ContDiff ℝ 3 c :=
    (contDiff_metricFlow_fst hG hR 3).comp (contDiff_const.prodMk contDiff_id)
  have hc0 : c 0 = p := by simp [hcdef, metricFlow_zero]
  have hθ0 : θ ≠ 0 := by
    rintro rfl; simp [metricHam] at hθ
  have hN := metricNorm_eq_one hθ
  have hD := metricDir_eq_self hθ
  have hcs : ∀ s : ℝ, 0 < s → metricExpPair hG hR (p, s • θ) = (p, c s) := by
    intro s hs
    simp only [metricExpPair, hcdef]
    rw [metricExp_smul hG hR p θ hs, hN, hD, mul_one]
  -- the chart map `Φ(s, b) = ψ₂(q b, c s)`
  set κ : ℝ × ℝ → Ed d × Ed d := fun w => (q w.2, c w.1) with hκ
  have hκC : ContDiff ℝ 3 κ := (hq.comp contDiff_snd).prodMk (hcC.comp contDiff_fst)
  have hκ0 : κ (0, 0) = (p, p) := by simp [hκ, hq0, hc0]
  set Φ : ℝ × ℝ → Ed d := fun w => (ψ (κ w)).2 with hΦdef
  have hΦC : ContDiffAt ℝ 3 Φ (0, 0) := by
    have h1 : ContDiffAt ℝ 3 ψ (κ (0, 0)) := by rw [hκ0]; exact hψc
    exact contDiffAt_snd.comp _ (h1.comp _ hκC.contDiffAt)
  have hΦ0 : Φ (0, 0) = 0 := by simp only [hΦdef]; rw [hκ0, hψp]
  -- `w0 = ∂_b Φ(0, 0)`, with `G p w0 = -u`
  set w0 : Ed d := (e.symm (u, 0)).2 with hw0
  have hw0G : G p w0 = -u := by
    have h := hev (e.symm (u, 0)).1 (e.symm (u, 0)).2
    rw [Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [← h1] at h2
    exact (neg_eq_of_add_eq_zero_right h2.symm).symm
  have hφd : HasDerivAt (fun b => Φ (0, b)) w0 0 := by
    have hl : HasDerivAt (fun b => κ (0, b)) (u, 0) 0 := by
      simp only [hκ]
      exact (hq.differentiable (by norm_num) 0).hasDerivAt.prodMk (hasDerivAt_const 0 (c 0))
    have h1 : HasFDerivAt ψ (e.symm : (Ed d × Ed d) →L[ℝ] (Ed d × Ed d)) (κ (0, 0)) := by
      rw [hκ0]; exact hψd
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := ψ (κ (0, 0)))).comp_hasDerivAt 0
      (h1.comp_hasDerivAt 0 hl)
    exact h2
  -- `M b = G (q b)` and the energy `E2(s, b) = ½⟪Φ, M Φ⟫`
  set M : ℝ → Ed d →L[ℝ] Ed d := fun b => G (q b) with hMdef
  have hMC : ContDiff ℝ 3 M := (hG.smooth.of_le (WithTop.coe_le_coe.2 le_top)).comp hq
  have hM0 : M 0 = G p := by simp only [hMdef, hq0]
  set E2 : ℝ × ℝ → ℝ := fun w => 1 / 2 * ⟪Φ w, M w.2 (Φ w)⟫ with hE2def
  have hE2C : ContDiffAt ℝ 3 E2 (0, 0) :=
    contDiffAt_const.mul (hΦC.inner ℝ ((hMC.comp contDiff_snd).contDiffAt.clm_apply hΦC))
  -- `A(s) = ∂²_b E2(s, 0)`: differentiable at `0`, `A 0 = |u|²_g`
  set A : ℝ → ℝ := fun s => da (da E2) (s, 0) with hAdef
  have hAd : DifferentiableAt ℝ A 0 := by
    have h1 : ContDiffAt ℝ 1 (da (da E2)) (0, 0) :=
      contDiffAt_da (n := 1) (contDiffAt_da (n := 2) hE2C)
    exact (h1.differentiableAt one_ne_zero).comp (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) (0 : ℝ)
      (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))
  have hφC : ContDiffAt ℝ 2 (fun b => Φ (0, b)) 0 :=
    (hΦC.of_le (by norm_num)).comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  have hA0 : A 0 = ⟪w0, G p w0⟫ := by
    have h : A 0 = deriv (deriv fun b => E2 (0, b)) 0 := da_da_eq_deriv (hE2C.of_le (by norm_num))
    have h2 := deriv2_half_quad_of_eq_zero hφC ((hMC.of_le (by norm_num)).contDiffAt) hΦ0
    rw [hφd.deriv, hM0] at h2
    exact h.trans h2
  have hgu : (cometricEquiv hG p).symm u = -w0 := by
    rw [ContinuousLinearEquiv.symm_apply_eq, map_neg]
    change u = -((cometricEquiv hG p : Ed d →L[ℝ] Ed d) w0)
    rw [coe_cometricEquiv, hw0G, neg_neg]
  have hA0' : A 0 = ⟪(cometricEquiv hG p).symm u, u⟫ := by
    rw [hA0, hgu, hw0G, inner_neg_left, inner_neg_right]
  -- `β(s) = ∂_b f_s(0)`, written through `Φ_b(s, 0)`: differentiable at `0`, `β 0 = -⟨θ, u⟩`
  set Φb : ℝ → Ed d := fun s => fderiv ℝ Φ (s, 0) (0, 1) with hΦbdef
  set β : ℝ → ℝ := fun s => ⟪Φb s, G p θ⟫ + 1 / 2 * s * ⟪θ, deriv M 0 θ⟫ with hβdef
  have hΦbd : DifferentiableAt ℝ Φb 0 := by
    have h1 : ContDiffAt ℝ 2 (fderiv ℝ Φ) (0, 0) := hΦC.fderiv_right (m := 2) (by norm_num)
    have h2 := (h1.differentiableAt (by norm_num)).comp (f := fun s : ℝ => ((s, 0) : ℝ × ℝ))
      (0 : ℝ) (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))
    exact h2.clm_apply (differentiableAt_const _)
  have hβd : DifferentiableAt ℝ β 0 :=
    (hΦbd.inner ℝ (differentiableAt_const _)).add
      (((differentiableAt_const (1 / 2 : ℝ)).mul differentiableAt_id).mul
        (differentiableAt_const _))
  have hΦb0 : Φb 0 = w0 :=
    (hasDerivAt_slice_snd (hΦC.differentiableAt (by norm_num))).unique hφd
  have hβ0 : β 0 = -⟪θ, u⟫ := by
    simp only [hβdef, hΦb0, mul_zero, zero_mul, add_zero]
    rw [← hG.symm, hw0G, inner_neg_left, real_inner_comm]
  -- eventual facts in `s` near `0`
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hchart
  have htc : Tendsto c (𝓝 0) (𝓝 p) := by
    have := hcC.continuous.tendsto 0; rwa [hc0] at this
  have hts : Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  have htθ : Tendsto (fun s : ℝ => ((p, s • θ) : Ed d × Ed d)) (𝓝 0) (𝓝 (p, 0)) := by
    have := (continuous_const.prodMk (continuous_id.smul continuous_const)).tendsto (0 : ℝ)
      (f := fun s : ℝ => ((p, s • θ) : Ed d × Ed d))
    simpa using this
  have S1 := htθ.eventually hleft
  have S2 := htc.eventually (Metric.ball_mem_nhds p hr)
  have S3 := htc.eventually (hU.isOpen.mem_nhds hp)
  have S4 := hts.eventually (hE2C.eventually (by simp))
  have S5 := hts.eventually ((hΦC.eventually (by simp)).mono fun w hw =>
    hw.differentiableAt (by norm_num))
  obtain ⟨ε1, hε1, hall⟩ := Metric.eventually_nhds_iff.1 (S1.and (S2.and (S3.and (S4.and S5))))
  obtain ⟨KA, hKA, εA, hεA, hAl⟩ := exists_lip_at_zero hAd
  obtain ⟨Kβ, hKβ, εβ, hεβ, hβl⟩ := exists_lip_at_zero hβd
  refine ⟨min ε1 (min εA εβ), lt_min hε1 (lt_min hεA hεβ),
    KA + Kβ * (2 * |β 0| + Kβ * εβ), fun s hs => ?_⟩
  obtain ⟨hs0, hsε⟩ := hs
  have hsabs : |s| = s := abs_of_pos hs0
  have hs1 : dist s 0 < ε1 := by
    rw [Real.dist_eq, sub_zero, hsabs]; exact lt_of_lt_of_le hsε (min_le_left _ _)
  have hsA : |s| < εA := by
    rw [hsabs]; exact lt_of_lt_of_le hsε ((min_le_right _ _).trans (min_le_left _ _))
  have hsB : |s| < εβ := by
    rw [hsabs]; exact lt_of_lt_of_le hsε ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hL, hcr, hcU, hE2s, hΦs⟩ := hall hs1
  have hcr' : dist (c s) p < r := hcr
  -- `Φ(s, 0) = s θ` and `c s ≠ p`
  have hΦs0 : Φ (s, 0) = s • θ := by
    have h := hL
    rw [hcs s hs0] at h
    change (ψ (q 0, c s)).2 = s • θ
    rw [hq0, h]
  have hcp : c s ≠ p := by
    intro hcp
    have h := hL
    rw [hcs s hs0, hcp, hψp] at h
    have h2 := congrArg Prod.snd h
    simp only at h2
    exact hθ0 ((smul_eq_zero.1 h2.symm).resolve_left hs0.ne')
  -- `f_s(b) = r_{q b}(c s)`
  have hF3 := contDiffAt_polarFamily hG hR hU hq (z := c s) (a := 0) (by rw [hq0]; exact hp) hcU
    (by rw [hq0]; exact hcp)
  set f : ℝ → ℝ := fun b => polarFamily hG hR U q (c s, b) with hfdef
  have hf2 : ContDiffAt ℝ 2 f 0 :=
    (hF3.of_le (by norm_num)).comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  have hda : da (da (polarFamily hG hR U q)) (c s, 0) = deriv (deriv f) 0 :=
    da_da_eq_deriv (hF3.of_le (by norm_num))
  have hqb : ∀ᶠ b in 𝓝 (0 : ℝ), dist (q b) p < r ∧ q b ≠ c s := by
    have ht := hq.continuous.tendsto 0
    rw [hq0] at ht
    exact (ht.eventually (Metric.ball_mem_nhds p hr)).and (ht.eventually_ne (Ne.symm hcp))
  have hfe : ∀ᶠ b in 𝓝 (0 : ℝ), f b = metricNorm G (q b) (Φ (s, b)) := by
    filter_upwards [hqb] with b hb
    have hy : dist ((q b, c s) : Ed d × Ed d) (p, p) < r := by
      rw [Prod.dist_eq]; exact max_lt hb.1 hcr'
    exact (hball hy).2.2 (Ne.symm hb.2)
  have hee : (fun b => E2 (s, b)) =ᶠ[𝓝 0] fun b => 1 / 2 * f b ^ 2 := by
    filter_upwards [hfe] with b hb
    rw [hb, metricNorm_sq hG]
  have hf0 : f 0 = s := by
    rw [hfe.self_of_nhds, hq0, hΦs0, metricNorm_smul p θ hs0.le, hN, mul_one]
  have hAs : A s = deriv f 0 ^ 2 + f 0 * deriv (deriv f) 0 := by
    have h1 : A s = deriv (deriv fun b => E2 (s, b)) 0 := da_da_eq_deriv (hE2s.of_le (by norm_num))
    rw [h1]; exact deriv2_half_sq hf2 hee
  have hd1 : deriv (fun b => E2 (s, b)) 0 = f 0 * deriv f 0 := by
    rw [hee.deriv_eq]
    have h : HasDerivAt (fun b => 1 / 2 * f b ^ 2)
        (1 / 2 * ((2 : ℕ) * f 0 ^ (2 - 1) * deriv f 0)) 0 :=
      ((hf2.differentiableAt (by norm_num)).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    rw [h.deriv]; push_cast; ring
  have hd2 : deriv (fun b => E2 (s, b)) 0 = s * β s := by
    have hsl := hasDerivAt_slice_snd hΦs
    have h := hasDerivAt_half_quad hsl.differentiableAt ((hMC.differentiable (by norm_num)) 0)
    have hsym : ⟪θ, G p (Φb s)⟫ = ⟪Φb s, G p θ⟫ := by rw [← hG.symm, real_inner_comm]
    have he : (fun b => E2 (s, b)) = fun b => 1 / 2 * ⟪Φ (s, b), M b (Φ (s, b))⟫ := rfl
    rw [he, h.deriv, hsl.deriv, hΦs0, hM0]
    have hsym' : ⟪θ, G p (fderiv ℝ Φ (s, 0) (0, 1))⟫ = ⟪fderiv ℝ Φ (s, 0) (0, 1), G p θ⟫ :=
      hsym
    simp only [hβdef, hΦbdef, ContinuousLinearMap.map_smul, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsym']
    ring
  have hfd : deriv f 0 = β s := by
    have h := hd1.symm.trans hd2
    rw [hf0] at h
    exact mul_left_cancel₀ hs0.ne' h
  have hFaa : da (da (polarFamily hG hR U q)) (c s, 0) = (A s - β s ^ 2) / s := by
    rw [hda, eq_div_iff hs0.ne', hAs, hfd, hf0]; ring
  have hθu : ⟪θ, u⟫ ^ 2 = β 0 ^ 2 := by rw [hβ0]; ring
  rw [hFaa, ← hA0', hθu, div_sub_div_same, abs_div, hsabs, div_le_iff₀ hs0]
  have hAl' := hAl s hsA
  have hβl' := hβl s hsB
  rw [hsabs] at hAl' hβl'
  have hbs : |β s + β 0| ≤ 2 * |β 0| + Kβ * εβ := by
    have h1 : |β s + β 0| ≤ |β s - β 0| + 2 * |β 0| := by
      have := abs_add_le (β s - β 0) (2 * β 0)
      rw [abs_mul, abs_two] at this
      convert this using 2; ring
    have h2 : Kβ * s ≤ Kβ * εβ := by
      gcongr; rw [← hsabs]; exact hsB.le
    linarith
  have hnum : |A s - β s ^ 2 - (A 0 - β 0 ^ 2)| ≤ |A s - A 0| + |β s - β 0| * |β s + β 0| := by
    rw [← abs_mul]
    have h := abs_sub (A s - A 0) ((β s - β 0) * (β s + β 0))
    convert h using 2; ring
  have hprod : |β s - β 0| * |β s + β 0| ≤ Kβ * s * (2 * |β 0| + Kβ * εβ) :=
    mul_le_mul hβl' hbs (abs_nonneg _) (by positivity)
  nlinarith

end Asymptotics

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
