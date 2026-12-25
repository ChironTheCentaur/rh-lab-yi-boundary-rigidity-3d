/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFlatBallWitness3D
public import MathlibExt.Analysis.Scattering.MetricFlowConjugate3D

/-!
# Yi's Theorem 1 with two different metrics: the flat ball and a twisted copy

`yi_theorem1_main_flat_ball` (`YiFlatBallWitness3D`) applies `yi_theorem1_main` with
`G₁ = G₂ = I`. Here `G₁ = I` and `G₂ = DΦ⁻¹ DΦ⁻ᵀ`, the cometric of `Φ^* δ` for the shear
`Φ(x) = x + s₀ χ(x) e₀` (`χ` a bump, `1` on `B(0, 1/4)`, support `B(0, 1/2)`,
`s₀ = 1 / (2 (M + 1))` with `‖Dχ‖ ≤ M`). `G₂ ≠ G₁` at some point (`twCometric_ne_flat`), and every
hypothesis of `yi_theorem1_main` is proved for the pair on `U = B(0, 3/2)`, `M = B̄(0, 1)`,
`h = 1 - ‖x‖²`, `p₀ = e₀`; the theorem is then applied (`yi_theorem1_main_twist_ball`).

By the theorem the two metrics are isometric (here by `Φ` itself), so this is a consistency
witness for Yi's theorem under Yi's condition with two metrics that really differ, not a new case.

* `Φ` is a bijection of `ℝ³` (Banach fixed point) with a `2`-Lipschitz inverse `Ψ`, equal to the
  identity off `B(0, 1/2)`; it preserves every ball `B(0, ρ)`, `ρ ≥ 1/2`.
* The `G₂` geodesics are `Ψ` of straight lines (`MetricFlowConjugate3D`), so `exp_p ξ =
  Ψ(Φ p + DΦ(p)⁻ᵀ ξ)`, `d₂(p, y) = ‖Φ y - Φ p‖`, and `U` is `G₂`-simple and `M` is `G₂`-convex.
* Near `∂M` everything is flat; Yi's condition (ii) for `(x, y)` is the flat one for `(x, Φ y)`.

The shear and its cometric follow `FlatCubeRigidityWitness3D` (atlas-lean draft PR #1300), with
`r = 1` and a fixed `s₀`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal ContDiff
open ContinuousLinearMap (adjoint)
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Calculus.DefiningFunction
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiFlatBall

namespace YiTwistBall

local notation "E3" => Ed 3

-- instance shortcuts for the operator space (otherwise elaboration times out)
noncomputable local instance instNACGEnd3 : NormedAddCommGroup (E3 →L[ℝ] E3) := inferInstance
noncomputable local instance instNSEnd3 : NormedSpace ℝ (E3 →L[ℝ] E3) := inferInstance
noncomputable local instance instNREnd3 : NormedRing (E3 →L[ℝ] E3) := inferInstance
noncomputable local instance instNAEnd3 : NormedAlgebra ℝ (E3 →L[ℝ] E3) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
-- the geometric-series instance search on the operator ring exceeds the default budget
noncomputable local instance instHSGEnd3 : HasSummableGeomSeries (E3 →L[ℝ] E3) := inferInstance

/-! ## The shear `Φ(x) = x + s₀ χ(x) e₀` -/

/-- The bump `χ`: `1` on `closedBall 0 (1/4)`, support `ball 0 (1/2)`. -/
noncomputable def bump : ContDiffBump (0 : E3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The shear direction `e₀`. -/
noncomputable abbrev e0 : E3 := EuclideanSpace.single 0 1

lemma exists_bound_fderiv_bump : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ bump x‖ ≤ M := by
  obtain ⟨C, hC⟩ :=
    ((bump.contDiff (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (bump.hasCompactSupport.fderiv ℝ)
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

/-- A bound `M` for `‖Dχ‖`. -/
noncomputable def Mb : ℝ := exists_bound_fderiv_bump.choose

lemma Mb_nonneg : 0 ≤ Mb := exists_bound_fderiv_bump.choose_spec.1

lemma norm_fderiv_bump_le (x : E3) : ‖fderiv ℝ bump x‖ ≤ Mb :=
  exists_bound_fderiv_bump.choose_spec.2 x

/-- The shear amplitude `s₀ = 1 / (2 (M + 1))`. -/
noncomputable def s0 : ℝ := 1 / (2 * (Mb + 1))

lemma s0_pos : 0 < s0 := by
  have := Mb_nonneg; unfold s0; positivity

lemma s0_mul_le : s0 * Mb ≤ 1 / 2 := by
  have h := Mb_nonneg
  unfold s0
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

/-- The shear `Φ(x) = x + s₀ χ(x) e₀`. -/
noncomputable def tw (x : E3) : E3 := x + (s0 * bump x) • e0

/-- Its derivative `DΦ(x) = id + (s₀ Dχ(x)) ⊗ e₀`. -/
noncomputable def twD (x : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 + (s0 • fderiv ℝ bump x).smulRight e0

lemma hasFDerivAt_tw (x : E3) : HasFDerivAt tw (twD x) x :=
  (hasFDerivAt_id x).add
    (((bump.contDiff (n := 1)).differentiable one_ne_zero x).hasFDerivAt.const_mul s0
      |>.smul_const e0)

lemma fderiv_tw (x : E3) : fderiv ℝ tw x = twD x := (hasFDerivAt_tw x).fderiv

lemma contDiff_tw : ContDiff ℝ ∞ tw :=
  contDiff_id.add ((contDiff_const.mul bump.contDiff).smul contDiff_const)

lemma contDiff_twD : ContDiff ℝ ∞ twD := by
  have h : ContDiff ℝ ∞ (fun x => s0 • fderiv ℝ bump x) :=
    ((bump.contDiff (n := ⊤)).fderiv_right (m := ∞) (by simp)).const_smul s0
  exact contDiff_const.add (h.smulRight contDiff_const)

lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

lemma norm_twD_sub_id_le (x : E3) : ‖twD x - ContinuousLinearMap.id ℝ E3‖ ≤ 1 / 2 := by
  simp only [twD, add_sub_cancel_left, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
    norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos s0_pos]
  exact (mul_le_mul_of_nonneg_left (norm_fderiv_bump_le x) s0_pos.le).trans s0_mul_le

lemma twD_of_not_mem {x : E3} (hx : x ∉ closedBall (0 : E3) (1 / 2)) :
    twD x = ContinuousLinearMap.id ℝ E3 := by
  have h : x ∉ tsupport bump := by rw [bump.tsupport_eq]; exact hx
  simp [twD, fderiv_of_notMem_tsupport ℝ h]

lemma tw_of_not_mem {x : E3} (hx : x ∉ ball (0 : E3) (1 / 2)) : tw x = x := by
  have h : bump x = 0 := Function.notMem_support.1 (by rw [bump.support_eq]; exact hx)
  simp [tw, h]

/-- `χ` is `M`-Lipschitz. -/
lemma norm_bump_sub_le (x y : E3) : ‖bump x - bump y‖ ≤ Mb * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (bump.contDiff (n := 1)).differentiable one_ne_zero z)
    (fun z _ => norm_fderiv_bump_le z) (mem_univ y) (mem_univ x)

lemma norm_tw_perturb_le (x y : E3) :
    ‖(s0 * bump x) • e0 - (s0 * bump y) • e0‖ ≤ 1 / 2 * ‖x - y‖ := by
  rw [← sub_smul, norm_smul, norm_e0, mul_one, ← mul_sub, norm_mul, Real.norm_of_nonneg s0_pos.le]
  calc s0 * ‖bump x - bump y‖ ≤ s0 * (Mb * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (norm_bump_sub_le x y) s0_pos.le
    _ = (s0 * Mb) * ‖x - y‖ := by ring
    _ ≤ 1 / 2 * ‖x - y‖ := mul_le_mul_of_nonneg_right s0_mul_le (norm_nonneg _)

/-- `‖x - y‖ ≤ 2 ‖Φ x - Φ y‖`. -/
lemma norm_sub_le_two_mul (x y : E3) : ‖x - y‖ ≤ 2 * ‖tw x - tw y‖ := by
  have h := norm_tw_perturb_le x y
  have he : x - y = (tw x - tw y) - ((s0 * bump x) • e0 - (s0 * bump y) • e0) := by
    simp only [tw]; abel
  have := norm_sub_le (tw x - tw y) ((s0 * bump x) • e0 - (s0 * bump y) • e0)
  rw [← he] at this
  linarith

lemma tw_injective : Injective tw := fun x y h => by
  have := norm_sub_le_two_mul x y
  rw [h, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma tw_surjective : Surjective tw := by
  intro y
  set T : E3 → E3 := fun x => y - (s0 * bump x) • e0
  have hL : LipschitzWith (1 / 2 : ℝ≥0) T := LipschitzWith.of_dist_le_mul fun x x' => by
    rw [dist_eq_norm, dist_eq_norm]
    have : T x - T x' = -((s0 * bump x) • e0 - (s0 * bump x') • e0) := by simp only [T]; abel
    rw [this, norm_neg]
    simpa using norm_tw_perturb_le x x'
  have hC : ContractingWith (1 / 2 : ℝ≥0) T := ⟨by norm_num, hL⟩
  set z := ContractingWith.fixedPoint T hC
  refine ⟨z, ?_⟩
  have hfix' : y - (s0 * bump z) • e0 = z := ContractingWith.fixedPoint_isFixedPt (f := T) hC
  calc tw z = (y - (s0 * bump z) • e0) + (s0 * bump z) • e0 := by rw [hfix']; rfl
    _ = y := sub_add_cancel _ _

/-- The inverse `Ψ = Φ⁻¹`. -/
noncomputable def twInv : E3 → E3 := Function.invFun tw

lemma tw_twInv (y : E3) : tw (twInv y) = y := Function.invFun_eq (tw_surjective y)

lemma twInv_tw (x : E3) : twInv (tw x) = x := tw_injective (tw_twInv _)

lemma continuous_twInv : Continuous twInv := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun y y' => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  have := norm_sub_le_two_mul (twInv y) (twInv y')
  rw [tw_twInv, tw_twInv] at this
  simpa using this

/-- `Φ` maps `B(0, 1/2)` into itself (it fixes every point outside and is injective). -/
lemma tw_mem_ball_half {x : E3} (hx : x ∈ ball (0 : E3) (1 / 2)) :
    tw x ∈ ball (0 : E3) (1 / 2) := by
  by_contra h
  have := tw_injective (tw_of_not_mem h)
  exact h (by rw [this]; exact hx)

lemma norm_tw_lt_iff {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) (x : E3) : ‖tw x‖ < ρ ↔ ‖x‖ < ρ := by
  by_cases hx : x ∈ ball (0 : E3) (1 / 2)
  · have h1 := mem_ball_zero_iff.1 hx
    have h2 := mem_ball_zero_iff.1 (tw_mem_ball_half hx)
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · rw [tw_of_not_mem hx]

lemma norm_tw_le_iff {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) (x : E3) : ‖tw x‖ ≤ ρ ↔ ‖x‖ ≤ ρ := by
  by_cases hx : x ∈ ball (0 : E3) (1 / 2)
  · have h1 := mem_ball_zero_iff.1 hx
    have h2 := mem_ball_zero_iff.1 (tw_mem_ball_half hx)
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · rw [tw_of_not_mem hx]

lemma norm_twInv_lt_iff {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) (y : E3) : ‖twInv y‖ < ρ ↔ ‖y‖ < ρ := by
  conv_rhs => rw [← tw_twInv y]
  exact (norm_tw_lt_iff hρ _).symm

lemma norm_twInv_le_iff {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) (y : E3) : ‖twInv y‖ ≤ ρ ↔ ‖y‖ ≤ ρ := by
  conv_rhs => rw [← tw_twInv y]
  exact (norm_tw_le_iff hρ _).symm

/-! ## The cometric `G₂ = DΦ⁻¹ DΦ⁻ᵀ` -/

lemma isUnit_twD (x : E3) : IsUnit (twD x) := by
  have h : ‖(1 : E3 →L[ℝ] E3) - twD x‖ < 1 := by
    rw [norm_sub_rev, ContinuousLinearMap.one_def]
    exact (norm_twD_sub_id_le x).trans_lt (by norm_num)
  have hu := (Units.oneSub _ h).isUnit
  simpa only [Units.val_oneSub, sub_sub_cancel] using hu

/-- `DΦ(x)⁻¹`. -/
noncomputable def twDinv (x : E3) : E3 →L[ℝ] E3 := Ring.inverse (twD x)

lemma twDinv_comp_fderiv (x : E3) :
    twDinv x ∘L fderiv ℝ tw x = ContinuousLinearMap.id ℝ E3 := by
  rw [fderiv_tw]; exact Ring.inverse_mul_cancel _ (isUnit_twD x)

lemma fderiv_comp_twDinv (x : E3) :
    fderiv ℝ tw x ∘L twDinv x = ContinuousLinearMap.id ℝ E3 := by
  rw [fderiv_tw]; exact Ring.mul_inverse_cancel _ (isUnit_twD x)

lemma twDinv_of_not_mem {x : E3} (hx : x ∉ closedBall (0 : E3) (1 / 2)) :
    twDinv x = ContinuousLinearMap.id ℝ E3 := by
  rw [twDinv, twD_of_not_mem hx, ← ContinuousLinearMap.one_def, Ring.inverse_one]

/-- The twisted cometric `G₂(x) = DΦ(x)⁻¹ DΦ(x)⁻ᵀ`, the inverse of `Φ^* δ`. -/
noncomputable def twCometric (x : E3) : E3 →L[ℝ] E3 := twDinv x ∘L adjoint (twDinv x)

lemma contDiff_twDinv : ContDiff ℝ ∞ twDinv := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have hu := isUnit_twD x
  have h : ContDiffAt ℝ ∞ (Ring.inverse : (E3 →L[ℝ] E3) → (E3 →L[ℝ] E3)) (twD x) := by
    have h' := contDiffAt_ringInverse ℝ (n := ∞) hu.unit
    rwa [IsUnit.unit_spec] at h'
  exact h.comp x contDiff_twD.contDiffAt

theorem isCometric_tw : IsCometric twCometric where
  smooth := contDiff_twDinv.clm_comp (isBoundedLinearMap_adjoint_Ed.contDiff.comp contDiff_twDinv)
  symm x u w := by
    simp only [twCometric, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  pos x u hu := by
    simp only [twCometric, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    refine pow_pos (norm_pos_iff.2 fun h0 => hu ?_) 2
    rw [← adj_D_adj_Dinv twDinv_comp_fderiv x u, h0, map_zero]

lemma twCometric_of_not_mem {x : E3} (hx : x ∉ closedBall (0 : E3) (1 / 2)) :
    twCometric x = ContinuousLinearMap.id ℝ E3 := by
  rw [twCometric, twDinv_of_not_mem hx, ContinuousLinearMap.adjoint_id]
  rfl

/-- The conjugated straight-line exponential `exp_p ξ = Ψ(Φ p + DΦ(p)⁻ᵀ ξ)`. -/
lemma exp_tw {p ξ : E3} (hξ : ξ ≠ 0)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, ‖tw p + s • adjoint (twDinv p) ξ‖ ≤ 2) :
    metricExp isCometric_tw flatR_pos p ξ = twInv (tw p + adjoint (twDinv p) ξ) :=
  metricExp_conj (contDiff_tw.of_le (by norm_cast)) twDinv_comp_fderiv fderiv_comp_twDinv
    continuous_twInv tw_twInv twInv_tw isCometric_tw (fun _ => rfl) flatR_pos hξ
    fun s hs => (norm_twInv_le_iff (by norm_num) _).2 (hseg s hs)

/-! ## `U = B(0, 3/2)` is simple and `M = B̄(0, 1)` is convex for `G₂` -/

local notation "Uo" => ball (0 : E3) (3 / 2)

lemma tw_mem_U {x : E3} (hx : x ∈ Uo) : tw x ∈ Uo :=
  mem_ball_zero_iff.2 ((norm_tw_lt_iff (by norm_num) x).2 (mem_ball_zero_iff.1 hx))

lemma twInv_mem_U {y : E3} (hy : y ∈ Uo) : twInv y ∈ Uo :=
  mem_ball_zero_iff.2 ((norm_twInv_lt_iff (by norm_num) y).2 (mem_ball_zero_iff.1 hy))

lemma twInv_mem_U_iff (y : E3) : twInv y ∈ Uo ↔ y ∈ Uo := by
  simp only [mem_ball_zero_iff]; exact norm_twInv_lt_iff (by norm_num) y

/-- **Bootstrap:** a covector of the `G₂` polar domain has its conjugated segment in `U`. -/
lemma seg_of_mem_polarDomain_tw {p ξ : E3} (hp : p ∈ Uo)
    (hξ : ξ ∈ metricPolarDomain isCometric_tw flatR_pos p Uo) :
    ∀ s ∈ Icc (0 : ℝ) 1, tw p + s • adjoint (twDinv p) ξ ∈ Uo := by
  set η := adjoint (twDinv p) ξ with hη
  by_contra hcon
  push Not at hcon
  obtain ⟨s1, hs1, hs1n⟩ := hcon
  have hcont : Continuous fun s : ℝ => ‖tw p + s • η‖ := by fun_prop
  set A : Set ℝ := Icc (0 : ℝ) 1 ∩ {s | 3 / 2 ≤ ‖tw p + s • η‖} with hA
  have hAne : A.Nonempty := ⟨s1, hs1, by simpa [mem_ball_zero_iff] using hs1n⟩
  have hAc : IsClosed A := isClosed_Icc.inter (isClosed_le continuous_const hcont)
  have hAb : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
  set s0' := sInf A with hs0
  have hs0A : s0' ∈ A := hAc.csInf_mem hAne hAb
  have hp' : ‖tw p‖ < 3 / 2 := mem_ball_zero_iff.1 (tw_mem_U hp)
  have hs0pos : 0 < s0' := by
    rcases hs0A.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hs0A.2
      rw [← h] at this
      simp only [mem_ofPred_eq, zero_smul, add_zero] at this
      linarith
  have hbelow : ∀ t ∈ Ico (0 : ℝ) s0', ‖tw p + t • η‖ < 3 / 2 := by
    intro t ht
    by_contra hc
    push Not at hc
    have : s0' ≤ t := csInf_le hAb ⟨⟨ht.1, ht.2.le.trans hs0A.1.2⟩, hc⟩
    linarith [ht.2]
  have hle : ‖tw p + s0' • η‖ ≤ 3 / 2 := by
    have ht : Tendsto (fun t : ℝ => ‖tw p + t • η‖) (𝓝[<] s0') (𝓝 ‖tw p + s0' • η‖) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hs0pos] with t ht' using (hbelow t ⟨ht'.1.le, ht'.2⟩).le
  have hexp : metricExp isCometric_tw flatR_pos p (s0' • ξ) = twInv (tw p + s0' • η) := by
    rw [exp_tw (smul_ne_zero hs0pos.ne' hξ.1) (fun t ht => ?_), map_smul]
    rw [map_smul, smul_smul]
    rcases ht.2.lt_or_eq with h | h
    · exact (hbelow _ ⟨mul_nonneg ht.1 hs0pos.le, mul_lt_of_lt_one_left hs0pos h⟩).le.trans
        (by norm_num)
    · rw [h, one_mul]; linarith
  have hmem := hξ.2 s0' ⟨hs0pos, hs0A.1.2⟩
  rw [hexp, twInv_mem_U_iff, mem_ball_zero_iff] at hmem
  have h2 : 3 / 2 ≤ ‖tw p + s0' • η‖ := hs0A.2
  linarith

lemma exp_seg_tw {p ξ : E3} (_hp : p ∈ Uo) (hξ0 : ξ ≠ 0)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, tw p + s • adjoint (twDinv p) ξ ∈ Uo) :
    metricExp isCometric_tw flatR_pos p ξ = twInv (tw p + adjoint (twDinv p) ξ) :=
  exp_tw hξ0 fun s hs => (mem_ball_zero_iff.1 (hseg s hs)).le.trans (by norm_num)

lemma mem_polarDomain_tw {p ξ : E3} (hp : p ∈ Uo) :
    ξ ∈ metricPolarDomain isCometric_tw flatR_pos p Uo ↔
      ξ ≠ 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, tw p + s • adjoint (twDinv p) ξ ∈ Uo := by
  constructor
  · intro h
    exact ⟨h.1, seg_of_mem_polarDomain_tw hp h⟩
  · rintro ⟨h0, hseg⟩
    refine ⟨h0, fun s hs => ?_⟩
    rw [exp_seg_tw hp (smul_ne_zero hs.1.ne' h0) (fun t ht => ?_), twInv_mem_U_iff, map_smul]
    · exact hseg s ⟨hs.1.le, hs.2⟩
    · rw [map_smul, smul_smul]
      exact hseg _ ⟨mul_nonneg ht.1 hs.1.le, (mul_le_of_le_one_left hs.1.le ht.2).trans hs.2⟩

lemma exp_polar_tw {p ξ : E3} (hp : p ∈ Uo)
    (hξ : ξ ∈ metricPolarDomain isCometric_tw flatR_pos p Uo) :
    metricExp isCometric_tw flatR_pos p ξ = twInv (tw p + adjoint (twDinv p) ξ) :=
  exp_seg_tw hp hξ.1 (seg_of_mem_polarDomain_tw hp hξ)

lemma adjDinv_adjD (x η : E3) : adjoint (twDinv x) (adjoint (fderiv ℝ tw x) η) = η :=
  adj_Dinv_adj_D fderiv_comp_twDinv x η

lemma adjD_adjDinv (x ξ : E3) : adjoint (fderiv ℝ tw x) (adjoint (twDinv x) ξ) = ξ :=
  adj_D_adj_Dinv twDinv_comp_fderiv x ξ

lemma lift_mem_polarDomain_tw {p y : E3} (hp : p ∈ Uo) (hy : y ∈ Uo) (hyp : y ≠ p) :
    adjoint (fderiv ℝ tw p) (tw y - tw p) ∈ metricPolarDomain isCometric_tw flatR_pos p Uo := by
  refine (mem_polarDomain_tw hp).2 ⟨fun h => hyp ?_, fun s hs => ?_⟩
  · have := congrArg (adjoint (twDinv p)) h
    rw [adjDinv_adjD, map_zero, sub_eq_zero] at this
    exact tw_injective this
  · rw [adjDinv_adjD]
    have := (convex_ball (0 : E3) (3 / 2)) (tw_mem_U hp) (tw_mem_U hy)
      (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s) hs.1 (by ring)
    convert this using 1
    rw [smul_sub, sub_smul, one_smul]; abel

lemma exp_lift_tw {p y : E3} (hp : p ∈ Uo) (hy : y ∈ Uo) (hyp : y ≠ p) :
    metricExp isCometric_tw flatR_pos p (adjoint (fderiv ℝ tw p) (tw y - tw p)) = y := by
  rw [exp_polar_tw hp (lift_mem_polarDomain_tw hp hy hyp), adjDinv_adjD, add_sub_cancel,
    twInv_tw]

lemma surjective_twDinv (x : E3) : Surjective (twDinv x) := fun v =>
  ⟨fderiv ℝ tw x v, by
    rw [← ContinuousLinearMap.comp_apply, twDinv_comp_fderiv]; rfl⟩

lemma surjective_adjDinv (x : E3) : Surjective (adjoint (twDinv x)) := fun v =>
  ⟨adjoint (fderiv ℝ tw x) v, adjDinv_adjD x v⟩

/-- **`U = B(0, 3/2)` is simple for the twisted metric.** -/
theorem isMetricSimpleOn_tw : IsMetricSimpleOn isCometric_tw flatR_pos Uo where
  isOpen := isOpen_ball
  subset_ball := ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  bijOn := fun p hp => by
    refine ⟨fun ξ hξ => ?_, fun ξ hξ ξ' hξ' he => ?_, fun y hy => ?_⟩
    · rw [exp_polar_tw hp hξ]
      have h := (mem_polarDomain_tw hp).1 hξ
      refine ⟨twInv_mem_U (by simpa using h.2 1 ⟨zero_le_one, le_rfl⟩), fun he => h.1 ?_⟩
      have h1 := congrArg tw (mem_singleton_iff.1 he)
      rw [tw_twInv, add_eq_left] at h1
      rw [← adjD_adjDinv p ξ, h1, map_zero]
    · rw [exp_polar_tw hp hξ, exp_polar_tw hp hξ'] at he
      have h2 := congrArg tw he
      rw [tw_twInv, tw_twInv] at h2
      have h1 := add_left_cancel h2
      rw [← adjD_adjDinv p ξ, h1, adjD_adjDinv]
    · exact ⟨_, lift_mem_polarDomain_tw hp hy.1 hy.2, exp_lift_tw hp hy.1 hy.2⟩
  surj := fun p hp ξ hξ => by
    have hseg := seg_of_mem_polarDomain_tw hp hξ
    set A := adjoint (twDinv p)
    have hnhds : {ξ' | A ξ' ∈ ball (A ξ) (1 / 2)} ∩ {0}ᶜ ∈ 𝓝 ξ :=
      inter_mem (A.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by norm_num)))
        (isOpen_compl_singleton.mem_nhds hξ.1)
    have heq : metricExp isCometric_tw flatR_pos p =ᶠ[𝓝 ξ] fun ξ' => twInv (tw p + A ξ') := by
      filter_upwards [hnhds] with ξ' hξ'
      refine exp_tw hξ'.2 fun s hs => ?_
      have h1 : ‖tw p + s • A ξ‖ < 3 / 2 := mem_ball_zero_iff.1 (hseg s hs)
      have h2 : ‖s • (A ξ' - A ξ)‖ < 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        have : ‖A ξ' - A ξ‖ < 1 / 2 := by simpa [dist_eq_norm] using hξ'.1
        nlinarith [norm_nonneg (A ξ' - A ξ), hs.2]
      calc ‖tw p + s • A ξ'‖ = ‖(tw p + s • A ξ) + s • (A ξ' - A ξ)‖ := by
            congr 1; rw [smul_sub]; abel
        _ ≤ ‖tw p + s • A ξ‖ + ‖s • (A ξ' - A ξ)‖ := norm_add_le _ _
        _ ≤ 2 := by linarith
    have hD : HasFDerivAt (fun ξ' => twInv (tw p + A ξ'))
        ((twDinv (twInv (tw p + A ξ))).comp A) ξ :=
      (hasFDerivAt_inv_conj (contDiff_tw.of_le (by norm_cast)) twDinv_comp_fderiv
        fderiv_comp_twDinv continuous_twInv tw_twInv (tw p + A ξ)).comp ξ
        ((A.hasFDerivAt).const_add (tw p))
    rw [heq.fderiv_eq, hD.fderiv]
    exact (surjective_twDinv _).comp (surjective_adjDinv p)

lemma invFunOn_tw {p y : E3} (hp : p ∈ Uo) (hy : y ∈ Uo) (hyp : y ≠ p) :
    invFunOn (metricExp isCometric_tw flatR_pos p)
      (metricPolarDomain isCometric_tw flatR_pos p Uo) y =
        adjoint (fderiv ℝ tw p) (tw y - tw p) := by
  have hB := isMetricSimpleOn_tw.bijOn p hp
  have hm := lift_mem_polarDomain_tw hp hy hyp
  have hy' : y ∈ Uo \ {p} := ⟨hy, hyp⟩
  refine hB.injOn (hB.surjOn.mapsTo_invFunOn hy') hm ?_
  rw [hB.surjOn.rightInvOn_invFunOn hy', exp_lift_tw hp hy hyp]

/-- The twisted polar distance: `d₂(p, y) = ‖Φ y - Φ p‖`. -/
lemma metricPolarCalib_tw {p y : E3} (hp : p ∈ Uo) (hy : y ∈ Uo) (hyp : y ≠ p) :
    metricPolarCalib isCometric_tw flatR_pos Uo p y = ‖tw y - tw p‖ := by
  rw [metricPolarCalib, invFunOn_tw hp hy hyp,
    metricNorm_conj (G := twCometric) (Dinv := twDinv) (fun _ => rfl), adjDinv_adjD]

lemma metricInitCovector_tw {p y : E3} (hp : p ∈ Uo) (hy : y ∈ Uo) (hyp : y ≠ p) :
    metricInitCovector isCometric_tw flatR_pos Uo p y =
      ‖tw y - tw p‖⁻¹ • adjoint (fderiv ℝ tw p) (tw y - tw p) := by
  rw [metricInitCovector, invFunOn_tw hp hy hyp, metricDir,
    metricNorm_conj (G := twCometric) (Dinv := twDinv) (fun _ => rfl),
    adjDinv_adjD]

lemma tw_mem_M {x : E3} (hx : x ∈ closedBall (0 : E3) 1) : tw x ∈ closedBall (0 : E3) 1 :=
  mem_closedBall_zero_iff.2 ((norm_tw_le_iff (by norm_num) x).2 (mem_closedBall_zero_iff.1 hx))

/-- **`M = B̄(0, 1)` is convex in `U` for the twisted metric.** -/
theorem isMetricConvexIn_tw :
    IsMetricConvexIn isCometric_tw flatR_pos Uo (closedBall 0 1) := by
  intro y hy ζ hζ hx s hs
  have hyU : y ∈ Uo := closedBall_subset_ball (by norm_num) hy
  rw [exp_polar_tw hyU hζ, mem_closedBall_zero_iff, norm_twInv_le_iff (by norm_num)] at hx
  rw [exp_polar_tw hyU (smul_mem_metricPolarDomain _ _ hζ hs), mem_closedBall_zero_iff,
    norm_twInv_le_iff (by norm_num), map_smul]
  have := (convex_closedBall (0 : E3) 1) (tw_mem_M hy) (mem_closedBall_zero_iff.2 hx)
    (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s) hs.1.le (by ring)
  have h := mem_closedBall_zero_iff.1 this
  convert h using 2
  rw [smul_add, sub_smul, one_smul]; abel

/-! ## Near the boundary everything is flat -/

lemma not_mem_half_of_norm_one {p : E3} (hp : ‖p‖ = 1) : p ∉ closedBall (0 : E3) (1 / 2) := by
  rw [mem_closedBall_zero_iff, hp]; norm_num

lemma not_mem_ball_half_of_norm_one {p : E3} (hp : ‖p‖ = 1) : p ∉ ball (0 : E3) (1 / 2) :=
  fun h => not_mem_half_of_norm_one hp (ball_subset_closedBall h)

lemma fderiv_tw_of_norm_one {p : E3} (hp : ‖p‖ = 1) :
    fderiv ℝ tw p = ContinuousLinearMap.id ℝ E3 := by
  rw [fderiv_tw, twD_of_not_mem (not_mem_half_of_norm_one hp)]

lemma metricInitCovector_tw_sphere {p y : E3} (hp1 : ‖p‖ = 1) (hy : y ∈ Uo) (hyp : y ≠ p) :
    metricInitCovector isCometric_tw flatR_pos Uo p y = ‖tw y - p‖⁻¹ • (tw y - p) := by
  have hp : p ∈ Uo := mem_ball_zero_iff.2 (by rw [hp1]; norm_num)
  rw [metricInitCovector_tw hp hy hyp, fderiv_tw_of_norm_one hp1, ContinuousLinearMap.adjoint_id,
    tw_of_not_mem (not_mem_ball_half_of_norm_one hp1)]
  rfl

lemma tw_ne_of_ne {p y : E3} (hp1 : ‖p‖ = 1) (hyp : y ≠ p) : tw y ≠ p := fun h =>
  hyp (tw_injective (h.trans (tw_of_not_mem (not_mem_ball_half_of_norm_one hp1)).symm))

/-- **Strict convexity of the sphere for the twisted metric.** -/
theorem hin_tw {p : E3} (hp : p ∈ sphere (0 : E3) 1) {y : E3}
    (hy : y ∈ closedBall (0 : E3) 1) (hyp : y ≠ p) :
    0 < ⟪yiN hball p, twCometric p (metricInitCovector isCometric_tw flatR_pos Uo p y)⟫ := by
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
  rw [twCometric_of_not_mem (not_mem_half_of_norm_one hp1), ContinuousLinearMap.id_apply,
    metricInitCovector_tw_sphere hp1 (mem_U_of_mem_M hy) hyp, yiN_hball, real_inner_smul_left,
    real_inner_comm]
  have := initCov_inner_neg hp1 (mem_closedBall_zero_iff.1 (tw_mem_M hy)) (tw_ne_of_ne hp1 hyp)
  linarith

lemma cometricEquiv_tw_sphere {p : E3} (hp1 : ‖p‖ = 1) :
    cometricEquiv isCometric_tw p = cometricEquiv (isCometric_flat 3) p := by
  apply ContinuousLinearEquiv.coe_inj.1
  rw [coe_cometricEquiv, coe_cometricEquiv, twCometric_of_not_mem (not_mem_half_of_norm_one hp1)]
  rfl

/-- Near a boundary point, `R₁₂(x, y, ·)` is the flat `R(x, Φ y, ·)`. -/
lemma yiR_tw_eventuallyEq {p x y : E3} (hp1 : ‖p‖ = 1) (hx : x ∈ closedBall (0 : E3) 1)
    (hy : y ∈ closedBall (0 : E3) 1) (hxp : x ≠ p) (hyp : y ≠ p) :
    yiR (isCometric_flat 3) isCometric_tw flatR_pos Uo x y =ᶠ[𝓝 p]
      yiR (isCometric_flat 3) (isCometric_flat 3) flatR_pos Uo x (tw y) := by
  have hpU : p ∈ Uo := mem_ball_zero_iff.2 (by rw [hp1]; norm_num)
  have hyU := mem_U_of_mem_M hy
  have hxU := mem_U_of_mem_M hx
  have hΦyU := mem_U_of_mem_M (tw_mem_M hy)
  have hout : (closedBall (0 : E3) (1 / 2))ᶜ ∈ 𝓝 p :=
    isClosed_closedBall.isOpen_compl.mem_nhds (not_mem_half_of_norm_one hp1)
  filter_upwards [isOpen_ball.mem_nhds hpU, isOpen_compl_singleton.mem_nhds hxp.symm,
    isOpen_compl_singleton.mem_nhds hyp.symm,
    isOpen_compl_singleton.mem_nhds (tw_ne_of_ne hp1 hyp).symm, hout] with q hq hqx hqy hqΦ hqo
  simp only [yiR]
  rw [metricPolarCalib_tw hq hyU (Ne.symm hqy), metricPolarCalib_flat hq hΦyU (Ne.symm hqΦ),
    tw_of_not_mem (fun h => hqo (ball_subset_closedBall h))]

/-- **Yi's condition (ii) for the pair (flat, twisted), in every immersed chart of the sphere**:
it is the flat condition for `(x, Φ y)`. -/
theorem yiCondII_tw {φ : Ed 2 → E3} {V : Set (Ed 2)}
    (hφ : IsImmersedChartOn (sphere (0 : E3) 1) φ V) :
    YiCondII (isCometric_flat 3) isCometric_tw flatR_pos Uo (closedBall 0 1) φ V := by
  intro w hw x hx y hy hxp hyp hcrit
  have hpS : φ w ∈ sphere (0 : E3) 1 := hφ.2.2.1 ⟨w, hw, rfl⟩
  have hp1 : ‖φ w‖ = 1 := mem_sphere_zero_iff_norm.1 hpS
  have hev := yiR_tw_eventuallyEq hp1 hx hy hxp hyp
  have hsc : Continuous (shiftChart φ w) := (contDiff_shiftChart hφ.1 w).continuous
  have hT : Tendsto (shiftChart φ w) (𝓝 0) (𝓝 (φ w)) := by
    have := hsc.continuousAt (x := 0)
    rwa [ContinuousAt, shiftChart_zero] at this
  have hev2 : (fun v' => yiR (isCometric_flat 3) isCometric_tw flatR_pos Uo x y
      (shiftChart φ w v')) =ᶠ[𝓝 0] fun v' => yiR (isCometric_flat 3) (isCometric_flat 3)
        flatR_pos Uo x (tw y) (shiftChart φ w v') := hT.eventually hev
  have hII := yiCondII_flat hφ w hw x hx (tw y) (tw_mem_M hy) hxp (tw_ne_of_ne hp1 hyp)
    (fun v => by rw [← hev.fderiv_eq]; exact hcrit v)
  rw [hev2.fderiv.fderiv_eq]
  exact hII

/-! ## The twisted cometric is not flat -/

lemma exists_fderiv_bump_ne_zero :
    ∃ c : ℝ, fderiv ℝ bump (c • EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) ≠ 0 := by
  set e1 : E3 := EuclideanSpace.single 1 1
  set f : ℝ → ℝ := fun τ => bump (τ • e1)
  have hd : ∀ τ, HasDerivAt f (fderiv ℝ bump (τ • e1) e1) τ := fun τ => by
    have h := ((bump.contDiff (n := 1)).differentiable one_ne_zero
      (τ • e1)).hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).smul_const e1)
    rw [one_smul] at h
    exact h
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hf0 : f 0 = 1 := by
    simp only [f, zero_smul]
    exact bump.one_of_mem_closedBall (mem_closedBall_self (show (0 : ℝ) ≤ 1 / 4 by norm_num))
  have hf1 : f 1 = 0 := by
    change bump ((1 : ℝ) • e1) = 0
    refine Function.notMem_support.1 ?_
    rw [bump.support_eq, mem_ball_zero_iff, one_smul, he1]
    change ¬ (1 : ℝ) < 1 / 2
    norm_num
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun τ => fderiv ℝ bump (τ • e1) e1)
    one_pos (fun τ _ => (hd τ).continuousAt.continuousWithinAt) (fun τ _ => hd τ)
  refine ⟨c, ?_⟩
  rw [hc, hf1, hf0]
  norm_num

lemma norm_twD_e1_sq (x : E3) :
    ‖twD x (EuclideanSpace.single 1 1)‖ ^ 2 =
      1 + (s0 * fderiv ℝ bump x (EuclideanSpace.single 1 1)) ^ 2 := by
  have h : twD x (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 +
      (s0 * fderiv ℝ bump x (EuclideanSpace.single 1 1)) • e0 := by
    simp [twD]
  rw [h, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, e0]
  simp
  ring

/-- **`G₂ ≠ G₁`:** the twisted cometric differs from the flat one at some point. -/
theorem twCometric_ne_flat : ∃ x : E3, twCometric x ≠ flatCometric 3 x := by
  obtain ⟨c, hc⟩ := exists_fderiv_bump_ne_zero
  set e1 : E3 := EuclideanSpace.single 1 1
  set x : E3 := c • e1
  refine ⟨x, fun h => hc ?_⟩
  -- `G₂(x) = I` forces `DΦ(x)⁻ᵀ = DΦ(x)`, hence `‖DΦ(x) e₁‖ = 1`
  have hG : twDinv x ∘L adjoint (twDinv x) = ContinuousLinearMap.id ℝ E3 := h
  have hA : adjoint (twDinv x) = twD x := by
    calc adjoint (twDinv x) = (twD x ∘L twDinv x) ∘L adjoint (twDinv x) := by
          rw [← fderiv_tw, fderiv_comp_twDinv]; rfl
      _ = twD x := by rw [ContinuousLinearMap.comp_assoc, hG]; rfl
  have hn : ‖twD x e1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; rw [← hA]
    rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, ← fderiv_tw,
      twDinv_comp_fderiv, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    simp [e1]
  rw [norm_twD_e1_sq] at hn
  have h0 : (s0 * fderiv ℝ bump x e1) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0) with h1 | h1
  · exact absurd h1 s0_pos.ne'
  · exact h1

/-! ## All hypotheses of `yi_theorem1_main` for (flat, twisted) -/

/-- The metric matrix field `g₂ = DΦᵀ DΦ` (`= Φ^* δ`). -/
noncomputable def twMetricMat : AnisoMatR 3 := fun x => clmToMat (adjoint (twD x) ∘L twD x)

lemma clmToMat_mulVec_tw (B : E3 →L[ℝ] E3) (v : E3) :
    (clmToMat B).mulVec v.ofLp = (B v).ofLp := by
  have hv : v = ∑ j : Fin 3, (v j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_rhs => rw [hv, map_sum]
  simp only [Matrix.mulVec, dotProduct, clmToMat, map_smul]
  rw [show (∑ j : Fin 3, v j • B (EuclideanSpace.single j 1)).ofLp i =
      ∑ j : Fin 3, v j * (B (EuclideanSpace.single j 1)).ofLp i by
    simp [Pi.smul_apply, smul_eq_mul]]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma twMetricMat_mulVec (x v : E3) : (twMetricMat x).mulVec (twCometric x v).ofLp = v.ofLp := by
  rw [twMetricMat, clmToMat_mulVec_tw]
  congr 1
  simp only [twCometric, ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.comp_apply (twD x) (twDinv x), ← fderiv_tw, fderiv_comp_twDinv,
    ContinuousLinearMap.id_apply, adjD_adjDinv]

lemma twCometric_p0 : twCometric p0 = ContinuousLinearMap.id ℝ E3 :=
  twCometric_of_not_mem (not_mem_half_of_norm_one norm_p0)

lemma flow_p0_tw {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (metricFlow isCometric_tw flatR_pos s (p0, -p0)).1 = twInv ((1 - s) • p0) := by
  have hD : adjoint (twDinv p0) = ContinuousLinearMap.id ℝ E3 := by
    rw [twDinv_of_not_mem (not_mem_half_of_norm_one norm_p0), ContinuousLinearMap.adjoint_id]
  have htw : tw p0 = p0 := tw_of_not_mem (not_mem_ball_half_of_norm_one norm_p0)
  have hseg : ∀ t : ℝ, tw p0 + t • adjoint (twDinv p0) (-p0) = (1 - t) • p0 := fun t => by
    rw [hD, ContinuousLinearMap.id_apply, htw, smul_neg, sub_smul, one_smul]; abel
  have h := metricFlow_conj (contDiff_tw.of_le (by norm_cast)) twDinv_comp_fderiv
    fderiv_comp_twDinv continuous_twInv tw_twInv twInv_tw isCometric_tw (fun _ => rfl) flatR_pos
    (p := p0) (θ := -p0) (by rw [hD, ContinuousLinearMap.id_apply, norm_neg, norm_p0]) (T := 1)
    (fun t ht => by
      rw [hseg, norm_twInv_le_iff (by norm_num), norm_smul, norm_p0, mul_one,
        Real.norm_of_nonneg (by linarith [ht.2])]
      linarith [ht.1]) s hs
  rw [h, hseg]

/-- **Yi's Theorem 1 (`yi_theorem1_main`) applied to two different metrics on the unit ball**:
`G₁ = I` and `G₂ = DΦ⁻¹ DΦ⁻ᵀ` for the shear `Φ`, with `G₂ ≠ G₁` somewhere. Every hypothesis of
`yi_theorem1_main` is discharged for `R = 2`, `U = B(0, 3/2)`, `M = B̄(0, 1)`, `h = 1 - ‖x‖²`, the
radial chart at `p₀ = e₀`, and `ν₁ = ν₂ = -p₀`. -/
theorem yi_theorem1_main_twist_ball :
    (∃ x : E3, twCometric x ≠ flatCometric 3 x) ∧
    (let F := yiF (isCometric_flat 3) isCometric_tw flatR_pos Uo
      (sphChart p0) (yiN hball (sphChart p0 0))
    (∀ x ∈ interior (closedBall (0 : E3) 1), ∀ p ∈ frontier (closedBall (0 : E3) 1),
        metricPolarCalib isCometric_tw flatR_pos Uo p (F x) =
          metricPolarCalib (isCometric_flat 3) flatR_pos Uo p x) ∧
      (∀ x ∈ interior (closedBall (0 : E3) 1), ∀ α,
        metricNorm (flatCometric 3) x (ContinuousLinearMap.adjoint (fderiv ℝ F x) α) =
          metricNorm twCometric (F x) α) ∧
      (∀ x ∈ interior (closedBall (0 : E3) 1), ∀ x' ∈ interior (closedBall (0 : E3) 1),
        x ≠ x' → F x ≠ F x' ∧
          metricPolarCalib isCometric_tw flatR_pos Uo (F x') (F x) =
            metricPolarCalib (isCometric_flat 3) flatR_pos Uo x' x) ∧
      F '' interior (closedBall (0 : E3) 1) = interior (closedBall (0 : E3) 1) ∧
      ContinuousOn (yiExtend (closedBall (0 : E3) 1) F) (closedBall (0 : E3) 1) ∧
      (∀ p ∈ frontier (closedBall (0 : E3) 1), yiExtend (closedBall (0 : E3) 1) F p = p) ∧
      BijOn (yiExtend (closedBall (0 : E3) 1) F) (closedBall (0 : E3) 1)
        (closedBall (0 : E3) 1)) := by
  refine ⟨twCometric_ne_flat, ?_⟩
  have hc0 : sphChart p0 0 = p0 := sphChart_zero norm_p0
  have hchart := isImmersedChartOn_sphChart norm_p0
  have hchart' : IsImmersedChartOn (frontier (closedBall (0 : E3) 1)) (sphChart p0) univ := by
    rw [hfrontier]; exact hchart
  have htan := sphere_tangent hchart (mem_univ 0)
  rw [hc0] at htan
  have hflow : ∀ s ∈ Icc (0 : ℝ) 1, metricFlow (isCometric_flat 3) flatR_pos s (p0, -p0) =
      (p0 + s • -p0, -p0) := by
    refine metricFlow_flat flatR_pos (by rw [norm_neg, norm_p0]) fun s hs => ?_
    have : p0 + s • -p0 = (1 - s) • p0 := by rw [smul_neg, sub_smul, one_smul]; abel
    rw [this, norm_smul, norm_p0, mul_one, Real.norm_of_nonneg (by linarith [hs.2])]
    linarith [hs.1]
  refine yi_theorem1_main (isCometric_flat 3) isCometric_tw flatR_pos
    isMetricSimpleOn_flat isMetricSimpleOn_tw rfl (isCompact_closedBall _ _)
    (closedBall_subset_ball (by norm_num)) isMetricConvexIn_flat isMetricConvexIn_tw
    (g1 := flatMetric 3) (g2 := twMetricMat) flatMetric_mulVec twMetricMat_mulVec
    (by rw [hinterior]; exact (convex_ball _ _).isPreconnected)
    (by
      rw [hfrontier]
      refine isPreconnected_sphere ?_ 0 1
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num)
    (by rw [hfrontier]; exact isImmersedChartCovered_sphere)
    (fun p _ => contDiff_hball.contDiffAt.of_le (by norm_cast))
    (fun p hp => hball_eq_zero (hfrontier ▸ hp))
    (fun p hp => fderiv_hball_ne_zero (mem_sphere_zero_iff_norm.1 (hfrontier ▸ hp)))
    hchart' (mem_univ 0) ?_
    (fun p hp _ _ => by
      rw [cometricEquiv_tw_sphere (mem_sphere_zero_iff_norm.1 (hfrontier ▸ hp))])
    (fun p hp x hx hxp => hin_flat (hfrontier ▸ hp) hx hxp)
    (fun p hp y hy hyp => hin_tw (hfrontier ▸ hp) hy hyp)
    (fun φ V hφ => yiCondII_tw (hfrontier ▸ hφ))
    (ν1 := -p0) (ν2 := -p0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `hnorm`
    intro v hv
    obtain ⟨c, hc⟩ := sphere_normal hchart (mem_univ 0) hv
    refine ⟨-(c / 2), ?_⟩
    rw [hc, yiN_hball, smul_smul]
    congr 1; ring
  · rw [hc0, metricHam_flat, norm_neg, norm_p0]; norm_num
  · rw [hc0]
    simp only [metricHam, twCometric_p0, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
      norm_neg, norm_p0]
    norm_num
  · intro u; rw [inner_neg_left, htan u, neg_zero]
  · intro u; rw [inner_neg_left, htan u, neg_zero]
  · rw [hc0, yiN_hball, flatCometric_apply, real_inner_smul_left, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_p0]; norm_num
  · rw [hc0, yiN_hball, twCometric_p0, ContinuousLinearMap.id_apply, real_inner_smul_left,
      inner_neg_right, real_inner_self_eq_norm_sq, norm_p0]; norm_num
  · refine ⟨1, one_pos, fun s hs => ?_⟩
    rw [hc0, hflow s ⟨hs.1.le, hs.2⟩, flow_p0_tw ⟨hs.1.le, hs.2⟩, hinterior]
    have : p0 + s • -p0 = (1 - s) • p0 := by rw [smul_neg, sub_smul, one_smul]; abel
    have hb : (1 - s) • p0 ∈ ball (0 : E3) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_p0, mul_one,
        Real.norm_of_nonneg (by linarith [hs.2])]
      linarith [hs.1]
    refine ⟨this ▸ hb, ?_⟩
    rw [mem_ball_zero_iff, norm_twInv_lt_iff (by norm_num)]
    exact mem_ball_zero_iff.1 hb

end YiTwistBall

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
