/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricHessianAsymptotics3D

/-!
# Yi's Lemma 3.1, uniform in the launch data (BR3, rung T2u)

`exists_bound_hessian_sub_metricPolarCalib` gives, for one fixed launch datum `(p, θ)` and one
base curve `q`, `∂²_a r_{q(a)}(x(s))|_{a=0} = (|u|²_g − ⟨θ, u⟩²) / s + O(1)`. Yi's Props 3.3 and 3.4
use it with the `O(1)` and the range of `s` uniform over a compact set of launch data. Here the data
move with a parameter `l` in a normed space `P`: base curves `b ↦ Q (l, b)` and covectors `Θ l`,
both `C³`, with `Q (l, 0) ∈ U` and `H(Q (l, 0), Θ l) = 1/2` on a compact `K`.

* `diagChart_diag`: on the diagonal the chart is `ψ(y, y) = (y, 0)` with
  `Dψ(y, y)(u, 0) = (u, −g_y u)`, for all `y` near the chart's centre.
* `exists_nhds_bound_hessian_sub_metricPolarCalib`: the bound, uniform on a neighbourhood.
* `exists_uniform_bound_hessian_sub_metricPolarCalib`: one `ε` and one `C` for all `l ∈ K`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open EikonalHessian

variable {d : ℕ}

/-! ## Derivative in the last variable, on any normed space -/

section Db

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The partial derivative in the last (real) variable. -/
noncomputable def db (f : E × ℝ → F) (w : E × ℝ) : F := fderiv ℝ f w (0, 1)

lemma hasDerivAt_db {f : E × ℝ → F} {x : E} {b : ℝ} (hf : DifferentiableAt ℝ f (x, b)) :
    HasDerivAt (fun b' => f (x, b')) (db f (x, b)) b := by
  have hl : HasDerivAt (fun b' : ℝ => ((x, b') : E × ℝ)) ((0 : E), (1 : ℝ)) b :=
    (hasDerivAt_const b x).prodMk (hasDerivAt_id b)
  exact HasFDerivAt.comp_hasDerivAt (l := f) (f := fun b' : ℝ => ((x, b') : E × ℝ)) b
    hf.hasFDerivAt hl

lemma contDiffAt_db {f : E × ℝ → F} {n : ℕ} {w : E × ℝ} (hf : ContDiffAt ℝ (n + 1) f w) :
    ContDiffAt ℝ n (db f) w :=
  (hf.fderiv_right (m := n) (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const

lemma db_db_eq_deriv {f : E × ℝ → F} {x : E} {b : ℝ} (hf : ContDiffAt ℝ 2 f (x, b)) :
    db (db f) (x, b) = deriv (deriv fun b' => f (x, b')) b := by
  have hev : ∀ᶠ b' in 𝓝 b, DifferentiableAt ℝ f (x, b') := by
    have h1 := hf.eventually (by simp)
    have hc : Continuous fun b' : ℝ => ((x, b') : E × ℝ) := by fun_prop
    exact (hc.continuousAt.eventually h1).mono fun b' hb => hb.differentiableAt (by norm_num)
  have hfb : DifferentiableAt ℝ (db f) (x, b) :=
    (contDiffAt_db (n := 1) hf).differentiableAt one_ne_zero
  rw [← (hasDerivAt_db hfb).deriv]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hev] with b' hb' using ((hasDerivAt_db hb').deriv).symm

end Db

lemma eventually_comp_of_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (hg : Continuous g) {x0 : X} {y0 : Y} (h0 : g x0 = y0) {P : Y → Prop}
    (h : ∀ᶠ y in 𝓝 y0, P y) : ∀ᶠ x in 𝓝 x0, P (g x) := by
  subst h0; exact (hg.tendsto x0).eventually h

/-! ## The chart on the diagonal -/

section DiagChart

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **The chart on the diagonal.** If `ψ` is `C³` at `(p, p)` and a left inverse of
`Ψ(y, ξ) = (y, exp_y ξ)` near `(p, 0)`, then for `y` near `p`: `ψ(y, y) = (y, 0)`, `ψ` is `C³` at
`(y, y)`, and `Dψ(y, y)(u, 0) = (u, −g_y u)` with `g_y = G(y)⁻¹`. -/
lemma diagChart_diag {p : Ed d} (hpR : ‖p‖ < R) {ψ : Ed d × Ed d → Ed d × Ed d}
    (hψc : ContDiffAt ℝ 3 ψ (p, p))
    (hleft : ∀ᶠ x in 𝓝 (p, 0), ψ (metricExpPair hG hR x) = x) :
    ∀ᶠ y in 𝓝 p, ψ (y, y) = (y, 0) ∧ ContDiffAt ℝ 3 ψ (y, y) ∧
      ∀ u : Ed d, fderiv ℝ ψ (y, y) (u, 0) = (u, -(cometricEquiv hG y).symm u) := by
  have h1 : ∀ᶠ y in 𝓝 p, ∀ᶠ x in 𝓝 ((y, 0) : Ed d × Ed d), ψ (metricExpPair hG hR x) = x :=
    eventually_comp_of_continuous (g := fun y : Ed d => ((y, 0) : Ed d × Ed d))
      (by fun_prop) rfl hleft.eventually_nhds
  have h2 : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 3 ψ (y, y) :=
    eventually_comp_of_continuous (g := fun y : Ed d => ((y, y) : Ed d × Ed d))
      (by fun_prop) rfl (hψc.eventually (by simp))
  have h3 : ∀ᶠ y in 𝓝 p, ‖y‖ < R :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hpR
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  have hΨy : metricExpPair hG hR (y, 0) = (y, y) := by simp [metricExpPair, metricExp_zero]
  have hψy : ψ (y, y) = (y, 0) := by rw [← hΨy]; exact hy1.self_of_nhds
  refine ⟨hψy, hy2, fun u => ?_⟩
  obtain ⟨e, he, hev⟩ := exists_equiv_hasFDerivAt_metricExpPair_zero hG hR hy3
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ (y, y)) (metricExpPair hG hR (y, 0)) := by
    rw [hΨy]; exact (hy2.differentiableAt (by norm_num)).hasFDerivAt
  have hcomp := hψd.comp (y, 0) he
  have hid : HasFDerivAt (ψ ∘ metricExpPair hG hR) (ContinuousLinearMap.id ℝ (Ed d × Ed d))
      (y, 0) :=
    (hasFDerivAt_id (y, 0)).congr_of_eventuallyEq (hy1.mono fun x hx => hx)
  have hL := hcomp.unique hid
  have hgu : G y ((cometricEquiv hG y).symm u) = u := by
    rw [← coe_cometricEquiv hG y]
    exact (cometricEquiv hG y).apply_symm_apply u
  have hval : e (u, -(cometricEquiv hG y).symm u) = (u, 0) := by
    rw [hev, map_neg, hgu, add_neg_cancel]
  have := congrArg (fun T : (Ed d × Ed d) →L[ℝ] (Ed d × Ed d) =>
    T (u, -(cometricEquiv hG y).symm u)) hL
  simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearEquiv.coe_coe, hval,
    ContinuousLinearMap.id_apply] at this
  exact this

end DiagChart

/-! ## Yi's Lemma 3.1, locally uniform in the launch data -/

section Uniform

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The leading coefficient `|u|²_g − ⟨θ, u⟩²` of Yi's Lemma 3.1 for the launch datum `l`. -/
noncomputable def yiLead (Q : P × ℝ → Ed d) (Θ : P → Ed d) (l : P) : ℝ :=
  ⟪(cometricEquiv hG (Q (l, 0))).symm (deriv (fun b => Q (l, b)) 0), deriv (fun b => Q (l, b)) 0⟫ -
    ⟪Θ l, deriv (fun b => Q (l, b)) 0⟫ ^ 2

set_option maxHeartbeats 4000000 in
-- one long assembly proof (the parametric version of `exists_bound_hessian_sub_metricPolarCalib`)
/-- **Yi, Lemma 3.1, locally uniform.** Base curves `b ↦ Q (l, b)` and launch covectors `Θ l`,
both `C³` in all variables. On `K`, `Q (l, 0) ∈ U` and `H(Q (l, 0), Θ l) = 1/2`. Then near every
`l0 ∈ K` one `ε` and one `C` bound `∂²_a r_{Q(l, a)}(x_l(s))|_{a=0} − yiLead l / s` for all
`s ∈ (0, ε)`, where `x_l` is the unit geodesic from `(Q (l, 0), Θ l)`. -/
theorem exists_nhds_bound_hessian_sub_metricPolarCalib {U : Set (Ed d)}
    (hU : IsMetricSimpleOn hG hR U) {Q : P × ℝ → Ed d} (hQ : ContDiff ℝ 3 Q) {Θ : P → Ed d}
    (hΘ : ContDiff ℝ 3 Θ) {K : Set P}
    (hK : ∀ l ∈ K, Q (l, 0) ∈ U ∧ metricHam G (Q (l, 0), Θ l) = 1 / 2) {l0 : P} (hl0 : l0 ∈ K) :
    ∃ V ∈ 𝓝 l0, ∃ ε > 0, ∃ C : ℝ, ∀ l ∈ V ∩ K, ∀ s ∈ Ioo (0 : ℝ) ε,
      |da (da (polarFamily hG hR U (fun b => Q (l, b))))
          ((metricFlow hG hR s (Q (l, 0), Θ l)).1, 0) - yiLead hG Q Θ l / s| ≤ C := by
  set p0 := Q (l0, 0) with hp0def
  have hp0 : p0 ∈ U := (hK l0 hl0).1
  have hp0R := norm_lt_of_mem_open_subset hR hU.isOpen hU.subset_ball hp0
  obtain ⟨ψ, hψc, hψp, -, hchart, hleft⟩ := exists_diagChart hG hR hU hp0 3 (by norm_num)
  have hdiag := diagChart_diag hG hR hp0R hψc hleft
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hchart
  -- the geodesics `c (l, s)`
  set c : P × ℝ → Ed d := fun x => (metricFlow hG hR x.2 (Q (x.1, 0), Θ x.1)).1 with hcdef
  have hcC : ContDiff ℝ 3 c := by
    have h := metricFlow_contDiff hG hR (d := d) 3
    have hin : ContDiff ℝ 3 (fun x : P × ℝ => (((Q (x.1, 0), Θ x.1) : Phase d), x.2)) :=
      ((hQ.comp (contDiff_fst.prodMk contDiff_const)).prodMk (hΘ.comp contDiff_fst)).prodMk
        contDiff_snd
    exact contDiff_fst.comp (h.comp hin)
  have hc0 : ∀ l, c (l, 0) = Q (l, 0) := fun l => by simp [hcdef, metricFlow_zero]
  -- `κ ((l, s), b) = (Q (l, b), c (l, s))`, `Φ = (ψ ∘ κ).2`, the energy `E2`
  set κ : (P × ℝ) × ℝ → Ed d × Ed d := fun w => (Q (w.1.1, w.2), c w.1) with hκ
  have hκC : ContDiff ℝ 3 κ :=
    (hQ.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).prodMk
      (hcC.comp contDiff_fst)
  set w00 : (P × ℝ) × ℝ := ((l0, 0), 0)
  have hκ0 : κ w00 = (p0, p0) := by simp [hκ, w00, hc0, hp0def]
  set Φ : (P × ℝ) × ℝ → Ed d := fun w => (ψ (κ w)).2 with hΦdef
  have hΦC : ContDiffAt ℝ 3 Φ w00 := by
    have h1 : ContDiffAt ℝ 3 ψ (κ w00) := by rw [hκ0]; exact hψc
    exact contDiffAt_snd.comp _ (h1.comp _ hκC.contDiffAt)
  set M : P × ℝ → Ed d →L[ℝ] Ed d := fun x => G (Q x) with hMdef
  have hMC : ContDiff ℝ 3 M := (hG.smooth.of_le (WithTop.coe_le_coe.2 le_top)).comp hQ
  set E2 : (P × ℝ) × ℝ → ℝ := fun w => 1 / 2 * ⟪Φ w, M (w.1.1, w.2) (Φ w)⟫ with hE2def
  have hM2C : ContDiff ℝ 3 (fun w : (P × ℝ) × ℝ => M (w.1.1, w.2)) :=
    hMC.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hE2C : ContDiffAt ℝ 3 E2 w00 :=
    contDiffAt_const.mul (hΦC.inner ℝ (hM2C.contDiffAt.clm_apply hΦC))
  -- `A (l, s) = ∂²_b E2`, `β (l, s)`, both `C¹` at `(l0, 0)`
  have hin0 : ContDiff ℝ 3 (fun x : P × ℝ => ((x, 0) : (P × ℝ) × ℝ)) :=
    contDiff_id.prodMk contDiff_const
  set A : P × ℝ → ℝ := fun x => db (db E2) (x, 0) with hAdef
  have hAC : ContDiffAt ℝ 1 A (l0, 0) :=
    (contDiffAt_db (n := 1) (contDiffAt_db (n := 2) hE2C)).comp (l0, 0)
      (hin0.contDiffAt.of_le (by norm_num))
  set Mb : P → Ed d →L[ℝ] Ed d := fun l => db M (l, 0) with hMbdef
  set β : P × ℝ → ℝ := fun x => ⟪db Φ (x, 0), G (Q (x.1, 0)) (Θ x.1)⟫ +
    1 / 2 * x.2 * ⟪Θ x.1, Mb x.1 (Θ x.1)⟫ with hβdef
  have hβC : ContDiffAt ℝ 1 β (l0, 0) := by
    have hΦb : ContDiffAt ℝ 1 (fun x : P × ℝ => db Φ (x, 0)) (l0, 0) :=
      ((contDiffAt_db (n := 2) hΦC).of_le (by norm_num)).comp (l0, 0)
        (hin0.contDiffAt.of_le (by norm_num))
    have hGQ : ContDiff ℝ 1 (fun x : P × ℝ => G (Q (x.1, 0))) :=
      (hMC.comp (contDiff_fst.prodMk contDiff_const)).of_le (by norm_num)
    have hΘ1 : ContDiff ℝ 1 (fun x : P × ℝ => Θ x.1) := (hΘ.comp contDiff_fst).of_le (by norm_num)
    have hMb : ContDiffAt ℝ 1 (fun x : P × ℝ => Mb x.1) (l0, 0) := by
      have h1 : ContDiffAt ℝ 2 (db M) (l0, 0) := contDiffAt_db (n := 2) hMC.contDiffAt
      have hin1 : ContDiff ℝ 3 (fun x : P × ℝ => ((x.1, (0 : ℝ)) : P × ℝ)) :=
        contDiff_fst.prodMk contDiff_const
      exact (h1.comp (l0, 0) (hin1.contDiffAt.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))).of_le
        (m := 1) (by norm_num)
    exact (hΦb.inner ℝ (hGQ.contDiffAt.clm_apply hΘ1.contDiffAt)).add
      ((contDiffAt_const.mul contDiffAt_snd).mul
        (hΘ1.contDiffAt.inner ℝ (hMb.clm_apply hΘ1.contDiffAt)))
  obtain ⟨KA, tA, htA, hLA⟩ := hAC.exists_lipschitzOnWith
  obtain ⟨Kβ, tβ, htβ, hLβ⟩ := hβC.exists_lipschitzOnWith
  set B := |β (l0, 0)| + 1
  have hβb : ∀ᶠ x in 𝓝 ((l0, 0) : P × ℝ), |β x| < B :=
    (continuous_abs.continuousAt.comp hβC.continuousAt).eventually_lt continuousAt_const
      (by simp [B])
  -- eventual facts at `(l, s)` near `(l0, 0)`
  have e3 : ∀ᶠ x in 𝓝 ((l0, 0) : P × ℝ),
      ψ (metricExpPair hG hR (Q (x.1, 0), x.2 • Θ x.1)) = (Q (x.1, 0), x.2 • Θ x.1) :=
    eventually_comp_of_continuous
      (g := fun x : P × ℝ => ((Q (x.1, 0), x.2 • Θ x.1) : Ed d × Ed d))
      ((hQ.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk
        (continuous_snd.smul (hΘ.continuous.comp continuous_fst))) (by simp [hp0def]) hleft
  have hballev : ∀ᶠ y in 𝓝 p0, y ∈ ball p0 r := Metric.ball_mem_nhds p0 hr
  have hUev : ∀ᶠ y in 𝓝 p0, y ∈ U := hU.isOpen.mem_nhds hp0
  have e4 : ∀ᶠ x in 𝓝 ((l0, 0) : P × ℝ), dist (c x) p0 < r ∧ c x ∈ U :=
    eventually_comp_of_continuous hcC.continuous (by rw [hc0])
      (hballev.and hUev)
  have e5 : ∀ᶠ x in 𝓝 ((l0, 0) : P × ℝ), ContDiffAt ℝ 3 E2 (x, 0) ∧ ContDiffAt ℝ 3 Φ (x, 0) :=
    eventually_comp_of_continuous hin0.continuous rfl
      ((hE2C.eventually (by simp)).and (hΦC.eventually (by simp)))
  have e6 : ∀ᶠ x in 𝓝 ((l0, 0) : P × ℝ), dist (Q (x.1, 0)) p0 < r ∧
      (ψ (Q (x.1, 0), Q (x.1, 0)) = (Q (x.1, 0), 0) ∧ ContDiffAt ℝ 3 ψ (Q (x.1, 0), Q (x.1, 0)) ∧
        ∀ u : Ed d, fderiv ℝ ψ (Q (x.1, 0), Q (x.1, 0)) (u, 0) =
          (u, -(cometricEquiv hG (Q (x.1, 0))).symm u)) :=
    eventually_comp_of_continuous (g := fun x : P × ℝ => Q (x.1, 0)) (x0 := ((l0, 0) : P × ℝ))
      (y0 := p0) (P := fun y => dist y p0 < r ∧ (ψ (y, y) = (y, 0) ∧ ContDiffAt ℝ 3 ψ (y, y) ∧
        ∀ u : Ed d, fderiv ℝ ψ (y, y) (u, 0) = (u, -(cometricEquiv hG y).symm u)))
      (hQ.continuous.comp (continuous_fst.prodMk continuous_const)) rfl
      (hballev.and hdiag)
  have htA' : ∀ᶠ x in 𝓝 ((l0, 0) : P × ℝ), x ∈ tA := htA
  have htβ' : ∀ᶠ x in 𝓝 ((l0, 0) : P × ℝ), x ∈ tβ := htβ
  have hall := ((htA'.and htβ').and hβb).and (e3.and (e4.and (e5.and e6)))
  rw [nhds_prod_eq] at hall
  obtain ⟨pa, hpa, pb, hpb, hprod⟩ := eventually_prod_iff.1 hall
  obtain ⟨ε, hε, hpbε⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨{l | pa l}, hpa, ε, hε, KA + Kβ * (2 * B), fun l hl s hs => ?_⟩
  obtain ⟨hlV, hlK⟩ := hl
  obtain ⟨hs0, hsε⟩ := hs
  have hsabs : |s| = s := abs_of_pos hs0
  have hPs := hprod hlV (hpbε (y := s) (by rw [Real.dist_eq, sub_zero, hsabs]; exact hsε))
  have hP0 := hprod hlV (hpbε (y := 0) (by simpa using hε))
  obtain ⟨⟨⟨hAs_t, hβs_t⟩, hβs_b⟩, hL, ⟨hcr, hcU⟩, ⟨hE2s, hΦs⟩, -⟩ := hPs
  obtain ⟨⟨⟨hA0_t, hβ0_t⟩, hβ0_b⟩, -, -, ⟨hE20, hΦ0C⟩, hQr, hψpl, hψplC, hDψ⟩ := hP0
  simp only at hL hcr hcU hE2s hΦs hE20 hΦ0C hQr hψpl hψplC hDψ hβs_b hβ0_b
  -- the datum `l`
  obtain ⟨hplU, hθ⟩ := hK l hlK
  set pl := Q (l, 0) with hpldef
  set θ := Θ l with hθdef
  set qf : ℝ → Ed d := fun b => Q (l, b) with hqfdef
  have hqf : ContDiff ℝ 3 qf := hQ.comp (contDiff_const.prodMk contDiff_id)
  set u := deriv qf 0 with hu
  have hθ0 : θ ≠ 0 := by rintro h; rw [h] at hθ; simp [metricHam] at hθ
  have hN := metricNorm_eq_one hθ
  have hD := metricDir_eq_self hθ
  set gu := (cometricEquiv hG pl).symm u with hgudef
  have hGgu : G pl gu = u := by
    rw [← coe_cometricEquiv hG pl]; exact (cometricEquiv hG pl).apply_symm_apply u
  -- values at `s = 0`: `Φ((l, 0), b) = ψ₂(Q (l, b), pl)`
  set φ0 : ℝ → Ed d := fun b => Φ ((l, 0), b) with hφ0def
  have hφ0v : φ0 0 = 0 := by
    simp only [hφ0def, hΦdef, hκ, hc0]; rw [hψpl]
  have hφ0d : HasDerivAt φ0 (-gu) 0 := by
    have hl1 : HasDerivAt (fun b => κ ((l, 0), b)) (u, 0) 0 := by
      simp only [hκ, hc0]
      exact (hqf.differentiable (by norm_num) 0).hasDerivAt.prodMk (hasDerivAt_const 0 _)
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ (pl, pl)) (κ ((l, 0), 0)) := by
      have : κ ((l, 0), 0) = (pl, pl) := by simp [hκ, hc0, hpldef]
      rw [this]; exact (hψplC.differentiableAt (by norm_num)).hasFDerivAt
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := ψ (κ ((l, 0), 0)))).comp_hasDerivAt 0
      (h1.comp_hasDerivAt 0 hl1)
    refine (h2 : HasDerivAt φ0 _ 0).congr_deriv ?_
    rw [ContinuousLinearMap.coe_snd', hDψ]
  have hφ0C : ContDiffAt ℝ 2 φ0 0 :=
    (hΦ0C.of_le (by norm_num)).comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  have hMl : ContDiff ℝ 3 (fun b => M (l, b)) := hMC.comp (contDiff_const.prodMk contDiff_id)
  have hA0 : A (l, 0) = ⟪gu, u⟫ := by
    have h : A (l, 0) = deriv (deriv fun b => E2 ((l, 0), b)) 0 :=
      db_db_eq_deriv (hE20.of_le (by norm_num))
    have h2 := deriv2_half_quad_of_eq_zero hφ0C ((hMl.of_le (by norm_num)).contDiffAt) hφ0v
    rw [hφ0d.deriv] at h2
    rw [h]
    refine h2.trans ?_
    simp only [hMdef]
    rw [map_neg, hGgu, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
  have hΦb0 : db Φ ((l, 0), 0) = -gu :=
    (hasDerivAt_db (hΦ0C.differentiableAt (by norm_num))).unique hφ0d
  have hβ0 : β (l, 0) = -⟪θ, u⟫ := by
    simp only [hβdef, hΦb0, mul_zero, zero_mul, add_zero]
    rw [inner_neg_left, ← hG.symm, hGgu, real_inner_comm]
  -- the datum at `s > 0`
  set cs := c (l, s) with hcsdef
  have hcs : metricExpPair hG hR (pl, s • θ) = (pl, cs) := by
    simp only [metricExpPair, hcsdef, hcdef]
    rw [metricExp_smul hG hR pl θ hs0, hN, hD, mul_one]
  have hΦs0 : Φ ((l, s), 0) = s • θ := by
    have h := hL
    rw [hcs] at h
    change (ψ (Q (l, 0), cs)).2 = s • θ
    rw [h]
  have hcp : cs ≠ pl := by
    intro hcp
    have h := hL
    rw [hcs, hcp, hψpl] at h
    have h2 := congrArg Prod.snd h
    simp only at h2
    exact hθ0 ((smul_eq_zero.1 h2.symm).resolve_left hs0.ne')
  have hF3 := contDiffAt_polarFamily hG hR hU hqf (z := cs) (a := 0) hplU hcU hcp
  set f : ℝ → ℝ := fun b => polarFamily hG hR U qf (cs, b) with hfdef
  have hf2 : ContDiffAt ℝ 2 f 0 :=
    (hF3.of_le (by norm_num)).comp (0 : ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  have hda : da (da (polarFamily hG hR U qf)) (cs, 0) = deriv (deriv f) 0 :=
    da_da_eq_deriv (hF3.of_le (by norm_num))
  have hqb : ∀ᶠ b in 𝓝 (0 : ℝ), dist (qf b) p0 < r ∧ qf b ≠ cs := by
    have ht := hqf.continuous.tendsto 0
    exact (ht.eventually (Metric.isOpen_ball.mem_nhds hQr)).and
      (ht.eventually_ne (Ne.symm hcp))
  have hfe : ∀ᶠ b in 𝓝 (0 : ℝ), f b = metricNorm G (qf b) (Φ ((l, s), b)) := by
    filter_upwards [hqb] with b hb
    have hy : dist ((qf b, cs) : Ed d × Ed d) (p0, p0) < r := by
      rw [Prod.dist_eq]; exact max_lt hb.1 hcr
    exact (hball hy).2.2 (Ne.symm hb.2)
  have hee : (fun b => E2 ((l, s), b)) =ᶠ[𝓝 0] fun b => 1 / 2 * f b ^ 2 := by
    filter_upwards [hfe] with b hb
    rw [hb, metricNorm_sq hG]
  have hf0 : f 0 = s := by
    rw [hfe.self_of_nhds]
    change metricNorm G pl (Φ ((l, s), 0)) = s
    rw [hΦs0, metricNorm_smul pl θ hs0.le, hN, mul_one]
  have hAs : A (l, s) = deriv f 0 ^ 2 + f 0 * deriv (deriv f) 0 := by
    have h1 : A (l, s) = deriv (deriv fun b => E2 ((l, s), b)) 0 :=
      db_db_eq_deriv (hE2s.of_le (by norm_num))
    rw [h1]; exact deriv2_half_sq hf2 hee
  have hd1 : deriv (fun b => E2 ((l, s), b)) 0 = f 0 * deriv f 0 := by
    rw [hee.deriv_eq]
    have h : HasDerivAt (fun b => 1 / 2 * f b ^ 2)
        (1 / 2 * ((2 : ℕ) * f 0 ^ (2 - 1) * deriv f 0)) 0 :=
      ((hf2.differentiableAt (by norm_num)).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    rw [h.deriv]; push_cast; ring
  have hd2 : deriv (fun b => E2 ((l, s), b)) 0 = s * β (l, s) := by
    have hsl := hasDerivAt_db (hΦs.differentiableAt (by norm_num))
    have hMd := hasDerivAt_db ((hMC.differentiable (by norm_num)) (l, 0))
    have h := hasDerivAt_half_quad hsl.differentiableAt hMd.differentiableAt
    have he : (fun b => E2 ((l, s), b)) =
        fun b => 1 / 2 * ⟪Φ ((l, s), b), M (l, b) (Φ ((l, s), b))⟫ := rfl
    rw [he, h.deriv, hsl.deriv, hMd.deriv, hΦs0]
    have hM0 : M (l, 0) = G pl := rfl
    rw [hM0]
    have hsym : ⟪θ, G pl (db Φ ((l, s), 0))⟫ = ⟪db Φ ((l, s), 0), G pl θ⟫ := by
      rw [← hG.symm, real_inner_comm]
    simp only [hβdef, hMbdef, ContinuousLinearMap.map_smul, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsym]
    ring
  have hfd : deriv f 0 = β (l, s) := by
    have h := hd1.symm.trans hd2
    rw [hf0] at h
    exact mul_left_cancel₀ hs0.ne' h
  have hFaa : da (da (polarFamily hG hR U qf)) (cs, 0) = (A (l, s) - β (l, s) ^ 2) / s := by
    rw [hda, eq_div_iff hs0.ne', hAs, hfd, hf0]; ring
  have hlead : yiLead hG Q Θ l = A (l, 0) - β (l, 0) ^ 2 := by
    rw [hA0, hβ0, yiLead]; ring
  change |da (da (polarFamily hG hR U qf)) (cs, 0) - yiLead hG Q Θ l / s| ≤ _
  rw [hFaa, hlead, div_sub_div_same, abs_div, hsabs, div_le_iff₀ hs0]
  have hdist : dist ((l, s) : P × ℝ) (l, 0) = s := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, hsabs]; exact max_eq_right hs0.le
  have hAl : |A (l, s) - A (l, 0)| ≤ KA * s := by
    have := hLA.dist_le_mul _ hAs_t _ hA0_t
    rwa [hdist, Real.dist_eq] at this
  have hβl : |β (l, s) - β (l, 0)| ≤ Kβ * s := by
    have := hLβ.dist_le_mul _ hβs_t _ hβ0_t
    rwa [hdist, Real.dist_eq] at this
  have hbs : |β (l, s) + β (l, 0)| ≤ 2 * B := by
    have := abs_add_le (β (l, s)) (β (l, 0)); linarith
  have hnum : |A (l, s) - β (l, s) ^ 2 - (A (l, 0) - β (l, 0) ^ 2)| ≤
      |A (l, s) - A (l, 0)| + |β (l, s) - β (l, 0)| * |β (l, s) + β (l, 0)| := by
    rw [← abs_mul]
    have h := abs_sub (A (l, s) - A (l, 0)) ((β (l, s) - β (l, 0)) * (β (l, s) + β (l, 0)))
    convert h using 2; ring
  have hKβ : (0 : ℝ) ≤ Kβ := Kβ.2
  have hprod : |β (l, s) - β (l, 0)| * |β (l, s) + β (l, 0)| ≤ Kβ * s * (2 * B) :=
    mul_le_mul hβl hbs (abs_nonneg _) (by positivity)
  nlinarith

/-- **Yi, Lemma 3.1, uniform on a compact set of launch data.** One `ε` and one `C` serve every
`l ∈ K` (compact): `|∂²_a r_{Q(l, a)}(x_l(s))|_{a=0} − (|u_l|²_g − ⟨Θ l, u_l⟩²) / s| ≤ C` for
`s ∈ (0, ε)`, `u_l = ∂_b Q (l, 0)`. This is the form Yi's Props 3.3 and 3.4 use. -/
theorem exists_uniform_bound_hessian_sub_metricPolarCalib {U : Set (Ed d)}
    (hU : IsMetricSimpleOn hG hR U) {Q : P × ℝ → Ed d} (hQ : ContDiff ℝ 3 Q) {Θ : P → Ed d}
    (hΘ : ContDiff ℝ 3 Θ) {K : Set P} (hKc : IsCompact K)
    (hK : ∀ l ∈ K, Q (l, 0) ∈ U ∧ metricHam G (Q (l, 0), Θ l) = 1 / 2) :
    ∃ ε > 0, ∃ C : ℝ, ∀ l ∈ K, ∀ s ∈ Ioo (0 : ℝ) ε,
      |da (da (polarFamily hG hR U (fun b => Q (l, b))))
          ((metricFlow hG hR s (Q (l, 0), Θ l)).1, 0) -
        (⟪(cometricEquiv hG (Q (l, 0))).symm (deriv (fun b => Q (l, b)) 0),
            deriv (fun b => Q (l, b)) 0⟫ - ⟪Θ l, deriv (fun b => Q (l, b)) 0⟫ ^ 2) / s| ≤ C := by
  refine hKc.induction_on (p := fun S => ∃ ε > 0, ∃ C : ℝ, ∀ l ∈ S, ∀ s ∈ Ioo (0 : ℝ) ε,
      |da (da (polarFamily hG hR U (fun b => Q (l, b))))
          ((metricFlow hG hR s (Q (l, 0), Θ l)).1, 0) - yiLead hG Q Θ l / s| ≤ C)
    ⟨1, one_pos, 0, fun l hl => absurd hl (notMem_empty l)⟩ ?_ ?_ ?_
  · rintro S T hST ⟨ε, hε, C, hC⟩
    exact ⟨ε, hε, C, fun l hl => hC l (hST hl)⟩
  · rintro S T ⟨ε1, hε1, C1, hC1⟩ ⟨ε2, hε2, C2, hC2⟩
    refine ⟨min ε1 ε2, lt_min hε1 hε2, max C1 C2, fun l hl s hs => ?_⟩
    rcases hl with hl | hl
    · exact (hC1 l hl s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩).trans (le_max_left _ _)
    · exact (hC2 l hl s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩).trans (le_max_right _ _)
  · intro l0 hl0
    obtain ⟨V, hV, ε, hε, C, hC⟩ :=
      exists_nhds_bound_hessian_sub_metricPolarCalib hG hR hU hQ hΘ hK hl0
    exact ⟨V ∩ K, by rw [inter_comm]; exact inter_mem_nhdsWithin K hV, ε, hε, C, hC⟩

end Uniform

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
