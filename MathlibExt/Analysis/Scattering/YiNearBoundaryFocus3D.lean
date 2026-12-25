/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiBoundarySetting3D

/-!
# Yi's Proposition 3.3: a focus time near the boundary (BR3, rung T2d)

Setting (Yi, arXiv 2612.02842, §3): two simple cometrics `G1`, `G2` on one open `U`, a region
`M ⊆ U`, and a `C³` chart `φ : ℝ^m → ℝ^d` of the boundary `Σ` (in Yi `m = 2`, `d = 3`) over a
compact set `K` of parameters. At `p = φ w` the unit inward conormals `ν1 w`, `ν2 w` of the two
metrics vanish on `T_pΣ = range Dφ(w)`, and the two induced boundary metrics agree:
`|Dφ(w) v|²_{g1} = |Dφ(w) v|²_{g2}` (Yi's hypothesis of Theorem 1).

For `x = x_p(t)`, the point at `G1`-distance `t` on the inward normal geodesic, the matched ray
of `G2` is the inward normal geodesic `y(s)` of `G2` (the tangential part of `ν1` is `0`, so is
that of `ν2`). Then:

* `yi_prop33_definite`: one `t₀ > 0` for all `w ∈ K`: for `t ∈ (0, t₀)` the chart Hessian of
  `R(x_p(t), y(s), ·)` at `p` is positive definite at `s = t/2` and negative definite at `s = 2t`.
  Route: Lemma 3.1 uniform in the launch data (`exists_uniform_bound_hessian_sub_metricPolarCalib`)
  for both metrics; the leading terms are `h(u)/s` and `h(u)/t` with the same `h` (equal induced
  metrics, `⟨ν, u⟩ = 0`), and `h(u) ≥ c₀ |v|²` on `K` by compactness.
* `yi_prop33_focus`: adding Yi's condition (ii) (`YiCondII`, semidefinite chart Hessian of `R`
  at every critical point with `x, y ∈ M`) and the collar hypothesis that the normal geodesics
  stay in `M` for a uniform time, there is a focus time `s* ∈ (t/2, 2t)`: the chart Hessian
  vanishes there, is positive definite before and negative definite after; and `p` is a critical
  point of `R(x_p(t), y(s), ·)` on `T_pΣ` for every `s` of the ray (Yi's Prop 3.3).

This is a machine check of Yi's Proposition 3.3 under Yi's condition. It does not show that any
metric satisfies the condition. Not derived here: the collar hypothesis (`hMray`) from strict
convexity, and the global (all of `Σ`) form, which follows by covering compact `Σ` with finitely
many charts.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open EikonalHessian MathlibExt.Analysis.Calculus.FocusTime

variable {d m : ℕ}

/-! ## Auxiliary facts for one metric -/

section Aux

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Legendre lower bound** for the metric `g = G⁻¹`: `2⟪η, u⟫ − ⟪η, G η⟫ ≤ |u|²_g`. -/
lemma two_inner_sub_le_metric (p u η : Ed d) :
    2 * ⟪η, u⟫ - ⟪η, G p η⟫ ≤ ⟪(cometricEquiv hG p).symm u, u⟫ := by
  set gu := (cometricEquiv hG p).symm u
  have hGgu : G p gu = u := by
    rw [← coe_cometricEquiv hG p]; exact (cometricEquiv hG p).apply_symm_apply u
  have h0 := inner_cometric_nonneg hG p (gu - η)
  have e1 := hG.symm p η gu
  rw [hGgu] at e1
  have e2 := real_inner_comm (G p η) gu
  have e3 := real_inner_comm gu u
  simp only [map_sub, inner_sub_left, inner_sub_right, hGgu] at h0
  linarith

/-- `|u|²_g ≥ |u|² / M` when `‖G p‖ ≤ M`. -/
lemma norm_sq_div_le_metric {p u : Ed d} {M : ℝ} (hM : 0 < M) (hGp : ‖G p‖ ≤ M) :
    ‖u‖ ^ 2 / M ≤ ⟪(cometricEquiv hG p).symm u, u⟫ := by
  have h := two_inner_sub_le_metric hG p u ((1 / M) • u)
  have hGu : ⟪u, G p u⟫ ≤ M * ‖u‖ ^ 2 := by
    calc ⟪u, G p u⟫ ≤ ‖u‖ * ‖G p u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖G p‖ * ‖u‖) := by gcongr; exact (G p).le_opNorm u
      _ ≤ ‖u‖ * (M * ‖u‖) := by gcongr
      _ = M * ‖u‖ ^ 2 := by ring
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h
  have hM' : 0 ≤ 1 / M := by positivity
  have hb : 1 / M * (1 / M * ⟪u, G p u⟫) ≤ 1 / M * (1 / M * (M * ‖u‖ ^ 2)) := by gcongr
  have e : 1 / M * (1 / M * (M * ‖u‖ ^ 2)) = ‖u‖ ^ 2 / M := by field_simp
  have e' : 2 * (1 / M * ‖u‖ ^ 2) - ‖u‖ ^ 2 / M = ‖u‖ ^ 2 / M := by ring
  linarith

/-- A unit covector is nonzero. -/
lemma ne_zero_of_metricHam {p θ : Ed d} (hθ : metricHam G (p, θ) = 1 / 2) : θ ≠ 0 := by
  rintro rfl
  simp [metricHam] at hθ

/-- `exp_p(s θ)` is the time-`s` point of the unit geodesic from `(p, θ)`. -/
lemma metricExp_smul_unit {p θ : Ed d} (hθ : metricHam G (p, θ) = 1 / 2) {s : ℝ} (hs : 0 < s) :
    metricExp hG hR p (s • θ) = (metricFlow hG hR s (p, θ)).1 := by
  rw [metricExp_smul hG hR p θ hs, metricNorm_eq_one hθ, metricDir_eq_self hθ, mul_one]

/-- If the unit geodesic from `(p, θ)` stays in `U` on `[0, τ]`, then `τ θ` is in the punctured
exp domain of `p` in `U`. -/
lemma smul_mem_metricPolarDomain_of_flow {U : Set (Ed d)} {p θ : Ed d}
    (hθ : metricHam G (p, θ) = 1 / 2) {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ s ∈ Icc (0 : ℝ) τ, (metricFlow hG hR s (p, θ)).1 ∈ U) :
    τ • θ ∈ metricPolarDomain hG hR p U := by
  refine ⟨smul_ne_zero hτ.ne' (ne_zero_of_metricHam hθ), fun s hs => ?_⟩
  rw [smul_smul, metricExp_smul_unit hG hR hθ (mul_pos hs.1 hτ)]
  exact h _ ⟨(mul_pos hs.1 hτ).le, by nlinarith [hs.2]⟩

/-- **Uniform time in `U`** (tube lemma): for a continuous family of data `f l` over a compact
`K` with base points in the open `U`, one `τ > 0` keeps every geodesic in `U` on `[0, τ]`. -/
lemma exists_flow_mem_open {U : Set (Ed d)} (hUo : IsOpen U) {P : Type*} [TopologicalSpace P]
    {K : Set P} (hK : IsCompact K) {f : P → Phase d} (hf : Continuous f)
    (hKU : ∀ l ∈ K, (f l).1 ∈ U) :
    ∃ τ > 0, ∀ l ∈ K, ∀ s ∈ Icc (0 : ℝ) τ, (metricFlow hG hR s (f l)).1 ∈ U := by
  have hF : Continuous fun z : P × ℝ => (metricFlow hG hR z.2 (f z.1)).1 :=
    (contDiff_metricFlow_fst hG hR 0).continuous.comp
      ((hf.comp continuous_fst).prodMk continuous_snd)
  have hW := hUo.preimage hF
  have hsub : K ×ˢ ({0} : Set ℝ) ⊆ (fun z : P × ℝ => (metricFlow hG hR z.2 (f z.1)).1) ⁻¹' U := by
    rintro ⟨l, s⟩ ⟨hl, hs⟩
    rw [mem_singleton_iff] at hs
    subst hs
    simpa [metricFlow_zero] using hKU l hl
  obtain ⟨u, v, -, hv, hKu, h0v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hW hsub
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨r / 2, by positivity, fun l hl s hs => ?_⟩
  have hsv : s ∈ v := hrv (by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]; linarith [hs.2])
  exact huv (Set.mk_mem_prod (hKu hl) hsv)

end Aux

/-! ## The shifted chart and the Hessian of `R` -/

/-- The chart `φ` re-centred at the parameter `w`. -/
def shiftChart (φ : Ed m → Ed d) (w : Ed m) : Ed m → Ed d := fun v => φ (w + v)

@[simp] lemma shiftChart_zero (φ : Ed m → Ed d) (w : Ed m) : shiftChart φ w 0 = φ w := by
  simp [shiftChart]

lemma contDiff_shiftChart {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ) (w : Ed m) :
    ContDiff ℝ 3 (shiftChart φ w) :=
  hφ.comp (contDiff_const.add contDiff_id)

lemma fderiv_shiftChart_zero (φ : Ed m → Ed d) (w : Ed m) :
    fderiv ℝ (shiftChart φ w) 0 = fderiv ℝ φ w := by
  change fderiv ℝ (fun x => φ (w + x)) 0 = _
  rw [fderiv_comp_add_left, add_zero]

section Two

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2)
  {R : ℝ} (hR : 0 < R)

lemma yiQ_smul (U : Set (Ed d)) (φ : Ed m → Ed d) (p θ x : Ed d) (s c : ℝ) (v : Ed m) :
    yiQ hG1 hG2 hR U φ p θ x s (c • v) = c ^ 2 * yiQ hG1 hG2 hR U φ p θ x s v := by
  simp only [yiQ, chartHess_smul]; ring

/-- The chart Hessian of `R(x, y, ·)` at `p = φ 0` is `yiQ` (both distance terms are `C³`). -/
lemma chartHess_yiR_eq_yiQ {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ) {p θ x : Ed d}
    (hp : φ 0 = p) (hpU : p ∈ U) (hx : x ∈ U) (hxp : x ≠ p) {s : ℝ}
    (hy : (metricFlow hG2 hR s (p, θ)).1 ∈ U) (hyp : (metricFlow hG2 hR s (p, θ)).1 ≠ p)
    (v : Ed m) :
    fderiv ℝ (fderiv ℝ (fun v' => yiR hG1 hG2 hR U x (metricFlow hG2 hR s (p, θ)).1 (φ v'))) 0
        v v = yiQ hG1 hG2 hR U φ p θ x s v := by
  set y := (metricFlow hG2 hR s (p, θ)).1
  have hφ0 : φ 0 ∈ U := hp ▸ hpU
  have h2 := contDiffAt_chartRadius hG2 hR hU2 hφ hφ0 hy (hp ▸ hyp)
  have h1 := contDiffAt_chartRadius hG1 hR hU1 hφ hφ0 hx (hp ▸ hxp)
  set f2 := fun w => metricPolarCalib hG2 hR U (φ w) y
  set f1 := fun w => metricPolarCalib hG1 hR U (φ w) x
  have hfun : (fun v' => yiR hG1 hG2 hR U x y (φ v')) = fun w => f2 w - f1 w := rfl
  have hev : fderiv ℝ (fun w => f2 w - f1 w) =ᶠ[𝓝 0] fun w => fderiv ℝ f2 w - fderiv ℝ f1 w := by
    filter_upwards [h2.eventually (by simp), h1.eventually (by simp)] with w hw2 hw1
    exact fderiv_sub (hw2.differentiableAt (by norm_num)) (hw1.differentiableAt (by norm_num))
  have d2 : DifferentiableAt ℝ (fderiv ℝ f2) 0 :=
    (h2.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have d1 : DifferentiableAt ℝ (fderiv ℝ f1) 0 :=
    (h1.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  rw [hfun, hev.fderiv_eq,
    show (fun w => fderiv ℝ f2 w - fderiv ℝ f1 w) = fderiv ℝ f2 - fderiv ℝ f1 from rfl,
    fderiv_sub d2 d1]
  rfl

/-! ## Yi's condition (ii) in a chart -/

/-- **Yi's condition (ii)** on the chart `φ` over `K`: at every `p = φ w` (`w ∈ K`) and all
`x, y ∈ M \ {p}` such that `p` is a critical point of `R(x, y, ·)` along `T_pΣ = range Dφ(w)`,
the chart Hessian of `R(x, y, ·)` at `p` is semidefinite. (At a critical point the chart Hessian
is Yi's `Hess_Σ R`, independent of the chart:
`CriticalHessianChart.hessian_reparam_of_critical`.) -/
def YiCondII (U M : Set (Ed d)) (φ : Ed m → Ed d) (K : Set (Ed m)) : Prop :=
  ∀ w ∈ K, ∀ x ∈ M, ∀ y ∈ M, x ≠ φ w → y ≠ φ w →
    (∀ v, fderiv ℝ (yiR hG1 hG2 hR U x y) (φ w) (fderiv ℝ φ w v) = 0) →
    (∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (fun v' => yiR hG1 hG2 hR U x y (shiftChart φ w v'))) 0 v v) ∨
      (∀ v, fderiv ℝ (fderiv ℝ (fun v' => yiR hG1 hG2 hR U x y (shiftChart φ w v'))) 0 v v ≤ 0)

/-! ## Proposition 3.3 -/

/-- **Yi, Proposition 3.3, definiteness part.** On normal rays near the boundary, the chart
Hessian of `R(x_p(t), y(s), ·)` is positive definite at `s = t/2` and negative definite at
`s = 2t`, for `t ∈ (0, t₀)`, one `t₀` for all `w ∈ K`. -/
theorem yi_prop33_definite {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ)
    {ν1 ν2 : Ed m → Ed d} (hν1 : ContDiff ℝ 3 ν1) (hν2 : ContDiff ℝ 3 ν2)
    {K : Set (Ed m)} (hK : IsCompact K) (hKU : ∀ w ∈ K, φ w ∈ U)
    (hunit1 : ∀ w ∈ K, metricHam G1 (φ w, ν1 w) = 1 / 2)
    (hunit2 : ∀ w ∈ K, metricHam G2 (φ w, ν2 w) = 1 / 2)
    (hcon1 : ∀ w ∈ K, ∀ v, ⟪ν1 w, fderiv ℝ φ w v⟫ = 0)
    (hcon2 : ∀ w ∈ K, ∀ v, ⟪ν2 w, fderiv ℝ φ w v⟫ = 0)
    (hinj : ∀ w ∈ K, ∀ v, v ≠ 0 → fderiv ℝ φ w v ≠ 0)
    (hbdry : ∀ w ∈ K, ∀ v,
      ⟪(cometricEquiv hG1 (φ w)).symm (fderiv ℝ φ w v), fderiv ℝ φ w v⟫ =
        ⟪(cometricEquiv hG2 (φ w)).symm (fderiv ℝ φ w v), fderiv ℝ φ w v⟫) :
    ∃ t₀ > 0, ∀ w ∈ K, ∀ t ∈ Ioo 0 t₀,
      PosDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ν2 w)
        (metricFlow hG1 hR t (φ w, ν1 w)).1 (t / 2)) ∧
      NegDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ν2 w)
        (metricFlow hG1 hR t (φ w, ν1 w)).1 (2 * t)) := by
  -- the launch-data family: `l = (w, v)`, base curve `a ↦ φ (w + a v)`
  set Q : (Ed m × Ed m) × ℝ → Ed d := fun z => φ (z.1.1 + z.2 • z.1.2) with hQdef
  have hQ : ContDiff ℝ 3 Q :=
    hφ.comp ((contDiff_fst.comp contDiff_fst).add
      (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))
  set K' : Set (Ed m × Ed m) := K ×ˢ sphere (0 : Ed m) 1
  have hK'c : IsCompact K' := hK.prod (isCompact_sphere 0 1)
  have hQ0 : ∀ l : Ed m × Ed m, Q (l, 0) = φ l.1 := fun l => by simp [Q]
  have hK1 : ∀ l ∈ K', Q (l, 0) ∈ U ∧ metricHam G1 (Q (l, 0), ν1 l.1) = 1 / 2 := fun l hl => by
    rw [hQ0]; exact ⟨hKU _ hl.1, hunit1 _ hl.1⟩
  have hK2 : ∀ l ∈ K', Q (l, 0) ∈ U ∧ metricHam G2 (Q (l, 0), ν2 l.1) = 1 / 2 := fun l hl => by
    rw [hQ0]; exact ⟨hKU _ hl.1, hunit2 _ hl.1⟩
  obtain ⟨ε1, hε1, C1, hC1⟩ := exists_uniform_bound_hessian_sub_metricPolarCalib hG1 hR hU1 hQ
    (hν1.comp contDiff_fst) hK'c hK1
  obtain ⟨ε2, hε2, C2, hC2⟩ := exists_uniform_bound_hessian_sub_metricPolarCalib hG2 hR hU2 hQ
    (hν2.comp contDiff_fst) hK'c hK2
  -- one time `τ` for which both normal rays stay in `U`
  obtain ⟨τ1, hτ1, hτ1U⟩ := exists_flow_mem_open hG1 hR hU1.isOpen hK
    (f := fun w => (φ w, ν1 w)) (hφ.continuous.prodMk hν1.continuous) hKU
  obtain ⟨τ2, hτ2, hτ2U⟩ := exists_flow_mem_open hG2 hR hU2.isOpen hK
    (f := fun w => (φ w, ν2 w)) (hφ.continuous.prodMk hν2.continuous) hKU
  -- a uniform lower bound for `h(Dφ(w) v)` on `K'`
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn
    (hG1.smooth.continuous.comp hφ.continuous).continuousOn
  set M := max M0 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcontD : Continuous fun l : Ed m × Ed m => ‖fderiv ℝ φ l.1 l.2‖ :=
    (((hφ.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd).norm
  obtain ⟨b, hb, hbK⟩ : ∃ b > 0, ∀ l ∈ K', b ≤ ‖fderiv ℝ φ l.1 l.2‖ := by
    rcases K'.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨l0, hl0, hmin⟩ := hK'c.exists_isMinOn h hcontD.continuousOn
      have hv0 : l0.2 ≠ 0 := by
        intro h0; have := hl0.2; rw [h0, mem_sphere, dist_self] at this; norm_num at this
      exact ⟨_, norm_pos_iff.2 (hinj _ hl0.1 _ hv0), fun l hl => hmin hl⟩
  set c0 := b ^ 2 / M
  have hc0 : 0 < c0 := by positivity
  have hlow : ∀ l ∈ K', c0 ≤ ⟪(cometricEquiv hG1 (φ l.1)).symm (fderiv ℝ φ l.1 l.2),
      fderiv ℝ φ l.1 l.2⟫ := by
    intro l hl
    have hGM : ‖G1 (φ l.1)‖ ≤ M := (hM0 _ hl.1).trans (le_max_left _ _)
    refine le_trans ?_ (norm_sq_div_le_metric hG1 hM hGM)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hb.le (hbK l hl) 2) hM.le
  set A := max C1 0 + max C2 0 + 1
  have hA : 0 < A := by positivity
  refine ⟨min (min ε1 (ε2 / 2)) (min (min τ1 τ2 / 2) (c0 / (2 * A))), by positivity, ?_⟩
  intro w hw t ht
  have htε1 : t < ε1 := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htε2 : t < ε2 / 2 := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htτ : t < min τ1 τ2 / 2 := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htc : t < c0 / (2 * A) := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ht0 := ht.1
  set p := φ w
  set x := (metricFlow hG1 hR t (p, ν1 w)).1
  have hpU := hKU w hw
  have hτ1θ : τ1 • ν1 w ∈ metricPolarDomain hG1 hR p U :=
    smul_mem_metricPolarDomain_of_flow hG1 hR (hunit1 w hw) hτ1 (hτ1U w hw)
  have hτ2θ : τ2 • ν2 w ∈ metricPolarDomain hG2 hR p U :=
    smul_mem_metricPolarDomain_of_flow hG2 hR (hunit2 w hw) hτ2 (hτ2U w hw)
  have hmin1 : min τ1 τ2 ≤ τ1 := min_le_left _ _
  have hmin2 : min τ1 τ2 ≤ τ2 := min_le_right _ _
  have hxr := ray_mem hG1 hR hU1 hpU (hunit1 w hw) hτ1 hτ1θ (s := t) ⟨ht0, by linarith⟩
  have hya := ray_mem hG2 hR hU2 hpU (hunit2 w hw) hτ2 hτ2θ (s := t / 2)
    ⟨by positivity, by linarith⟩
  have hyb := ray_mem hG2 hR hU2 hpU (hunit2 w hw) hτ2 hτ2θ (s := 2 * t)
    ⟨by positivity, by linarith⟩
  have hφw := contDiff_shiftChart hφ w
  have hφw0 : shiftChart φ w 0 ∈ U := by rw [shiftChart_zero]; exact hpU
  -- the two Lemma 3.1 bounds, for a unit vector `v`
  have hunitbd : ∀ v : Ed m, ‖v‖ = 1 →
      0 < yiQ hG1 hG2 hR U (shiftChart φ w) p (ν2 w) x (t / 2) v ∧
        yiQ hG1 hG2 hR U (shiftChart φ w) p (ν2 w) x (2 * t) v < 0 := by
    intro v hv
    have hl : (w, v) ∈ K' := ⟨hw, by simpa using hv⟩
    have hcurve : (fun b => Q ((w, v), b)) = fun a => shiftChart φ w (a • v) := rfl
    have hu : deriv (fun b => Q ((w, v), b)) 0 = fderiv ℝ φ w v := by
      rw [hcurve, deriv_comp_smul_zero hφw, fderiv_shiftChart_zero]
    obtain ⟨h, hhdef⟩ : ∃ h, h = ⟪(cometricEquiv hG1 p).symm (fderiv ℝ φ w v), fderiv ℝ φ w v⟫ :=
      ⟨_, rfl⟩
    have hh : c0 ≤ h := by
      have := hlow (w, v) hl
      simp only at this
      rw [hhdef]; exact this
    have hlead1 : ⟪(cometricEquiv hG1 (Q ((w, v), 0))).symm (deriv (fun b => Q ((w, v), b)) 0),
        deriv (fun b => Q ((w, v), b)) 0⟫ - ⟪ν1 (w, v).1, deriv (fun b => Q ((w, v), b)) 0⟫ ^ 2
        = h := by
      rw [hu, hQ0]; simp only; rw [hcon1 w hw v, hhdef]; ring
    have hlead2 : ⟪(cometricEquiv hG2 (Q ((w, v), 0))).symm (deriv (fun b => Q ((w, v), b)) 0),
        deriv (fun b => Q ((w, v), b)) 0⟫ - ⟪ν2 (w, v).1, deriv (fun b => Q ((w, v), b)) 0⟫ ^ 2
        = h := by
      rw [hu, hQ0]; simp only; rw [hcon2 w hw v, ← hbdry w hw v, hhdef]; ring
    have hconv : ∀ (G : Ed d → Ed d →L[ℝ] Ed d) (hG : IsCometric G),
        IsMetricSimpleOn hG hR U → ∀ z, z ∈ U → z ≠ p →
        da (da (polarFamily hG hR U (fun b => Q ((w, v), b)))) (z, 0) =
          chartHess hG hR U (shiftChart φ w) z v := by
      intro G hG hU z hz hzp
      rw [hcurve]
      exact da_da_polarFamily_eq_chartHess hG hR hU hφw hφw0 hz
        (by rw [shiftChart_zero]; exact hzp) v
    have e1 := hC1 (w, v) hl t ⟨ht0, htε1⟩
    have e2a := hC2 (w, v) hl (t / 2) ⟨by positivity, by linarith⟩
    have e2b := hC2 (w, v) hl (2 * t) ⟨by positivity, by linarith⟩
    simp only [Function.comp_apply] at e1 e2a e2b
    rw [hlead1] at e1
    rw [hlead2] at e2a e2b
    simp only [hQ0] at e1 e2a e2b
    rw [hconv G1 hG1 hU1 _ hxr.2.1 hxr.2.2] at e1
    rw [hconv G2 hG2 hU2 _ hya.2.1 hya.2.2] at e2a
    rw [hconv G2 hG2 hU2 _ hyb.2.1 hyb.2.2] at e2b
    rw [abs_le] at e1 e2a e2b
    have hC1A : C1 ≤ max C1 0 := le_max_left _ _
    have hC2A : C2 ≤ max C2 0 := le_max_left _ _
    have hC1n : 0 ≤ max C1 0 := le_max_right _ _
    have hC2n : 0 ≤ max C2 0 := le_max_right _ _
    have hht : c0 / t ≤ h / t := div_le_div_of_nonneg_right hh ht0.le
    have hct : 2 * A < c0 / t := by
      rw [lt_div_iff₀ ht0]; rw [lt_div_iff₀ (by positivity)] at htc; linarith
    have hhalf : h / (t / 2) = 2 * (h / t) := by field_simp
    have hdbl : h / (2 * t) = (h / t) / 2 := by field_simp
    simp only [yiQ]
    constructor
    · nlinarith
    · nlinarith
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hv' : v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hu1 : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    rw [hv', yiQ_smul]
    exact mul_pos (by positivity) (hunitbd _ hu1).1
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hv' : v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hu1 : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    rw [hv', yiQ_smul]
    exact mul_neg_of_pos_of_neg (by positivity) (hunitbd _ hu1).2

/-- **Yi, Proposition 3.3.** Under Yi's condition (ii) and the collar hypothesis `hMray` (the
inward normal geodesics of both metrics stay in `M` for a uniform time), there is `t₀ > 0` such
that for every `w ∈ K` and `t ∈ (0, t₀)`, with `p = φ w` and `x = x_p(t)`:
* `p` is a critical point of `R(x, y(s), ·)` along `T_pΣ` for every `s ∈ (0, 2t]`, and
* there is a focus time `s₀ ∈ (t/2, 2t)`: the chart Hessian of `R(x, y(s₀), ·)` at `p` vanishes,
  it is positive definite for `s ∈ (0, s₀)` and negative definite for `s ∈ (s₀, 2t]`. -/
theorem yi_prop33_focus (hm : 0 < m) {U M : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ)
    {ν1 ν2 : Ed m → Ed d} (hν1 : ContDiff ℝ 3 ν1) (hν2 : ContDiff ℝ 3 ν2)
    {K : Set (Ed m)} (hK : IsCompact K) (hKU : ∀ w ∈ K, φ w ∈ U)
    (hunit1 : ∀ w ∈ K, metricHam G1 (φ w, ν1 w) = 1 / 2)
    (hunit2 : ∀ w ∈ K, metricHam G2 (φ w, ν2 w) = 1 / 2)
    (hcon1 : ∀ w ∈ K, ∀ v, ⟪ν1 w, fderiv ℝ φ w v⟫ = 0)
    (hcon2 : ∀ w ∈ K, ∀ v, ⟪ν2 w, fderiv ℝ φ w v⟫ = 0)
    (hinj : ∀ w ∈ K, ∀ v, v ≠ 0 → fderiv ℝ φ w v ≠ 0)
    (hbdry : ∀ w ∈ K, ∀ v,
      ⟪(cometricEquiv hG1 (φ w)).symm (fderiv ℝ φ w v), fderiv ℝ φ w v⟫ =
        ⟪(cometricEquiv hG2 (φ w)).symm (fderiv ℝ φ w v), fderiv ℝ φ w v⟫)
    (hMray : ∃ τM > 0, ∀ w ∈ K, ∀ s ∈ Ioc 0 τM,
      (metricFlow hG1 hR s (φ w, ν1 w)).1 ∈ M ∧ (metricFlow hG2 hR s (φ w, ν2 w)).1 ∈ M)
    (hII : YiCondII hG1 hG2 hR U M φ K) :
    ∃ t₀ > 0, ∀ w ∈ K, ∀ t ∈ Ioo 0 t₀,
      (∀ s ∈ Ioc 0 (2 * t), ∀ v, fderiv ℝ (yiR hG1 hG2 hR U (metricFlow hG1 hR t (φ w, ν1 w)).1
          (metricFlow hG2 hR s (φ w, ν2 w)).1) (φ w) (fderiv ℝ φ w v) = 0) ∧
      ∃ s₀ ∈ Ioo (t / 2) (2 * t),
        (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ν2 w)
          (metricFlow hG1 hR t (φ w, ν1 w)).1 s₀ v = 0) ∧
        (∀ s ∈ Ioo 0 s₀, PosDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ν2 w)
          (metricFlow hG1 hR t (φ w, ν1 w)).1 s)) ∧
        ∀ s ∈ Ioc s₀ (2 * t), NegDef (yiQ hG1 hG2 hR U (shiftChart φ w) (φ w) (ν2 w)
          (metricFlow hG1 hR t (φ w, ν1 w)).1 s) := by
  obtain ⟨t1, ht1, hdef⟩ := yi_prop33_definite hG1 hG2 hR hU1 hU2 hφ hν1 hν2 hK hKU hunit1
    hunit2 hcon1 hcon2 hinj hbdry
  obtain ⟨τ1, hτ1, hτ1U⟩ := exists_flow_mem_open hG1 hR hU1.isOpen hK
    (f := fun w => (φ w, ν1 w)) (hφ.continuous.prodMk hν1.continuous) hKU
  obtain ⟨τ2, hτ2, hτ2U⟩ := exists_flow_mem_open hG2 hR hU2.isOpen hK
    (f := fun w => (φ w, ν2 w)) (hφ.continuous.prodMk hν2.continuous) hKU
  obtain ⟨τM, hτM, hMr⟩ := hMray
  set T := min (min τ1 τ2) τM
  have hT : 0 < T := by positivity
  have hT1 : T ≤ τ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hT2 : T ≤ τ2 := (min_le_left _ _).trans (min_le_right _ _)
  have hTM : T ≤ τM := min_le_right _ _
  refine ⟨min t1 (T / 2), by positivity, fun w hw t ht => ?_⟩
  have ht0 := ht.1
  have htt1 : t < t1 := ht.2.trans_le (min_le_left _ _)
  have htT : t < T / 2 := ht.2.trans_le (min_le_right _ _)
  set p := φ w
  set x := (metricFlow hG1 hR t (p, ν1 w)).1
  have hpU := hKU w hw
  have hτ1θ : τ1 • ν1 w ∈ metricPolarDomain hG1 hR p U :=
    smul_mem_metricPolarDomain_of_flow hG1 hR (hunit1 w hw) hτ1 (hτ1U w hw)
  have hτ2θ : τ2 • ν2 w ∈ metricPolarDomain hG2 hR p U :=
    smul_mem_metricPolarDomain_of_flow hG2 hR (hunit2 w hw) hτ2 (hτ2U w hw)
  have hTθ : T • ν2 w ∈ metricPolarDomain hG2 hR p U :=
    smul_mem_metricPolarDomain_of_flow hG2 hR (hunit2 w hw) hT
      (fun s hs => hτ2U w hw s ⟨hs.1, hs.2.trans hT2⟩)
  have hxr := ray_mem hG1 hR hU1 hpU (hunit1 w hw) hτ1 hτ1θ (s := t) ⟨ht0, by linarith⟩
  have hxM : x ∈ M := (hMr w hw t ⟨ht0, by linarith⟩).1
  have hyr : ∀ s ∈ Ioc 0 T, s • ν2 w ∈ metricPolarDomain hG2 hR p U ∧
      (metricFlow hG2 hR s (p, ν2 w)).1 ∈ U ∧ (metricFlow hG2 hR s (p, ν2 w)).1 ≠ p :=
    fun s hs => ray_mem hG2 hR hU2 hpU (hunit2 w hw) hτ2 hτ2θ ⟨hs.1, hs.2.trans hT2⟩
  -- criticality along the matched (normal) ray
  have hinit : metricInitCovector hG1 hR U p x = ν1 w := by
    have := metricInitCovector_ray hG1 hR hU1 hpU (hunit1 w hw) ht0 hxr.1
    rwa [metricExp_smul_unit hG1 hR (hunit1 w hw) ht0] at this
  have hmatch : ∀ u ∈ range (fderiv ℝ φ w), ⟪metricInitCovector hG1 hR U p x - ν2 w, u⟫ = 0 := by
    rintro _ ⟨v, rfl⟩
    rw [hinit, inner_sub_left, hcon1 w hw v, hcon2 w hw v, sub_zero]
  have hcrit : ∀ s ∈ Ioc 0 T, ∀ v, fderiv ℝ (yiR hG1 hG2 hR U x
      (metricFlow hG2 hR s (p, ν2 w)).1) p (fderiv ℝ φ w v) = 0 := by
    intro s hs v
    have h := (yiR_critical_along_matchedRay hG1 hG2 hR hU1 hU2 hpU hxr.2.1 hxr.2.2
      (hunit2 w hw) hmatch hs.1 (hyr s hs).1).2 _ ⟨v, rfl⟩
    rwa [metricExp_smul_unit hG2 hR (hunit2 w hw) hs.1] at h
  -- Yi's condition (ii) along the ray
  have hφw := contDiff_shiftChart hφ w
  have hsemi : ∀ s ∈ Ioo 0 T,
      (∀ v, 0 ≤ yiQ hG1 hG2 hR U (shiftChart φ w) p (ν2 w) x s v) ∨
        (∀ v, yiQ hG1 hG2 hR U (shiftChart φ w) p (ν2 w) x s v ≤ 0) := by
    intro s hs
    have hy := hyr s ⟨hs.1, hs.2.le⟩
    have hyM : (metricFlow hG2 hR s (p, ν2 w)).1 ∈ M := (hMr w hw s ⟨hs.1, hs.2.le.trans hTM⟩).2
    have hH := fun v => chartHess_yiR_eq_yiQ hG1 hG2 hR hU1 hU2 hφw (shiftChart_zero φ w) hpU
      hxr.2.1 hxr.2.2 hy.2.1 hy.2.2 v
    rcases hII w hw x hxM _ hyM hxr.2.2 hy.2.2 (hcrit s ⟨hs.1, hs.2.le⟩) with h | h
    · exact Or.inl fun v => (hH v) ▸ h v
    · exact Or.inr fun v => (hH v) ▸ h v
  have htr : ∀ v, v ≠ 0 → fderiv ℝ (shiftChart φ w) 0 v ∉ Submodule.span ℝ {G2 p (ν2 w)} := by
    intro v hv hmem
    rw [fderiv_shiftChart_zero] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have h1 : ⟪ν2 w, G2 p (ν2 w)⟫ = 1 := by
      have := hunit2 w hw; simp only [metricHam] at this; linarith
    have h0 := hcon2 w hw v
    rw [← hc, real_inner_smul_right, h1, mul_one] at h0
    apply hinj w hw v hv
    rw [← hc, h0, zero_smul]
  have hdich := yi_prop31_focus_dichotomy hG1 hG2 hR hU2 hφw (shiftChart_zero φ w) hpU
    (hunit2 w hw) hT hTθ htr hsemi
  obtain ⟨hPD, hND⟩ := hdef w hw t ⟨ht0, htt1⟩
  set v0 : Ed m := EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)
  have hv0 : v0 ≠ 0 := by
    intro h
    have := congrArg (fun f : Ed m => f ⟨0, hm⟩) h
    simp [v0] at this
  have h2tT : 2 * t < T := by linarith
  refine ⟨fun s hs v => hcrit s ⟨hs.1, hs.2.trans h2tT.le⟩ v, ?_⟩
  rcases hdich with hall | ⟨s₀, hs₀, hz, hbefore, hafter⟩
  · exact absurd ((hall (2 * t) ⟨by positivity, h2tT⟩) v0 hv0) (not_lt.2 (hND v0 hv0).le)
  · refine ⟨s₀, ⟨?_, ?_⟩, hz, hbefore, fun s hs => hafter s ⟨hs.1, hs.2.trans_lt h2tT⟩⟩
    · by_contra hle
      rw [not_lt] at hle
      rcases hle.lt_or_eq with hlt | heq
      · exact absurd (hPD v0 hv0) (not_lt.2 ((hafter (t / 2) ⟨hlt, by linarith⟩) v0 hv0).le)
      · have := hz v0 hv0; rw [heq] at this; linarith [hPD v0 hv0]
    · by_contra hle
      rw [not_lt] at hle
      rcases hle.lt_or_eq with hlt | heq
      · exact absurd ((hbefore (2 * t) ⟨by positivity, hlt⟩) v0 hv0) (not_lt.2 (hND v0 hv0).le)
      · have := hz v0 hv0; rw [← heq] at this; linarith [hND v0 hv0]

end Two

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
