/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusClopen3D
public import MathlibExt.Analysis.Scattering.YiNearBoundaryFocus3D

/-!
# Yi's Proposition 3.4: the focus map exists and is smooth (BR3, rung T2f)

PARTIAL. Setting (Yi, arXiv 2612.02842, proof of Prop 3.4): a fixed boundary point `p = φ 0` with
a `C³` chart `φ : Ed m → Ed d` of the boundary, interior points `x` of the first manifold, and
launch covectors `Θ x` of the second metric at `p` (for Yi's data `Θ x` is the matched covector
of `ξ₁(x, p)`), the ray `y_x(s) = π (metricFlow s (p, Θ x))` and the chart Hessian
`yiQ s = D²[R(x, y_x(s), ·) ∘ φ](0)`.

* `yi_prop34_posDef_uniform`: Yi's Lemma 3.1 uniform in the launch covector. For `x` in a
  compact set `K` of interior points, one `δ > 0` makes `yiQ s` positive definite for all
  `s ∈ (0, δ)`; so focus times from `p` are `≥ δ` (`yi_prop34_focusTime_ge`).
* `yi_prop34_focusTime_contDiffAt`, `yi_prop34_focusMap_contDiffAt`: the focus time `s*(x)` and
  the focus map `F x = y_x(s*(x))` are `C¹` in `x` (implicit function theorem on the trace
  `yiTraceX`, Lemma 3.2 for its `s`-derivative).
* `yi_prop34_focus_open`: definite signs at `s₋ < s* < s₊` persist for `x` near `x₀`, so with
  Prop 3.1 every nearby `x` has a focus time in `(s₋, s₊)` (openness of Yi's set `U`).
* `yi_prop34_focus_avoids_pole` (closedness, boundary case): a neighbourhood of `p` contains no
  focus point from `p` of any `x` near an interior `x₀`. So `F xⱼ → y ∈ Σ` is impossible.
* `yi_prop34_criticalZero_of_mem_closure` (closedness, interior case): critical zeros of
  `R(x', y', ·)` at `p` pass to limits `(x, y)` of interior pairs; then
  `yi_prop32_focus_of_criticalZero` makes `y` the focus of `(x, p)`.
The final step `U = M₁°` is `isPreconnected_subset_of_relClopen` (`YiFocusClopen3D`).

Named inputs: `C³` dependence of `Θ` on `x` (global `C³` for the uniform bound; Yi's matched
covector is locally `C³`; cutting a local family off to a global one is not done here),
transversality of the chart to the rays, the Prop 3.1 dichotomy for nearby `x`
(`yi_prop31_focus_dichotomy` gives it along each ray under Yi's condition), and compactness of `M₂`
for extracting `F xⱼ → y` (used in Yi's proof, not formalized here). Not done: one statement over
all of `Σ` and `M₁°` (needs `Σ` as an embedded surface with chart changes; same gap as Prop 3.2,
rung W2), and wiring `Θ` to the explicit matched covector (rung W1).

This is a machine check of a step of Yi's proof under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Calculus.FocusTime MathlibExt.Analysis.Calculus.FocusTimeSmooth

variable {d m : ℕ}

section ParamHessianMap

variable {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The Hessian at `0` (as a bilinear map) depends `C¹` on a parameter. -/
lemma contDiffAt_paramHessianMap {F : Q × E → ℝ} {q0 : Q} (hF : ContDiffAt ℝ 3 F (q0, 0)) :
    ContDiffAt ℝ 1 (fun q => fderiv ℝ (fderiv ℝ (fun u => F (q, u))) 0) q0 := by
  have h1 : ContDiffAt ℝ 3 (Function.uncurry fun (qu : Q × E) (u : E) => F (qu.1, u))
      ((q0, 0), (fun qu : Q × E => qu.2) (q0, 0)) := by
    have hl : ContDiffAt ℝ 3 (fun z : (Q × E) × E => (z.1.1, z.2)) ((q0, 0), 0) :=
      (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    exact hF.comp ((q0, 0), (0 : E)) hl
  have H1 : ContDiffAt ℝ 2 (fun qu : Q × E => fderiv ℝ (fun u => F (qu.1, u)) qu.2) (q0, 0) :=
    ContDiffAt.fderiv h1 contDiffAt_snd (by norm_num)
  have h2 : ContDiffAt ℝ 2
      (Function.uncurry fun (q : Q) (u : E) => fderiv ℝ (fun u' => F (q, u')) u)
      (q0, (fun _ : Q => (0 : E)) q0) := H1
  exact ContDiffAt.fderiv h2 contDiffAt_const (by norm_num)

end ParamHessianMap

section Uniform

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- The chart Hessian of `r1(·, x)` is bounded on the unit sphere, uniformly for `x` in a compact
set of points `≠ p` of the simple domain. -/
lemma exists_bound_chartHess {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ) {p : Ed d} (hp : φ 0 = p) (hpU : p ∈ U)
    {K : Set (Ed d)} (hKc : IsCompact K) (hKU : ∀ x ∈ K, x ∈ U ∧ x ≠ p) :
    ∃ B, ∀ x ∈ K, ∀ v : Ed m, ‖v‖ = 1 → |chartHess hG1 hR U φ x v| ≤ B := by
  set H : Ed d → Ed m →L[ℝ] Ed m →L[ℝ] ℝ :=
    fun x => fderiv ℝ (fderiv ℝ (fun w => metricPolarCalib hG1 hR U (φ w) x)) 0 with hHdef
  have hHc : ContinuousOn (fun z : Ed d × Ed m => H z.1 z.2 z.2) (K ×ˢ sphere (0 : Ed m) 1) := by
    rintro ⟨x, v⟩ ⟨hx, -⟩
    obtain ⟨hxU, hxp⟩ := hKU x hx
    obtain ⟨ξ, hξ, hξe⟩ := (hU1.bijOn p hpU).surjOn ⟨hxU, hxp⟩
    have hr := contDiffAt_metricPolarCalib_joint hG1 hR hU1 hpU hξ 3 (by norm_num)
    rw [hξe] at hr
    have hF : ContDiffAt ℝ 3 (fun z : Ed d × Ed m => metricPolarCalib hG1 hR U (φ z.2) z.1)
        (x, 0) := by
      have hin : ContDiffAt ℝ 3 (fun z : Ed d × Ed m => (φ z.2, z.1)) (x, 0) :=
        (hφ.contDiffAt.comp _ contDiffAt_snd).prodMk contDiffAt_fst
      refine ContDiffAt.comp (g := fun y : Ed d × Ed d => metricPolarCalib hG1 hR U y.1 y.2)
        (f := fun z : Ed d × Ed m => (φ z.2, z.1)) (x, 0) ?_ hin
      simpa [hp] using hr
    have hH : ContDiffAt ℝ 1 H x := contDiffAt_paramHessianMap hF
    have hc : ContDiffAt ℝ 1 (fun z : Ed d × Ed m => H z.1 z.2 z.2) (x, v) :=
      ((ContDiffAt.comp (g := H) (f := Prod.fst) (x, v) hH contDiffAt_fst).clm_apply
        contDiffAt_snd).clm_apply contDiffAt_snd
    exact hc.continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (hKc.prod (isCompact_sphere (0 : Ed m) 1)).exists_bound_of_continuousOn hHc
  refine ⟨B, fun x hx v hv => ?_⟩
  have := hB (x, v) ⟨hx, by simpa using hv⟩
  rw [Real.norm_eq_abs] at this
  exact this

/-- **Yi's Lemma 3.1, uniform in the launch covector (the closedness core of Prop 3.4).** Fix
`p = φ 0`. For `x` in a compact set `K` of points `≠ p` of the simple domain, launched along
`Θ x` (a `C³` family of `G2`-unit covectors at `p` whose rays are transverse to the chart), one
`δ > 0` makes Yi's boundary Hessian of `R(x, y_x(s), ·)` positive definite for every
`s ∈ (0, δ)` and every `x ∈ K`. -/
theorem yi_prop34_posDef_uniform {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ) {p : Ed d}
    (hp : φ 0 = p) (hpU : p ∈ U) {Θ : Ed d → Ed d} (hΘ : ContDiff ℝ 3 Θ) {K : Set (Ed d)}
    (hKc : IsCompact K) (hKU : ∀ x ∈ K, x ∈ U ∧ x ≠ p)
    (hunit : ∀ x ∈ K, metricHam G2 (p, Θ x) = 1 / 2)
    (htr : ∀ x ∈ K, ∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p (Θ x)}) :
    ∃ δ > 0, ∀ x ∈ K, ∀ s ∈ Ioo 0 δ, PosDef (yiQ hG1 hG2 hR U φ p (Θ x) x s) := by
  set K' : Set (Ed d × Ed m) := K ×ˢ sphere (0 : Ed m) 1
  have hK'c : IsCompact K' := hKc.prod (isCompact_sphere 0 1)
  set L := fderiv ℝ φ 0
  set lead : Ed d × Ed m → ℝ := fun l =>
    ⟪(cometricEquiv hG2 p).symm (L l.2), L l.2⟫ - ⟪Θ l.1, L l.2⟫ ^ 2 with hleaddef
  have hleadc : Continuous lead :=
    (((cometricEquiv hG2 p).symm.continuous.comp (L.continuous.comp continuous_snd)).inner
      (L.continuous.comp continuous_snd)).sub
      (((hΘ.continuous.comp continuous_fst).inner (L.continuous.comp continuous_snd)).pow 2)
  -- a uniform positive lower bound for the leading coefficient
  obtain ⟨m0, hm0, hmin⟩ : ∃ m0 > 0, ∀ l ∈ K', m0 ≤ lead l := by
    rcases K'.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨l0, hl0, hl0min⟩ := hK'c.exists_isMinOn h hleadc.continuousOn
      have hv0 : l0.2 ≠ 0 := by
        intro h0; have := hl0.2; rw [h0, mem_sphere, dist_self] at this; norm_num at this
      exact ⟨lead l0, lead_pos hG2 (hunit _ hl0.1) (htr _ hl0.1 _ hv0), fun l hl => hl0min hl⟩
  -- the uniform Lemma 3.1 with launch data `l = (x, v)`
  obtain ⟨ε, hε, C, hC⟩ := exists_uniform_bound_hessian_sub_metricPolarCalib hG2 hR hU2
    (P := Ed d × Ed m) (Q := fun z : (Ed d × Ed m) × ℝ => φ (z.2 • z.1.2))
    (Θ := fun l => Θ l.1) (hφ.comp (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))
    (hΘ.comp contDiff_fst) hK'c (fun l hl => by
      simp only [zero_smul, hp]; exact ⟨hpU, hunit _ hl.1⟩)
  -- one time `τ` for which all the rays stay in `U`
  obtain ⟨τ, hτ, hτU⟩ := exists_flow_mem_open hG2 hR hU2.isOpen hKc
    (f := fun x => (p, Θ x)) (continuous_const.prodMk hΘ.continuous) (fun _ _ => hpU)
  -- the metric-1 term
  obtain ⟨B, hB⟩ := exists_bound_chartHess hG1 hR hU1 hφ hp hpU hKc hKU
  set A := |C| + |B| + 1
  have hA : 0 < A := by positivity
  set δ := min (min ε τ) (m0 / A)
  have hδ : 0 < δ := lt_min (lt_min hε hτ) (div_pos hm0 hA)
  refine ⟨δ, hδ, fun x hx s hs v hv => ?_⟩
  have hsε : s < ε := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hsτ : s < τ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hsm : s < m0 / A := lt_of_lt_of_le hs.2 (min_le_right _ _)
  have hs0 := hs.1
  have hτθ : τ • Θ x ∈ metricPolarDomain hG2 hR p U :=
    smul_mem_metricPolarDomain_of_flow hG2 hR (hunit x hx) hτ (hτU x hx)
  have hray := ray_mem hG2 hR hU2 hpU (hunit x hx) hτ hτθ (s := s) ⟨hs0, hsτ.le⟩
  have hφ0U : φ 0 ∈ U := hp ▸ hpU
  set v1 := ‖v‖⁻¹ • v
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hv1 : ‖v1‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hvv : v = ‖v‖ • v1 := by
    simp only [v1, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [hvv, yiQ_smul]
  refine mul_pos (by positivity) ?_
  have hl : (x, v1) ∈ K' := ⟨hx, by simpa using hv1⟩
  have h2 := hC (x, v1) hl s ⟨hs0, hsε⟩
  simp only [zero_smul, hp, deriv_comp_smul_zero hφ] at h2
  rw [da_da_polarFamily_eq_chartHess hG2 hR hU2 hφ hφ0U hray.2.1 (hp ▸ hray.2.2) v1] at h2
  have h1 := hB x hx v1 hv1
  have hlead : m0 ≤ lead (x, v1) := hmin _ hl
  have hdiv : m0 / s ≤ lead (x, v1) / s := div_le_div_of_nonneg_right hlead hs0.le
  have hsm' : s * A < m0 := by rwa [lt_div_iff₀ hA] at hsm
  have hbig : |C| + |B| < m0 / s := by rw [lt_div_iff₀ hs0]; nlinarith
  have hC0 : C ≤ |C| := le_abs_self C
  have hB0 : B ≤ |B| := le_abs_self B
  have hab := (abs_le.1 h2).1
  have hab1 := (abs_le.1 h1).2
  simp only [yiQ]
  simp only [hleaddef, L] at hdiv
  linarith

/-- **Focus times from `p` are bounded below near an interior point.** With the data of
`yi_prop34_posDef_uniform`, there is `δ > 0` such that every focus time `s > 0` from `p` of any
`x ∈ K` (some nonzero direction where Yi's boundary Hessian vanishes) satisfies `δ ≤ s`. -/
theorem yi_prop34_focusTime_ge {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ) {p : Ed d}
    (hp : φ 0 = p) (hpU : p ∈ U) {Θ : Ed d → Ed d} (hΘ : ContDiff ℝ 3 Θ) {K : Set (Ed d)}
    (hKc : IsCompact K) (hKU : ∀ x ∈ K, x ∈ U ∧ x ≠ p)
    (hunit : ∀ x ∈ K, metricHam G2 (p, Θ x) = 1 / 2)
    (htr : ∀ x ∈ K, ∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p (Θ x)}) :
    ∃ δ > 0, ∀ x ∈ K, ∀ s, 0 < s → ∀ v, v ≠ 0 → yiQ hG1 hG2 hR U φ p (Θ x) x s v = 0 →
      δ ≤ s := by
  obtain ⟨δ, hδ, hpd⟩ := yi_prop34_posDef_uniform hG1 hG2 hR hU1 hU2 hφ hp hpU hΘ hKc hKU hunit htr
  refine ⟨δ, hδ, fun x hx s hs v hv h0 => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have := hpd x hx s ⟨hs, hlt⟩ v hv
  linarith

end Uniform

section InX

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

lemma shiftChart_zero_eq (φ : Ed m → Ed d) : shiftChart φ 0 = φ := by
  funext v; simp [shiftChart]

/-- **The trace of Yi's boundary Hessian at the fixed launch point `p = φ 0`**, as a function of
the time `s` and the interior point `x` (launch covector `Θ x`). -/
noncomputable def yiTraceX (U : Set (Ed d)) (φ : Ed 2 → Ed d) (p : Ed d) (Θ : Ed d → Ed d)
    (q : ℝ × Ed d) : ℝ :=
  ∑ i : Fin 2, yiQ hG1 hG2 hR U φ p (Θ q.2) q.2 q.1 (yiBasis i)

lemma yiTraceX_eq_yiTrace (U : Set (Ed d)) (φ : Ed 2 → Ed d) {p : Ed d} (hp : φ 0 = p)
    (Θ : Ed d → Ed d) (s : ℝ) (x : Ed d) :
    yiTraceX hG1 hG2 hR U φ p Θ (s, x) = yiTrace hG1 hG2 hR U φ (fun _ => Θ x) x (s, 0) := by
  simp only [yiTraceX, yiTrace, shiftChart_zero_eq, hp]

lemma yiTraceX_pos_of_posDef {U : Set (Ed d)} {φ : Ed 2 → Ed d} {p : Ed d} {Θ : Ed d → Ed d}
    {s : ℝ} {x : Ed d} (h : PosDef (yiQ hG1 hG2 hR U φ p (Θ x) x s)) :
    0 < yiTraceX hG1 hG2 hR U φ p Θ (s, x) := by
  have : ∑ _i : Fin 2, (0 : ℝ) < ∑ i : Fin 2, yiQ hG1 hG2 hR U φ p (Θ x) x s (yiBasis i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h _ (yiBasis_ne_zero i)
  simpa [yiTraceX] using this

lemma yiTraceX_neg_of_negDef {U : Set (Ed d)} {φ : Ed 2 → Ed d} {p : Ed d} {Θ : Ed d → Ed d}
    {s : ℝ} {x : Ed d} (h : NegDef (yiQ hG1 hG2 hR U φ p (Θ x) x s)) :
    yiTraceX hG1 hG2 hR U φ p Θ (s, x) < 0 := by
  have : ∑ i : Fin 2, yiQ hG1 hG2 hR U φ p (Θ x) x s (yiBasis i) < ∑ _i : Fin 2, (0 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h _ (yiBasis_ne_zero i)
  simpa [yiTraceX] using this

lemma yiTraceX_zero_of_focus {U : Set (Ed d)} {φ : Ed 2 → Ed d} {p : Ed d} {Θ : Ed d → Ed d}
    {s : ℝ} {x : Ed d} (h : ∀ v, v ≠ 0 → yiQ hG1 hG2 hR U φ p (Θ x) x s v = 0) :
    yiTraceX hG1 hG2 hR U φ p Θ (s, x) = 0 := by
  simp only [yiTraceX]
  exact Finset.sum_eq_zero fun i _ => h _ (yiBasis_ne_zero i)

/-- **Joint smoothness of the trace in `(s, x)`.** -/
theorem contDiffAt_yiTraceX {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {p : Ed d}
    (hp : φ 0 = p) (hpU : p ∈ U) {Θ : Ed d → Ed d} {x0 : Ed d} (hΘ : ContDiffAt ℝ 3 Θ x0)
    (hθ1 : metricHam G2 (p, Θ x0) = 1 / 2) {s0 τ : ℝ} (hs0 : 0 < s0) (hs0τ : s0 < τ)
    (hτθ : τ • Θ x0 ∈ metricPolarDomain hG2 hR p U) (hx : x0 ∈ U) (hxp : x0 ≠ p) :
    ContDiffAt ℝ 1 (yiTraceX hG1 hG2 hR U φ p Θ) (s0, x0) := by
  have hy : ContDiffAt ℝ 3 (fun q : ℝ × Ed d => (metricFlow hG2 hR q.1 (p, Θ q.2)).1)
      (s0, x0) := by
    have hflow := (metricFlow_contDiff hG2 hR 3).contDiffAt (x := ((p, Θ x0), s0))
    have hin : ContDiffAt ℝ 3 (fun q : ℝ × Ed d => ((p, Θ q.2), q.1)) (s0, x0) :=
      (contDiffAt_const.prodMk (hΘ.comp _ contDiffAt_snd)).prodMk contDiffAt_fst
    have h2 := ContDiffAt.comp (g := fun p : Phase d × ℝ => metricFlow hG2 hR p.2 p.1)
      (f := fun q : ℝ × Ed d => ((p, Θ q.2), q.1)) (s0, x0) hflow hin
    exact ContDiffAt.comp (g := Prod.fst)
      (f := fun q : ℝ × Ed d => metricFlow hG2 hR q.1 (p, Θ q.2)) (s0, x0) contDiffAt_fst h2
  obtain ⟨hsθ, -, -⟩ := ray_mem hG2 hR hU2 hpU hθ1 (hs0.trans hs0τ) hτθ ⟨hs0, hs0τ.le⟩
  have hexp : metricExp hG2 hR p (s0 • Θ x0) = (metricFlow hG2 hR s0 (p, Θ x0)).1 :=
    metricExp_smul_unit hG2 hR hθ1 hs0
  have hr2 := contDiffAt_metricPolarCalib_joint hG2 hR hU2 hpU hsθ 3 (by norm_num)
  rw [hexp] at hr2
  obtain ⟨ξ, hξ, hξe⟩ := (hU1.bijOn p hpU).surjOn ⟨hx, hxp⟩
  have hr1 := contDiffAt_metricPolarCalib_joint hG1 hR hU1 hpU hξ 3 (by norm_num)
  rw [hξe] at hr1
  have hbase : ContDiffAt ℝ 3 (fun z : (ℝ × Ed d) × Ed 2 => φ z.2) ((s0, x0), 0) :=
    hφ.contDiffAt.comp _ contDiffAt_snd
  have hyz : ContDiffAt ℝ 3
      (fun z : (ℝ × Ed d) × Ed 2 => (metricFlow hG2 hR z.1.1 (p, Θ z.1.2)).1) ((s0, x0), 0) :=
    ContDiffAt.comp (g := fun q : ℝ × Ed d => (metricFlow hG2 hR q.1 (p, Θ q.2)).1)
      (f := fun z : (ℝ × Ed d) × Ed 2 => z.1) ((s0, x0), (0 : Ed 2)) hy contDiffAt_fst
  have hF2 : ContDiffAt ℝ 3
      (fun z : (ℝ × Ed d) × Ed 2 => metricPolarCalib hG2 hR U (φ z.2)
        (metricFlow hG2 hR z.1.1 (p, Θ z.1.2)).1) ((s0, x0), 0) :=
    ContDiffAt.comp (g := fun p : Ed d × Ed d => metricPolarCalib hG2 hR U p.1 p.2)
      (f := fun z : (ℝ × Ed d) × Ed 2 =>
        (φ z.2, (metricFlow hG2 hR z.1.1 (p, Θ z.1.2)).1))
      ((s0, x0), (0 : Ed 2)) (by simpa [hp] using hr2) (hbase.prodMk hyz)
  have hF1 : ContDiffAt ℝ 3
      (fun z : (ℝ × Ed d) × Ed 2 => metricPolarCalib hG1 hR U (φ z.2) z.1.2) ((s0, x0), 0) :=
    ContDiffAt.comp (g := fun p : Ed d × Ed d => metricPolarCalib hG1 hR U p.1 p.2)
      (f := fun z : (ℝ × Ed d) × Ed 2 => (φ z.2, z.1.2))
      ((s0, x0), (0 : Ed 2)) (by simpa [hp] using hr1)
      (hbase.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
  have h2 := fun i : Fin 2 => contDiffAt_paramHessian hF2 (yiBasis i)
  have h1 := fun i : Fin 2 => contDiffAt_paramHessian hF1 (yiBasis i)
  exact ContDiffAt.sum fun i _ => (h2 i).sub (h1 i)

/-- **Lemma 3.2 for the trace in `s`, at a fixed interior point `x`.** -/
theorem hasDerivAt_yiTraceX_neg {U : Set (Ed d)} (hU2 : IsMetricSimpleOn hG2 hR U)
    {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {p : Ed d} (hp : φ 0 = p) (hpU : p ∈ U)
    {Θ : Ed d → Ed d} {x : Ed d} (hθ1 : metricHam G2 (p, Θ x) = 1 / 2) {τ : ℝ} (hτ : 0 < τ)
    (hτθ : τ • Θ x ∈ metricPolarDomain hG2 hR p U)
    (htr : ∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p (Θ x)}) :
    ∀ s ∈ Ioo 0 τ, ∃ D < 0,
      HasDerivAt (fun s' => yiTraceX hG1 hG2 hR U φ p Θ (s', x)) D s := by
  intro s hs
  subst hp
  obtain ⟨D, hD, hdD⟩ := hasDerivAt_yiTrace_neg hG1 hG2 hR hU2 hφ (θ := fun _ => Θ x) (w := 0)
    hθ1 hpU hτ hτθ htr x s hs
  refine ⟨D, hD, ?_⟩
  have hfun : (fun s' => yiTraceX hG1 hG2 hR U φ (φ 0) Θ (s', x)) =
      fun s' => yiTrace hG1 hG2 hR U φ (fun _ => Θ x) x (s', 0) := by
    funext s'; exact yiTraceX_eq_yiTrace hG1 hG2 hR U φ rfl Θ s' x
  rw [hfun]; exact hdD

/-- **Yi's Prop 3.4, smoothness of the focus time in `x`.** If, for every `x` near `x₀`, the ray
from `(p, Θ x)` stays in the simple domain up to `τ x > b`, the chart is transverse to it, and
`s* x ∈ (0, τ x)` is a focus time from `p`, then `s*` is `C¹` at `x₀`. -/
theorem yi_prop34_focusTime_contDiffAt {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {p : Ed d}
    (hp : φ 0 = p) (hpU : p ∈ U) {Θ : Ed d → Ed d} {x0 : Ed d} (hΘ : ContDiffAt ℝ 3 Θ x0)
    (hx : x0 ∈ U) (hxp : x0 ≠ p) {sstar τ : Ed d → ℝ} {b : ℝ} (hb : sstar x0 < b)
    (hev : ∀ᶠ x in 𝓝 x0, metricHam G2 (p, Θ x) = 1 / 2 ∧ b < τ x ∧
      τ x • Θ x ∈ metricPolarDomain hG2 hR p U ∧
      (∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p (Θ x)}) ∧
      sstar x ∈ Ioo 0 (τ x) ∧
      ∀ v, v ≠ 0 → yiQ hG1 hG2 hR U φ p (Θ x) x (sstar x) v = 0) :
    ContDiffAt ℝ 1 sstar x0 := by
  set T := yiTraceX hG1 hG2 hR U φ p Θ with hT_def
  obtain ⟨hθ1, hbτ, hτθ, htr, hsw, -⟩ := hev.self_of_nhds
  have hs0 : 0 < sstar x0 := hsw.1
  have hτpos : ∀ {x}, sstar x ∈ Ioo 0 (τ x) → 0 < τ x := fun h => h.1.trans h.2
  have hanti : ∀ x, metricHam G2 (p, Θ x) = 1 / 2 → 0 < τ x →
      τ x • Θ x ∈ metricPolarDomain hG2 hR p U →
      (∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p (Θ x)}) →
      StrictAntiOn (fun s => T (s, x)) (Ioo 0 (τ x)) := by
    intro x h1 h3 h4 h5
    have hd := hasDerivAt_yiTraceX_neg hG1 hG2 hR hU2 hφ hp hpU h1 h3 h4 h5
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (τ x)) (fun s hs => ?_) fun s hs => ?_
    · obtain ⟨D, -, hD⟩ := hd s hs
      exact hD.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hs
      obtain ⟨D, hD, hdD⟩ := hd s hs
      rw [hdD.deriv]; exact hD
  have hJ : ∀ᶠ x in 𝓝 x0, b < τ x ∧ sstar x ∈ Ioo 0 (τ x) ∧ T (sstar x, x) = 0 ∧
      StrictAntiOn (fun s => T (s, x)) (Ioo 0 (τ x)) := by
    filter_upwards [hev] with x hw
    obtain ⟨h1, h3, h4, h5, h6, h7⟩ := hw
    exact ⟨h3, h6, yiTraceX_zero_of_focus hG1 hG2 hR h7, hanti x h1 (hτpos h6) h4 h5⟩
  have hT0 : T (sstar x0, x0) = 0 := hJ.self_of_nhds.2.2.1
  have hTc : ContDiffAt ℝ 1 T (sstar x0, x0) :=
    contDiffAt_yiTraceX hG1 hG2 hR hU1 hU2 hφ hp hpU hΘ hθ1 hs0 hsw.2 hτθ hx hxp
  have hTs : fderiv ℝ T (sstar x0, x0) (1, 0) ≠ 0 := by
    obtain ⟨D, hD, hdD⟩ := hasDerivAt_yiTraceX_neg hG1 hG2 hR hU2 hφ hp hpU hθ1 (hτpos hsw) hτθ
      htr (sstar x0) hsw
    have hfd : HasFDerivAt T (fderiv ℝ T (sstar x0, x0)) (sstar x0, x0) :=
      (hTc.differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => ((s, x0) : ℝ × Ed d)) ((1 : ℝ), (0 : Ed d))
        (sstar x0) := (hasDerivAt_id _).prodMk (hasDerivAt_const _ x0)
    have h2 := hfd.comp_hasDerivAt (sstar x0) hline
    have := h2.unique hdD
    rw [this]; exact hD.ne
  exact contDiffAt_of_strictAnti_zero le_rfl hTc hTs hs0 hb hT0 rfl hJ

/-- **Yi's Prop 3.4, smoothness of the focus map.** Under the hypotheses of
`yi_prop34_focusTime_contDiffAt`, `F x = y_x(s* x)` is `C¹` at `x₀`. -/
theorem yi_prop34_focusMap_contDiffAt {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {p : Ed d}
    (hp : φ 0 = p) (hpU : p ∈ U) {Θ : Ed d → Ed d} {x0 : Ed d} (hΘ : ContDiffAt ℝ 3 Θ x0)
    (hx : x0 ∈ U) (hxp : x0 ≠ p) {sstar τ : Ed d → ℝ} {b : ℝ} (hb : sstar x0 < b)
    (hev : ∀ᶠ x in 𝓝 x0, metricHam G2 (p, Θ x) = 1 / 2 ∧ b < τ x ∧
      τ x • Θ x ∈ metricPolarDomain hG2 hR p U ∧
      (∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p (Θ x)}) ∧
      sstar x ∈ Ioo 0 (τ x) ∧
      ∀ v, v ≠ 0 → yiQ hG1 hG2 hR U φ p (Θ x) x (sstar x) v = 0) :
    ContDiffAt ℝ 1 (fun x => (metricFlow hG2 hR (sstar x) (p, Θ x)).1) x0 := by
  have hs := yi_prop34_focusTime_contDiffAt hG1 hG2 hR hU1 hU2 hφ hp hpU hΘ hx hxp hb hev
  have hflow := (metricFlow_contDiff hG2 hR 1).contDiffAt (x := ((p, Θ x0), sstar x0))
  have hin : ContDiffAt ℝ 1 (fun x : Ed d => (((p, Θ x) : Phase d), sstar x)) x0 :=
    (contDiffAt_const.prodMk (hΘ.of_le (by norm_num))).prodMk hs
  have h2 := ContDiffAt.comp (g := fun q : Phase d × ℝ => metricFlow hG2 hR q.2 q.1)
    (f := fun x : Ed d => (((p, Θ x) : Phase d), sstar x)) x0 hflow hin
  exact ContDiffAt.comp (g := Prod.fst)
    (f := fun x : Ed d => metricFlow hG2 hR (sstar x) (p, Θ x)) x0 contDiffAt_fst h2

/-- **Yi's Prop 3.4, openness.** Suppose at `x₀` Yi's boundary Hessian is positive definite at
`s₋` and negative definite at `s₊` (`0 < s₋ < s₊ < τ₀`, as around a focus time by Prop 3.1), and
for every `x` near `x₀` the ray from `(p, Θ x)` satisfies the dichotomy of Prop 3.1 up to a time
`τ x > s₊`. Then every `x` near `x₀` has a focus time from `p` in `(s₋, s₊)`. -/
theorem yi_prop34_focus_open {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d} (hφ : ContDiff ℝ 3 φ) {p : Ed d}
    (hp : φ 0 = p) (hpU : p ∈ U) {Θ : Ed d → Ed d} {x0 : Ed d} (hΘ : ContDiffAt ℝ 3 Θ x0)
    (hθ1 : metricHam G2 (p, Θ x0) = 1 / 2) (hx : x0 ∈ U) (hxp : x0 ≠ p) {sm sp τ0 : ℝ}
    (hsm : 0 < sm) (hsmp : sm < sp) (hspτ : sp < τ0)
    (hτθ : τ0 • Θ x0 ∈ metricPolarDomain hG2 hR p U)
    (hpos0 : PosDef (yiQ hG1 hG2 hR U φ p (Θ x0) x0 sm))
    (hneg0 : NegDef (yiQ hG1 hG2 hR U φ p (Θ x0) x0 sp)) {τ : Ed d → ℝ}
    (hdich : ∀ᶠ x in 𝓝 x0, sp < τ x ∧
      ((∀ s ∈ Ioo 0 (τ x), PosDef (yiQ hG1 hG2 hR U φ p (Θ x) x s)) ∨
        ∃ s₀ ∈ Ioo 0 (τ x), (∀ v, v ≠ 0 → yiQ hG1 hG2 hR U φ p (Θ x) x s₀ v = 0) ∧
          (∀ s ∈ Ioo 0 s₀, PosDef (yiQ hG1 hG2 hR U φ p (Θ x) x s)) ∧
          ∀ s ∈ Ioo s₀ (τ x), NegDef (yiQ hG1 hG2 hR U φ p (Θ x) x s))) :
    ∀ᶠ x in 𝓝 x0, ∃ s₀ ∈ Ioo sm sp,
      ∀ v, v ≠ 0 → yiQ hG1 hG2 hR U φ p (Θ x) x s₀ v = 0 := by
  set T := yiTraceX hG1 hG2 hR U φ p Θ
  have hcm : ContinuousAt (fun x => T (sm, x)) x0 := by
    have h := (contDiffAt_yiTraceX hG1 hG2 hR hU1 hU2 hφ hp hpU hΘ hθ1 hsm (hsmp.trans hspτ)
      hτθ hx hxp).continuousAt
    exact h.comp (f := fun x : Ed d => (sm, x)) (by fun_prop)
  have hcp : ContinuousAt (fun x => T (sp, x)) x0 := by
    have h := (contDiffAt_yiTraceX hG1 hG2 hR hU1 hU2 hφ hp hpU hΘ hθ1 (hsm.trans hsmp) hspτ
      hτθ hx hxp).continuousAt
    exact h.comp (f := fun x : Ed d => (sp, x)) (by fun_prop)
  have hm := hcm.eventually (lt_mem_nhds (yiTraceX_pos_of_posDef hG1 hG2 hR hpos0))
  have hpl := hcp.eventually (gt_mem_nhds (yiTraceX_neg_of_negDef hG1 hG2 hR hneg0))
  filter_upwards [hm, hpl, hdich] with x hxm hxp' hxd
  obtain ⟨hspx, hd⟩ := hxd
  rcases hd with hall | ⟨s₀, hs₀, hfoc, hbef, haft⟩
  · exact absurd hxp' (not_lt.2 (yiTraceX_pos_of_posDef hG1 hG2 hR
      (hall sp ⟨hsm.trans hsmp, hspx⟩)).le)
  · refine ⟨s₀, ⟨?_, ?_⟩, hfoc⟩
    · by_contra h
      rw [not_lt] at h
      rcases h.lt_or_eq with h | h
      · exact absurd hxm (not_lt.2 (yiTraceX_neg_of_negDef hG1 hG2 hR
          (haft sm ⟨h, (hsmp.trans hspx)⟩)).le)
      · have := yiTraceX_zero_of_focus hG1 hG2 hR hfoc (Θ := Θ)
        rw [h] at this; linarith
    · by_contra h
      rw [not_lt] at h
      rcases h.lt_or_eq with h | h
      · exact absurd hxp' (not_lt.2 (yiTraceX_pos_of_posDef hG1 hG2 hR
          (hbef sp ⟨hsm.trans hsmp, h⟩)).le)
      · have := yiTraceX_zero_of_focus hG1 hG2 hR hfoc (Θ := Θ)
        rw [← h] at this; linarith

end InX

section Closed

variable {G1 G2 : Ed d → Ed d →L[ℝ] Ed d} (hG1 : IsCometric G1) (hG2 : IsCometric G2) {R : ℝ}
  (hR : 0 < R)

/-- The `G2`-distance from `p` to the point reached at time `s` along a unit ray in the polar
domain is `s`. -/
lemma metricPolarCalib_ray {U : Set (Ed d)} (hU2 : IsMetricSimpleOn hG2 hR U) {p θ : Ed d}
    (hpU : p ∈ U) (hθ : metricHam G2 (p, θ) = 1 / 2) {s : ℝ} (hs : 0 < s)
    (hsθ : s • θ ∈ metricPolarDomain hG2 hR p U) :
    metricPolarCalib hG2 hR U p (metricFlow hG2 hR s (p, θ)).1 = s := by
  rw [← metricExp_smul_unit hG2 hR hθ hs, metricPolarCalib_metricExp hG2 hR hU2 hpU hsθ,
    metricNorm_smul _ _ hs.le, metricNorm_eq_one hθ, mul_one]

/-- **Yi's Prop 3.4, closedness, boundary case: foci do not run into the boundary.** Fix
`p = φ 0` and an interior point `x₀ ≠ p` of the simple domain, with a global `C³` launch family
`Θ` that is `G2`-unit and transverse to the chart near `x₀`. Then a neighbourhood `W` of `p`
contains no focus point from `p` of any `x` near `x₀`. (In Yi's proof: if `F xⱼ → y ∈ Σ`, take
`p = y`; Prop 3.2 makes `F xⱼ` the focus from `p`, contradiction.) -/
theorem yi_prop34_focus_avoids_pole {U : Set (Ed d)} (hU1 : IsMetricSimpleOn hG1 hR U)
    (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed m → Ed d} (hφ : ContDiff ℝ 3 φ) {p : Ed d}
    (hp : φ 0 = p) (hpU : p ∈ U) {Θ : Ed d → Ed d} (hΘ : ContDiff ℝ 3 Θ) {x0 : Ed d}
    (hx0 : x0 ∈ U) (hx0p : x0 ≠ p)
    (hunit : ∀ᶠ x in 𝓝 x0, metricHam G2 (p, Θ x) = 1 / 2)
    (htr : ∀ᶠ x in 𝓝 x0, ∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p (Θ x)}) :
    ∃ W ∈ 𝓝 p, ∀ᶠ x in 𝓝 x0, ∀ s, 0 < s → s • Θ x ∈ metricPolarDomain hG2 hR p U →
      (∃ v, v ≠ 0 ∧ yiQ hG1 hG2 hR U φ p (Θ x) x s v = 0) →
      (metricFlow hG2 hR s (p, Θ x)).1 ∉ W := by
  have hev : ∀ᶠ x in 𝓝 x0, (x ∈ U ∧ x ≠ p) ∧ metricHam G2 (p, Θ x) = 1 / 2 ∧
      ∀ v, v ≠ 0 → fderiv ℝ φ 0 v ∉ Submodule.span ℝ {G2 p (Θ x)} :=
    (Filter.Eventually.and (hU1.isOpen.mem_nhds hx0) (isOpen_ne.mem_nhds hx0p)).and
      (hunit.and htr)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  set K := closedBall x0 r
  have hKc : IsCompact K := isCompact_closedBall x0 r
  obtain ⟨δ, hδ, hge⟩ := yi_prop34_focusTime_ge hG1 hG2 hR hU1 hU2 hφ hp hpU hΘ hKc
    (fun x hx => (hball hx).1) (fun x hx => (hball hx).2.1) (fun x hx => (hball hx).2.2)
  have hW : ∀ᶠ z in 𝓝 p, z ≠ p → metricPolarCalib hG2 hR U p z < δ :=
    eventually_nhdsWithin_iff.1
      ((tendsto_metricPolarCalib_pole hG2 hR hU2 hpU).eventually (gt_mem_nhds hδ))
  refine ⟨_, hW, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x0 hr] with x hx s hs hsθ hfoc hmem
  obtain ⟨v, hv, h0⟩ := hfoc
  have hθ := (hball hx).2.1
  have hδs := hge x hx s hs v hv h0
  obtain ⟨-, -, hne⟩ := ray_mem hG2 hR hU2 hpU hθ hs hsθ ⟨hs, le_rfl⟩
  have hlt := hmem hne
  rw [metricPolarCalib_ray hG2 hR hU2 hpU hθ hs hsθ] at hlt
  linarith

/-- **Yi's Prop 3.4, closedness, interior case: critical zeros pass to the limit.** At a pair
`(x, y)` of points `≠ p = φ 0` of the simple domain, if `(x, y)` is a limit of pairs for which
`0` is a critical zero of `R(x', y', φ ·)` (Yi: `xⱼ → x`, `F xⱼ → y` interior, `p` any boundary
point), then `0` is a critical zero of `R(x, y, φ ·)`. With `yi_prop32_focus_of_criticalZero` this
makes `y` the focus of `(x, p)`. -/
theorem yi_prop34_criticalZero_of_mem_closure {U : Set (Ed d)}
    (hU1 : IsMetricSimpleOn hG1 hR U) (hU2 : IsMetricSimpleOn hG2 hR U) {φ : Ed 2 → Ed d}
    (hφ : ContDiff ℝ 3 φ) {p : Ed d} (hp : φ 0 = p) (hpU : p ∈ U) {x y : Ed d} (hx : x ∈ U)
    (hy : y ∈ U) (hxp : x ≠ p) (hyp : y ≠ p)
    (hcl : (x, y) ∈ closure {q : Ed d × Ed d |
      IsCriticalZero (fun w => yiR hG1 hG2 hR U q.1 q.2 (φ w)) 0}) :
    IsCriticalZero (fun w => yiR hG1 hG2 hR U x y (φ w)) 0 := by
  set F : (Ed d × Ed d) × Ed 2 → ℝ := fun z => yiR hG1 hG2 hR U z.1.1 z.1.2 (φ z.2) with hFdef
  obtain ⟨ξ1, hξ1, hξ1e⟩ := (hU1.bijOn p hpU).surjOn ⟨hx, hxp⟩
  have hr1 := contDiffAt_metricPolarCalib_joint hG1 hR hU1 hpU hξ1 3 (by norm_num)
  rw [hξ1e] at hr1
  obtain ⟨ξ2, hξ2, hξ2e⟩ := (hU2.bijOn p hpU).surjOn ⟨hy, hyp⟩
  have hr2 := contDiffAt_metricPolarCalib_joint hG2 hR hU2 hpU hξ2 3 (by norm_num)
  rw [hξ2e] at hr2
  have hbase : ContDiffAt ℝ 3 (fun z : (Ed d × Ed d) × Ed 2 => φ z.2) ((x, y), 0) :=
    hφ.contDiffAt.comp _ contDiffAt_snd
  have hF : ContDiffAt ℝ 3 F ((x, y), 0) := by
    have h2 : ContDiffAt ℝ 3 (fun z : (Ed d × Ed d) × Ed 2 =>
        metricPolarCalib hG2 hR U (φ z.2) z.1.2) ((x, y), 0) :=
      ContDiffAt.comp (g := fun q : Ed d × Ed d => metricPolarCalib hG2 hR U q.1 q.2)
        (f := fun z : (Ed d × Ed d) × Ed 2 => (φ z.2, z.1.2)) ((x, y), (0 : Ed 2))
        (by simpa [hp] using hr2) (hbase.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
    have h1 : ContDiffAt ℝ 3 (fun z : (Ed d × Ed d) × Ed 2 =>
        metricPolarCalib hG1 hR U (φ z.2) z.1.1) ((x, y), 0) :=
      ContDiffAt.comp (g := fun q : Ed d × Ed d => metricPolarCalib hG1 hR U q.1 q.2)
        (f := fun z : (Ed d × Ed d) × Ed 2 => (φ z.2, z.1.1)) ((x, y), (0 : Ed 2))
        (by simpa [hp] using hr1) (hbase.prodMk (contDiffAt_fst.comp _ contDiffAt_fst))
    exact h2.sub h1
  -- first derivatives, as scalars
  have h1F : ContDiffAt ℝ 3 (Function.uncurry fun (qu : (Ed d × Ed d) × Ed 2) (u : Ed 2) =>
      F (qu.1, u)) (((x, y), 0), (fun qu : (Ed d × Ed d) × Ed 2 => qu.2) ((x, y), 0)) := by
    have hl : ContDiffAt ℝ 3 (fun z : ((Ed d × Ed d) × Ed 2) × Ed 2 => (z.1.1, z.2))
        (((x, y), 0), 0) := (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    exact hF.comp (((x, y), 0), (0 : Ed 2)) hl
  have H1 : ContDiffAt ℝ 2 (fun qu : (Ed d × Ed d) × Ed 2 => fderiv ℝ (fun u => F (qu.1, u)) qu.2)
      ((x, y), 0) := ContDiffAt.fderiv h1F contDiffAt_snd (by norm_num)
  have hD : ∀ u : Ed 2, ContinuousAt (fun q : Ed d × Ed d => fderiv ℝ (fun w => F (q, w)) 0 u)
      (x, y) := by
    intro u
    have h := (H1.clm_apply (contDiffAt_const (c := u))).continuousAt
    exact h.comp (f := fun q : Ed d × Ed d => (q, (0 : Ed 2))) (by fun_prop)
  refine ⟨?_, fun v => ?_⟩
  · ext u
    have := eq_of_mem_closure_eq (hD u) (closure_mono (s := {q : Ed d × Ed d |
      IsCriticalZero (fun w => yiR hG1 hG2 hR U q.1 q.2 (φ w)) 0})
      (fun q hq => by
        change fderiv ℝ (fun w => yiR hG1 hG2 hR U q.1 q.2 (φ w)) 0 u = 0
        rw [hq.1]; rfl) hcl)
    simpa [F] using this
  · have hc := (contDiffAt_paramHessian hF v).continuousAt
    have := eq_of_mem_closure_eq hc (closure_mono (s := {q : Ed d × Ed d |
      IsCriticalZero (fun w => yiR hG1 hG2 hR U q.1 q.2 (φ w)) 0})
      (fun q hq => hq.2 v) hcl)
    simpa [F] using this

end Closed

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
