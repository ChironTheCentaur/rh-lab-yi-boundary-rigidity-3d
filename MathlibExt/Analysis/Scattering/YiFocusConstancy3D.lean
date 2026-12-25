/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YiFocusIndependence3D
public import MathlibExt.Analysis.Calculus.RankOneLevelCurve

/-!
# Yi's Proposition 3.2, steps (7) and (d): the focus map is locally constant (BR3, rung T2e-d)

PARTIAL. Setting (Yi, arXiv 2612.02842, proof of Prop 3.2, `n = 3`): a chart `φ : Ed 2 → Ed d`
of the boundary `Σ = S`, launch covectors `ξ w` at `φ w`, focus times `s* w`, rays
`y(s, w) = π (metricFlow s (φ w, ξ w))` of the second metric and the focus map
`Y w = y(s* w, w)`.

* `eq_of_metricFlow_eq_of_firstExit`: backward uniqueness. Two rays launched from `S` whose open
  segments avoid `S` and which reach the same phase point coincide (same launch point, covector
  and time).
* `yi_prop32_focus_locallyConstant`: if `s*` and `ψ = d₁(x, φ ·)` are `C¹` and, at each `w₀`, the
  ray family evaluated at some time function `ℓ` with `ℓ w₀ = s* w₀` and `dℓ_{w₀} = dψ_{w₀}` has
  zero differential at `w₀` (Yi's step (c), `dZ = 0`, with the criticality `d_pR = 0` giving
  `dℓ = dψ`), then `dY = 0` on `V` and `Y` is locally constant there.

The argument for `dY = 0` is not Yi's constant rank theorem: `dY = v ⊗ d(s* − ψ)` with one fixed
function `s* − ψ` (`hasFDerivAt_focus_of_hasFDerivAt_zero`), and the inverse function theorem
straightens it (`fderiv_eq_zero_of_rankOne`). See
`boundary-rigidity-3d/michel-route/PAPER_CHECK_RANK1.md`.

Named inputs (not yet proved here): step (b) (`C¹` focus time, implicit function theorem on the
trace) and step (c) (`dZ = 0`) for the actual Yi data, the first-exit condition `hexit`, and the
unit-band / ball conditions of the velocity equation.

This is a machine check of a step of Yi's proof under Yi's condition.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Calculus.RankOneLevelCurve

variable {d : ℕ}

section Backward

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Backward uniqueness of boundary entries.** Two rays launched from `S` at positive times
`t`, `t'`, whose open segments `(0, t)`, `(0, t')` avoid `S`, and which reach the same phase
point, have the same launch data and the same time. -/
theorem eq_of_metricFlow_eq_of_firstExit {S : Set (Ed d)} {q q' : Phase d} {t t' : ℝ}
    (ht : 0 < t) (ht' : 0 < t') (hq : q.1 ∈ S) (hq' : q'.1 ∈ S)
    (hexit : ∀ s ∈ Ioo 0 t, (metricFlow hG hR s q).1 ∉ S)
    (hexit' : ∀ s ∈ Ioo 0 t', (metricFlow hG hR s q').1 ∉ S)
    (heq : metricFlow hG hR t q = metricFlow hG hR t' q') : q = q' ∧ t = t' := by
  have hback : ∀ (a : ℝ) (r : Phase d), metricFlow hG hR (-a) (metricFlow hG hR a r) = r := by
    intro a r
    rw [← metricFlow_add, neg_add_cancel, metricFlow_zero]
  -- `q' = flow (t - t') q` and `q = flow (t' - t) q'`
  have h1 : q' = metricFlow hG hR (t - t') q := by
    have := congrArg (metricFlow hG hR (-t')) heq
    rw [hback] at this
    rw [← this, ← metricFlow_add]; ring_nf
  have h2 : q = metricFlow hG hR (t' - t) q' := by
    have := congrArg (metricFlow hG hR (-t)) heq.symm
    rw [hback] at this
    rw [← this, ← metricFlow_add]; ring_nf
  rcases lt_trichotomy t' t with hlt | heqt | hgt
  · exact absurd (h1 ▸ hq') (hexit _ ⟨by linarith, by linarith⟩)
  · subst heqt
    refine ⟨?_, rfl⟩
    rw [h1, sub_self, metricFlow_zero]
  · exact absurd (h2 ▸ hq) (hexit' _ ⟨by linarith, by linarith⟩)

include hG in
/-- A cometric is injective at each point. -/
lemma cometric_injective {x u w : Ed d} (h : G x u = G x w) : u = w := by
  by_contra hne
  have h0 : u - w ≠ 0 := sub_ne_zero.2 hne
  have := hG.pos x (u - w) h0
  rw [map_sub, h, sub_self, inner_zero_right] at this
  exact lt_irrefl _ this

end Backward

section Constancy

variable {G2 : Ed d → Ed d →L[ℝ] Ed d} (hG2 : IsCometric G2) {R : ℝ} (hR : 0 < R)

/-- The ray family of the second metric launched from the chart: `y(s, w)`. -/
noncomputable def yiRayFam (φ ξ : Ed 2 → Ed d) (q : ℝ × Ed 2) : Ed d :=
  (metricFlow hG2 hR q.1 (φ q.2, ξ q.2)).1

lemma hasFDerivAt_yiRayFam {φ ξ : Ed 2 → Ed d} {s : ℝ} {w : Ed 2}
    (hφ : DifferentiableAt ℝ φ w) (hξ : DifferentiableAt ℝ ξ w) :
    HasFDerivAt (yiRayFam hG2 hR φ ξ) (fderiv ℝ (yiRayFam hG2 hR φ ξ) (s, w)) (s, w) := by
  have hflow := (metricFlow_contDiff hG2 hR 1).differentiable one_ne_zero
  have hin : DifferentiableAt ℝ (fun q : ℝ × Ed 2 => ((φ q.2, ξ q.2), q.1)) (s, w) := by
    refine DifferentiableAt.prodMk (DifferentiableAt.prodMk ?_ ?_) differentiableAt_fst
    · exact hφ.comp (s, w) differentiableAt_snd
    · exact hξ.comp (s, w) differentiableAt_snd
  have h := (hflow _).comp (s, w) hin
  have h' := differentiableAt_fst.comp (s, w) h
  exact h'.hasFDerivAt

/-- **Yi's Prop 3.2, steps (7) and (d), given steps (b) and (c).** The focus map
`Y w = y(s* w, w)` has zero differential on `V`, and is locally constant there. -/
theorem yi_prop32_focus_locallyConstant {S : Set (Ed d)} {V : Set (Ed 2)} (hV : IsOpen V)
    {φ ξ : Ed 2 → Ed d} {sstar ψ : Ed 2 → ℝ}
    (hφinj : InjOn φ V) (hφS : ∀ w ∈ V, φ w ∈ S)
    (hφd : ∀ w ∈ V, DifferentiableAt ℝ φ w) (hξd : ∀ w ∈ V, DifferentiableAt ℝ ξ w)
    (hunit : ∀ w ∈ V, metricHam G2 (φ w, ξ w) = 1 / 2)
    (hball : ∀ w ∈ V, ‖yiRayFam hG2 hR φ ξ (sstar w, w)‖ ≤ R)
    (hpos : ∀ w ∈ V, 0 < sstar w)
    (hexit : ∀ w ∈ V, ∀ s ∈ Ioo 0 (sstar w), (metricFlow hG2 hR s (φ w, ξ w)).1 ∉ S)
    (hs : ∀ w ∈ V, ContDiffAt ℝ 1 sstar w) (hψ : ∀ w ∈ V, ContDiffAt ℝ 1 ψ w)
    (hc : ∀ w0 ∈ V, ∃ ℓ : Ed 2 → ℝ, ℓ w0 = sstar w0 ∧ HasFDerivAt ℓ (fderiv ℝ ψ w0) w0 ∧
      HasFDerivAt (fun w => yiRayFam hG2 hR φ ξ (ℓ w, w)) (0 : Ed 2 →L[ℝ] Ed d) w0) :
    (∀ w ∈ V, HasFDerivAt (fun w => yiRayFam hG2 hR φ ξ (sstar w, w)) (0 : Ed 2 →L[ℝ] Ed d) w) ∧
      ∀ w ∈ V, ∀ᶠ w' in 𝓝 w,
        yiRayFam hG2 hR φ ξ (sstar w', w') = yiRayFam hG2 hR φ ξ (sstar w, w) := by
  set y := yiRayFam hG2 hR φ ξ with hy_def
  set Y : Ed 2 → Ed d := fun w => y (sstar w, w) with hY_def
  set v : Ed 2 → Ed d := fun w => fderiv ℝ y (sstar w, w) (1, 0) with hv_def
  set f : Ed 2 → ℝ := fun w => sstar w - ψ w with hf_def
  have hfd : ∀ w ∈ V, ContDiffAt ℝ 1 f w := fun w hw => (hs w hw).sub (hψ w hw)
  -- step (7): `dY = v ⊗ d(s* − ψ)`
  have h7 : ∀ w ∈ V, HasFDerivAt Y ((fderiv ℝ f w).smulRight (v w)) w := by
    intro w0 hw0
    obtain ⟨ℓ, hℓ0, hℓd, hZ⟩ := hc w0 hw0
    have hyd := hasFDerivAt_yiRayFam hG2 hR (s := sstar w0) (hφd w0 hw0) (hξd w0 hw0)
    have hsd := ((hs w0 hw0).differentiableAt one_ne_zero).hasFDerivAt
    have hψd := ((hψ w0 hw0).differentiableAt one_ne_zero)
    have key := hasFDerivAt_focus_of_hasFDerivAt_zero hyd hsd hℓd rfl hℓ0 hZ
    have hfder : fderiv ℝ f w0 = fderiv ℝ sstar w0 - fderiv ℝ ψ w0 :=
      fderiv_sub ((hs w0 hw0).differentiableAt one_ne_zero) hψd
    rw [hfder]
    exact key
  -- `(Y, v)` determines the launch point
  have hvel : ∀ w ∈ V, v w = G2 (Y w) (metricFlow hG2 hR (sstar w) (φ w, ξ w)).2 := by
    intro w hw
    have hyd := hasFDerivAt_yiRayFam hG2 hR (s := sstar w) (hφd w hw) (hξd w hw)
    have hline : HasDerivAt (fun s : ℝ => ((s, w) : ℝ × Ed 2)) ((1 : ℝ), (0 : Ed 2)) (sstar w) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ w)
    have h1 := hyd.comp_hasDerivAt (sstar w) hline
    have h2 := metricFlow_velocity hG2 hR (q := (φ w, ξ w))
      (by rw [hunit w hw]; constructor <;> norm_num) (hball w hw)
    exact h1.unique h2
  have hinj : ∀ p ∈ V, ∀ p' ∈ V, Y p = Y p' → v p = v p' → p = p' := by
    intro p hp p' hp' hYe hve
    rw [hvel p hp, hvel p' hp', hYe] at hve
    have hmom := cometric_injective hG2 hve
    have hphase : metricFlow hG2 hR (sstar p) (φ p, ξ p) =
        metricFlow hG2 hR (sstar p') (φ p', ξ p') := Prod.ext hYe hmom
    obtain ⟨hq, -⟩ := eq_of_metricFlow_eq_of_firstExit hG2 hR (hpos p hp) (hpos p' hp')
      (hφS p hp) (hφS p' hp') (hexit p hp) (hexit p' hp') hphase
    exact hφinj hp hp' (congrArg Prod.fst hq)
  have hE : Module.finrank ℝ (Ed 2) = 2 := finrank_euclideanSpace_fin
  have hzero := hasFDerivAt_zero_of_rankOne hE hV hfd h7 hinj
  refine ⟨hzero, fun w hw => ?_⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV w hw
  filter_upwards [Metric.ball_mem_nhds w hr] with w' hw'
  have hconv : Convex ℝ (ball w r) := convex_ball w r
  have hdiff : DifferentiableOn ℝ Y (ball w r) := fun z hz =>
    (hzero z (hrV hz)).differentiableAt.differentiableWithinAt
  have hder : ∀ z ∈ ball w r, fderivWithin ℝ Y (ball w r) z = 0 := fun z hz =>
    ((hzero z (hrV hz)).hasFDerivWithinAt).fderivWithin (isOpen_ball.uniqueDiffWithinAt hz)
  exact hconv.is_const_of_fderivWithin_eq_zero hdiff hder hw' (mem_ball_self hr)

end Constancy

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
