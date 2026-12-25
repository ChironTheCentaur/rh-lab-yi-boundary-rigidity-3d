/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth dependence of a decreasing zero (Yi's Proposition 3.2, step b, abstract form)

In Yi's proof of Proposition 3.2 (arXiv 2612.02842) the focus time `s*(p)` is the zero in `s` of
the trace `T(s, p)` of the boundary Hessian, which is strictly decreasing in `s` (Lemma 3.2).
Yi invokes the implicit function theorem. Here:

* `continuousAt_of_strictAnti_zero`: if `T` is continuous near `(s₀, w₀)`, `T(s₀, w₀) = 0`, and
  for `w` near `w₀` the function `T(·, w)` is strictly decreasing on an interval `(0, τ w)` that
  contains `s₀` with room `b < τ w`, and `s* w ∈ (0, τ w)` is a zero, then `s*` is continuous at
  `w₀`.
* `contDiffAt_of_strictAnti_zero`: if moreover `T` is `C^n` (`n ≥ 1`) at `(s₀, w₀)` with
  `∂_s T(s₀, w₀) ≠ 0`, then `s*` is `C^n` at `w₀` (inverse function theorem applied to
  `(s, w) ↦ (T(s, w), w)`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Calculus.FocusTimeSmooth

open Set Filter Topology Metric

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
/-- **Continuity of a strictly decreasing zero.** -/
theorem continuousAt_of_strictAnti_zero {T : ℝ × P → ℝ} {sstar τ : P → ℝ} {s0 b : ℝ} {w0 : P}
    (hTc : ∀ᶠ q in 𝓝 (s0, w0), ContinuousAt T q) (hs0 : 0 < s0) (hb : s0 < b)
    (hT0 : T (s0, w0) = 0) (hs0w : sstar w0 = s0)
    (hJ : ∀ᶠ w in 𝓝 w0, b < τ w ∧ sstar w ∈ Ioo 0 (τ w) ∧ T (sstar w, w) = 0 ∧
      StrictAntiOn (fun s => T (s, w)) (Ioo 0 (τ w))) :
    ContinuousAt sstar w0 := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨r, hr, hrT⟩ := Metric.eventually_nhds_iff_ball.1 hTc
  -- a small radius inside `(0, b)` and inside the continuity ball
  set δ := min (min (ε / 2) (r / 2)) (min (s0 / 2) ((b - s0) / 2)) with hδ_def
  have hδ : 0 < δ := by
    simp only [hδ_def, lt_min_iff]; refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hδε : δ < ε := by
    have : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδr : δ < r := by
    have : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδs : δ < s0 := by
    have : δ ≤ s0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδb : s0 + δ < b := by
    have : δ ≤ (b - s0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hw0J := hJ.self_of_nhds
  have hanti0 := hw0J.2.2.2
  have hmem : ∀ s, 0 < s → s < b → s ∈ Ioo 0 (τ w0) := fun s h1 h2 => ⟨h1, h2.trans hw0J.1⟩
  have hplus : T (s0 - δ, w0) > 0 := by
    have := hanti0 (hmem (s0 - δ) (by linarith) (by linarith)) (hmem s0 hs0 hb)
      (by linarith)
    simp only at this
    rw [hT0] at this
    exact this
  have hminus : T (s0 + δ, w0) < 0 := by
    have := hanti0 (hmem s0 hs0 hb) (hmem (s0 + δ) (by linarith) hδb) (by linarith)
    simp only at this
    rw [hT0] at this
    exact this
  have hc1 : ContinuousAt T (s0 - δ, w0) := hrT _ (by
    rw [mem_ball, Prod.dist_eq]; simp [abs_of_pos hδ, hδr, hr])
  have hc2 : ContinuousAt T (s0 + δ, w0) := hrT _ (by
    rw [mem_ball, Prod.dist_eq]; simp [abs_of_pos hδ, hδr, hr])
  have hl1 : ∀ᶠ w in 𝓝 w0, 0 < T (s0 - δ, w) :=
    (hc1.comp (Continuous.prodMk_right (s0 - δ)).continuousAt).eventually (lt_mem_nhds hplus)
  have hl2 : ∀ᶠ w in 𝓝 w0, T (s0 + δ, w) < 0 :=
    (hc2.comp (Continuous.prodMk_right (s0 + δ)).continuousAt).eventually (gt_mem_nhds hminus)
  filter_upwards [hJ, hl1, hl2] with w hw h1 h2
  obtain ⟨hbτ, hsw, hTw, hanti⟩ := hw
  have hm : ∀ s, 0 < s → s < b → s ∈ Ioo 0 (τ w) := fun s h1 h2 => ⟨h1, h2.trans hbτ⟩
  have hlo : s0 - δ < sstar w := by
    by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := hanti hsw (hm (s0 - δ) (by linarith) (by linarith)) h
      simp only at this
      rw [hTw] at this; linarith
    · rw [h] at hTw; linarith
  have hhi : sstar w < s0 + δ := by
    by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := hanti (hm (s0 + δ) (by linarith) hδb) hsw h
      simp only at this
      rw [hTw] at this; linarith
    · rw [← h] at hTw; linarith
  rw [hs0w, Real.dist_eq, abs_lt]
  constructor <;> linarith

variable [CompleteSpace P]

/-- **Smooth dependence of a strictly decreasing zero (implicit function theorem).** -/
theorem contDiffAt_of_strictAnti_zero {n : ℕ} (hn : 1 ≤ n) {T : ℝ × P → ℝ}
    {sstar τ : P → ℝ} {s0 b : ℝ} {w0 : P}
    (hT : ContDiffAt ℝ n T (s0, w0)) (hTs : fderiv ℝ T (s0, w0) (1, 0) ≠ 0)
    (hs0 : 0 < s0) (hb : s0 < b) (hT0 : T (s0, w0) = 0) (hs0w : sstar w0 = s0)
    (hJ : ∀ᶠ w in 𝓝 w0, b < τ w ∧ sstar w ∈ Ioo 0 (τ w) ∧ T (sstar w, w) = 0 ∧
      StrictAntiOn (fun s => T (s, w)) (Ioo 0 (τ w))) :
    ContDiffAt ℝ n sstar w0 := by
  -- continuity first
  have hTc : ∀ᶠ q in 𝓝 (s0, w0), ContinuousAt T q :=
    (hT.eventually (by simp)).mono fun q hq => hq.continuousAt
  have hcont := continuousAt_of_strictAnti_zero hTc hs0 hb hT0 hs0w hJ
  set q0 : ℝ × P := (s0, w0) with hq0_def
  set D := fderiv ℝ T q0 with hD_def
  set c := D (1, 0) with hc_def
  have hDs : ∀ s : ℝ, ∀ w : P, D (s, w) = s * c + D (0, w) := by
    intro s w
    have : ((s, w) : ℝ × P) = s • ((1 : ℝ), (0 : P)) + ((0 : ℝ), w) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  set Φ : ℝ × P → ℝ × P := fun q => (T q, q.2) with hΦ_def
  set f1 : ℝ × P →L[ℝ] ℝ × P := D.prod (ContinuousLinearMap.snd ℝ ℝ P) with hf1_def
  set f2 : ℝ × P →L[ℝ] ℝ × P :=
    (c⁻¹ • (ContinuousLinearMap.fst ℝ ℝ P -
      D.comp ((ContinuousLinearMap.inr ℝ ℝ P).comp (ContinuousLinearMap.snd ℝ ℝ P)))).prod
      (ContinuousLinearMap.snd ℝ ℝ P) with hf2_def
  have hf2 : ∀ t : ℝ, ∀ w : P, f2 (t, w) = (c⁻¹ * (t - D (0, w)), w) := by
    intro t w; simp [f2]
  have hf1 : ∀ s : ℝ, ∀ w : P, f1 (s, w) = (D (s, w), w) := by
    intro s w; simp [f1]
  have hleft : Function.LeftInverse f2 f1 := by
    rintro ⟨s, w⟩
    rw [hf1, hf2, hDs]
    ext
    · simp only; field_simp; ring
    · rfl
  have hright : Function.RightInverse f2 f1 := by
    rintro ⟨t, w⟩
    rw [hf2, hf1, hDs]
    ext
    · simp only; field_simp; ring
    · rfl
  set A : (ℝ × P) ≃L[ℝ] (ℝ × P) := ContinuousLinearEquiv.equivOfInverse f1 f2 hleft hright
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hTd : HasFDerivAt T D q0 :=
    (hT.differentiableAt (by exact_mod_cast hn0)).hasFDerivAt
  have hΦc : ContDiffAt ℝ n Φ q0 := hT.prodMk contDiffAt_snd
  have hΦd : HasFDerivAt Φ (A : ℝ × P →L[ℝ] ℝ × P) q0 := by
    have : (A : ℝ × P →L[ℝ] ℝ × P) = f1 := rfl
    rw [this]
    exact hTd.prodMk hasFDerivAt_snd
  set Ψ := hΦc.localInverse hΦd hn0 with hΨ_def
  have hΦq0 : Φ q0 = (0, w0) := by simp [Φ, q0, hT0]
  have hΨc : ContDiffAt ℝ n Ψ (0, w0) := by
    rw [← hΦq0]; exact hΦc.to_localInverse hΦd hn0
  have hleftinv : ∀ᶠ q in 𝓝 q0, Ψ (Φ q) = q :=
    (hΦc.hasStrictFDerivAt hΦd hn0).eventually_left_inverse
  have htend : Tendsto (fun w => ((sstar w, w) : ℝ × P)) (𝓝 w0) (𝓝 q0) := by
    have := hcont.prodMk_nhds (continuousAt_id (x := w0))
    simpa [q0, hs0w] using this
  have hev : sstar =ᶠ[𝓝 w0] fun w => (Ψ (0, w)).1 := by
    filter_upwards [htend.eventually hleftinv, hJ] with w hw hw2
    have hΦw : Φ (sstar w, w) = (0, w) := by simp [Φ, hw2.2.2.1]
    rw [hΦw] at hw
    rw [hw]
  have hin : ContDiffAt ℝ n (fun w : P => ((0 : ℝ), w)) w0 := contDiffAt_const.prodMk contDiffAt_id
  have hcomp : ContDiffAt ℝ n (fun w => (Ψ (0, w)).1) w0 :=
    contDiffAt_fst.comp w0 (hΨc.comp w0 hin)
  exact hcomp.congr_of_eventuallyEq hev

section ParamHessian

variable {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **The Hessian at `0` depends smoothly on a parameter.** If `F` is `C³` at `(q₀, 0)`, then
`q ↦ D²_u F(q, ·)(0)(v, v)` is `C¹` at `q₀`. -/
theorem contDiffAt_paramHessian {F : Q × E → ℝ} {q0 : Q} (hF : ContDiffAt ℝ 3 F (q0, 0))
    (v : E) :
    ContDiffAt ℝ 1 (fun q => fderiv ℝ (fderiv ℝ (fun u => F (q, u))) 0 v v) q0 := by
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
  have H2 : ContDiffAt ℝ 1 (fun q : Q => fderiv ℝ (fun u => fderiv ℝ (fun u' => F (q, u')) u) 0)
      q0 := ContDiffAt.fderiv h2 contDiffAt_const (by norm_num)
  exact (H2.clm_apply contDiffAt_const).clm_apply contDiffAt_const

end ParamHessian

end MathlibExt.Analysis.Calculus.FocusTimeSmooth
